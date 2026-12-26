module
public import FE.StreamTime
public import FE.OuterCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The uniform encryption algorithm uses the published seed evaluator
once. Its surrounding computation uses the two concrete generators. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Dynamic Target Dynamic.Construction
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {α : Type} {e : α → Complexity.Tree} {d n m : α → ℕ}
    {D : ∀ i, Draw (d i)}

theorem rows_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) {z : ∀ i, Lbl (longSeed (d i))} (hz : PTime e z)
    {x : ∀ i, Str (n i)} (hx : PTime e x) :
    PTime e fun i => chooseRows (if (z i).1 = 1 then
      outer ((D i).produce (Bundle (n i) (longSeed (d i))) (z i).2) else 0) (x i) := by
  have K := long h
  have space : PSpace e fun i => Bundle (n i) (longSeed (d i)) :=
    .prod (.cube hn) (.arrow (.fin hn) (.arrow (.const F2) (.cube K)))
  have stream := produce_time h hd hs space hz.snd
  suffices ∀ v : ∀ i, Bundle (n i) (longSeed (d i)), PTime e v →
      PTime e (fun i => chooseRows (if (z i).1 = 1 then outer (v i) else 0) (x i)) from
    this _ stream
  intro v hv
  unfold chooseRows outer
  polytime

theorem dims {p : α → Index} (h : PTime e p) (u : ℕ) (sel : Bool) :
    PTime e (fun i => shortDim u (p i)) ∧ PTime e (fun i => longDim u sel (p i)) := by
  have a := (lengths u sel).ptime.pull p h
  exact ⟨a.fst,a.snd.fst⟩
variable {u : ℕ} {sel : Bool}
    (T : ∀ i, Draw (shortDim u i)) (R : ∀ i, Draw (longDim u sel i))
    {w : Index → ℕ} (F : ∀ i, Str (w i) × Str (a u i) → Lbl (k u sel i))

def encrypt (i : Index) (x : Pub u w i × Str i.2 × Str (a u i)) : Cipher u sel i :=
  let z := F i (x.1.2,x.2.2)
  ((T i).tag x.1.1 x.2.2,chooseRows (if z.1 = 1 then
    outer ((R i).produce (Bundle i.2 (k u sel i)) z.2) else 0) x.2.1)

theorem encryption (t : ∀ i, (T i).sampler = Interval.sampler (sp u i))
    (r : ∀ i, (R i).sampler = Interval.sampler (lp u sel i))
    (ev : Efficient F) : Efficient (encrypt T R F) := by
  let A := Σ i : Index, Pub u w i × Str i.2 × Str (a u i)
  have p : PTime enc (fun x : A => x.1) := PTree.self.fst
  obtain ⟨S,L⟩ := dims p u sel
  have m : PTime enc (fun x : A => x.2.1.1) := PTree.self.snd.fst.fst
  have σ : PTime enc (fun x : A => x.2.2.2) := PTree.self.snd.snd.snd
  have msg : PTime enc (fun x : A => x.2.2.1) := PTree.self.snd.snd.fst
  have Z : PTime enc (fun x : A => x.2.1.2) := PTree.self.snd.fst.snd
  unfold Efficient at ev
  have seed : PTime enc (fun x : A => F x.1 (x.2.1.2,x.2.2.2)) :=
    ev.ptime.pull (fun x : A => ⟨x.1,x.2.1.2,x.2.2.2⟩) (PTree.node p (Z.pair σ))
  have tag := draw_tag (D := fun (x : A) => T x.1) S (fun x => sp u x.1)
    (fun x => t x.1) (z := fun x => (x.2.1.1,x.2.2.2)) (m.pair σ)
  have rows := rows_time (D := fun (x : A) => R x.1) L (fun x => lp u sel x.1)
    (fun x => r x.1) (n := fun x => x.1.2) (z := fun x => F x.1 (x.2.1.2,x.2.2.2))
    (x := fun x => x.2.2.1) p.snd seed msg
  exact (tag.pair rows).polyTime

end CompactFE.Machine
