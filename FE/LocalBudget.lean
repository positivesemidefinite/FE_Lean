module
public import FE.LocalEval
public import FE.UniformDescription
public import FE.Factory
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Compiling all legal local inputs using a common polynomial in b.
The encoded input to the circuit simulation omits the outer circuit. -/
noncomputable section
namespace CompactFE.Topology.Local
open Complexity Cryptography Machine Dynamic AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000

open ThreeXors.Paper Small
structure Input (u : ℕ) where
  b : ℕ
  p : ℕ
  l : ℕ
  pos : 0 < p
  fits : p ≤ b
  depth : l ≤ b
  draw : Draw (Target.dim u b)
  hd : 0 < Target.dim u b
  hs : draw.sampler = Interval.sampler hd
  j : Fin (longSeed (Target.dim u b))
  data : Piece p (longSeed (Target.dim u b)) l

namespace Input
variable {u : ℕ}
def view (i : Input u) := enc (i.b,i.p,i.l,i.j,i.data)
def run (i : Input u) (x : Str i.p) : F2 :=
  eval i.draw i.j ((ordered (X := Str i.p) (l := i.p) (by simp)).read x) i.data

theorem small (u : ℕ) : PBound (fun i : Input u => enc i.b) (fun i => (view i).size) := by
  let base := fun i : Input u => enc i.b
  let aux := fun i : Input u => enc (i.b,i.p,i.l)
  have B : PTime base (fun i => i.b) := PTree.self
  have P := (B.pbound.of_le (m := fun i => i.p) Input.fits).size_enc_nat
  have L := (B.pbound.of_le (m := fun i => i.l) Input.depth).size_enc_nat
  have A : PBound base (fun i => (aux i).size) := B.size.pair (P.pair L)
  have b : PTime aux (fun i => i.b) := PTree.self.fst
  have p : PTime aux (fun i => i.p) := PTree.self.snd.fst
  have l : PTime aux (fun i => i.l) := PTree.self.snd.snd
  have k := Machine.long (dimension u b (fun i => i.pos.trans_le i.fits))
  have J := (Listed.fin k).bounded.psize Input.j
  have W := (piece_bound p k l).psize Input.data
  have Y : PBound aux (fun i => (view i).size) :=
    b.size.pair (p.size.pair (l.size.pair (J.pair W)))
  exact Y.pull_of_size id A

theorem fast (u : ℕ) :
    PTime (ext (view (u := u)) fun i => Str i.p) fun s => run s.1 s.2 := by
  let V := view (u := u)
  have B : PTime V (fun i => i.b) := PTree.self.fst
  have P : PTime V (fun i => i.p) := PTree.self.snd.fst
  have L : PTime V (fun i => i.l) := PTree.self.snd.snd.fst
  have J : PTime V (fun i => i.j) := PTree.self.snd.snd.snd.fst
  have W : PTime V (fun i => i.data) := PTree.self.snd.snd.snd.snd
  let R := fun i : Input u => Str i.p
  have H := dimension u B (fun i => i.pos.trans_le i.fits)
  have X : PTime (ext V R) (fun s => (ordered (X := Str s.1.p) (l := s.1.p) (by simp)).read s.2) :=
    read_time (.cube P.weaken) (fun _ => by simp) PTime.var
  exact eval_time (e := ext V R) (D := fun s => s.1.draw) H.weaken (fun s => s.1.hd)
    (fun s => s.1.hs) J.weaken P.weaken X L.weaken W.weaken

def Budget (u c : ℕ) := ∀ t : Input u → ℕ, PTime view t → (∀ i, (2*i.b+2)^c ≤ t i) →
    ∃ (hy : ∀ i, len F2 ≤ t i) (g : ∀ i, Description i.p (t i) (t i)),
      PTime view g ∧ ∀ i x, (g i).run x = (ordered (hy i)).write (run i x)

theorem budget (u : ℕ) : ∃ c, Budget u c := by
  have H : PTime (view (u := u)) (fun i => i.p) := PTree.self.snd.fst
  obtain ⟨b,hb⟩ := uniform_description (Y := fun _ => F2) (f := run) H Input.pos (.const F2) (fast u)
  obtain ⟨c,hc⟩ := ((small u).add (.const 1)).pow b
  refine ⟨c,fun t ht B => hb _ ht fun i => (hc i).trans ?_⟩
  simpa only [size_enc_nat,Nat.add_assoc] using B i

def degree (u : ℕ) := (budget u).choose
theorem enough (u : ℕ) : Budget u (degree u) := (budget u).choose_spec
end Input

end CompactFE.Topology.Local
