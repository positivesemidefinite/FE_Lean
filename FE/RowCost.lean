module
public import FE.Indexed
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single garbled row is computed from its two predecessors and one
output label. A pad is only read at a fixed public row address. -/
noncomputable section
namespace CompactFE.GC
open Cryptography Complexity Pke.Garble
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n k c g h : ℕ} {Γ O X Y : Type} [Fintype Γ] [Fintype O]

theorem switch [Bits X] [Bits Y] {a : X → F2} (ha : HasCirc a g)
    {f : F2 → X → Y} (hf : ∀ i, HasCirc (f i) h) :
    HasCirc (fun x => f (a x) x) (g+h+h+3*len Y) := by
  refine (ha.ite (hf 1) (hf 0)).congr fun x => ?_
  rcases F2.eq_zero_or_one (a x) with e|e <;> simp [e]

variable (pad : Str k → Pke.Garble.Pads k Γ) (N : Pke.Net (Fin n) (Fin n) Γ O)
def price (k c : ℕ) := 64+24*k+2*((1+k)*c)

omit [Fintype O] in
theorem one_row (hp : LocalCirc pad c) (ρ : Row Γ) :
    HasCirc (fun w : Randomness n k Γ => (encode pad N w).1.1 ρ) (price k c) := by
  let R := Randomness n k Γ
  let mask (v : Fin n ⊕ Γ) (w : R) : F2 := v.elim (fun _ => 0) fun g => (w.2 g).1
  let seed (v : Fin n ⊕ Γ) (a : F2) (w : R) : Str k := v.elim (fun i => w.1.2 i a) fun g => (w.2 g).2 a
  let left := N.left ρ.1
  let right := N.right ρ.1
  let arg (v : Fin n ⊕ Γ) (i : F2) (w : R) := i + mask v w
  have digit (v : Fin n ⊕ Γ) (i : F2) : HasCirc (arg v i) 1 := by
    refine IsProj.op (·+·) (IsProj.const i) ?_
    cases v <;> simp only [mask,Sum.elim_inl,Sum.elim_inr] <;> unfold R Randomness <;> fun_prop
  have W (v : Fin n ⊕ Γ) (a : F2) : IsProj (seed v a) := by
    cases v <;> simp only [seed,Sum.elim_inl,Sum.elim_inr] <;> unfold R Randomness <;> fun_prop
  let table (a b : F2) (w : R) := (N.table ρ.1 a b).elim id w.1.1
  have wt (a b : F2) : HasCirc (table a b) 0 := by
    unfold table
    cases N.table ρ.1 a b <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> apply IsProj.hasCirc <;> fun_prop
  let bit (w : R) := table (arg left ρ.2.1 w) (arg right ρ.2.2 w) w
  have B : HasCirc bit 12 := by
    refine (switch (digit left ρ.2.1) (fun a => switch (digit right ρ.2.2) (wt a))).mono ?_
    simp
  have perm : HasCirc (fun w : R => (w.2 ρ.1).1) 0 := IsProj.hasCirc (by unfold R Randomness; fun_prop)
  have out (i : F2) : HasCirc (fun w : R => (w.2 ρ.1).2 i) 0 := IsProj.hasCirc (by unfold R Randomness; fun_prop)
  have init := (perm.op (·+·) B).prodMk (switch B out)
  let get (v : Fin n ⊕ Γ) (i s : F2) (w : R) :=
    pad (seed v (arg v i w) w) (ρ,s)
  have charge (v : Fin n ⊕ Γ) (i s : F2) :
      HasCirc (get v i s) ((1+k)*c+(1+3*k)) := by
    have H := ((IsProj.apply (δ := fun _ => Label k) (ρ,s)).comp_local hp).hasCirc
    refine (H.comp (switch (digit v i) (fun a => (W v a).hasCirc (s := 0)))).mono ?_
    simp [Label,Pke.V,Pke.F2]
  have z := (init.add (charge left ρ.2.1 0)).add (charge right ρ.2.2 1)
  refine (z.mono ?_).congr fun w => ?_
  · simp only [price,Pke.V,Pke.F2,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
    omega
  · simp only [encode,garble,row,bit,table,arg,mask,get,seed,left,right]
    cases N.left ρ.1 <;> cases N.right ρ.1 <;> rfl

theorem active (i : Fin n) : HasCirc (fun z : Str n × Bundle n k =>
    (chooseRows (outer z.2) z.1) i) (2+3*k) := by
  have v : HasCirc (fun z : Str n × Bundle n k => z.1 i + z.2.1 i) 1 :=
    IsProj.op (·+·) (by fun_prop) (by fun_prop)
  have pick (j : F2) : HasCirc (fun z : Str n × Bundle n k => z.2.2 i j) 0 :=
    IsProj.hasCirc (by fun_prop)
  exact (v.prodMk (switch v pick)).mono (by simp; omega)

theorem local_encode (hp : LocalCirc pad c) :
    LocalCirc (fun z : Str n × Randomness n k Γ =>
      ((encode pad N z.2).1,chooseRows (encode pad N z.2).2 z.1)) (price k c) := by
  refine LocalCirc.prodMk (LocalCirc.prodMk (LocalCirc.pi fun i => ?_) (LocalCirc.pi fun i => ?_))
    (LocalCirc.pi fun i => ?_)
  · exact ((one_row pad N hp i).comp_proj IsProj.id.snd).localCirc
  · exact (show IsProj (fun z : Str n × Randomness n k Γ => (z.2.2 (N.out i)).1) by
      unfold Randomness; fun_prop).localCirc
  · exact (((active (k := k) i).mono (by unfold price; omega : 2+3*k ≤ price k c)).comp_proj
      (IsProj.id.fst.prodMk IsProj.id.snd.fst)).localCirc

end CompactFE.GC

namespace CompactFE.Topology
open Cryptography Complexity AnyInput Dynamic
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n p k c : ℕ} {I : Type}

def emit (f : Query n) (pad : PadFor f k) (j : Fin k)
    (z : Str n × Root (Idx (TapeFor f k)) k) :=
  let v := AnyInput.encode f pad (randomBits _ j z.2)
  bits (v.1,chooseRows v.2 z.1)

theorem emit_cost (f : Query n) (pad : PadFor f k) (j : Fin k) (hp : LocalCirc pad c) :
    LocalCirc (emit f pad j) (GC.price k c) := by
  have att : IsProj (fun x : Str n => attach x 0) := by
    apply IsProj.pi
    intro i
    unfold attach
    cases finSumFinEquiv.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have pick : IsProj (randomBits (TapeFor f k) j) := by
    intro i
    simp only [randomBits,bit_bitsEquiv_symm]
    exact Or.inl ⟨⟨i,j,()⟩,rfl⟩
  have wb : IsProj (bits (α := Message f k)) := by
    apply IsProj.pi; intro i; exact IsProj.id.bit i
  have v := ((GC.local_encode pad (network f) hp).comp_proj
    ((att.comp IsProj.id.fst).prodMk (pick.comp IsProj.id.snd)))
  refine (wb.comp_local (wire_cost.comp_local v)).congr fun z => ?_
  exact congrArg bits (selected (GC.encode pad (network f) (randomBits _ j z.2)) z.1)

theorem literal_cost (G : Str k → Str k × Str k) (order : Str p ≃ Fin (2^p)) (j : Fin k)
    (f : Query n) (pad : PadFor f k) (input : I → Str p → Str n)
    (hp : LocalCirc pad c) (i : I) (t : Str p) :
    HasCirc ((circuit G order j f pad input).literal i t)
      (Fintype.card (Idx (Message f k))*GC.price k c) := by
  have v := (emit_cost f pad j hp).comp_proj
    ((IsProj.const (input i t)).prodMk IsProj.id)
  refine HasCirc.pi_const fun a => ?_
  exact v ⟨a,()⟩

end CompactFE.Topology
