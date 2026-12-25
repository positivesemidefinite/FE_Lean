module
public import LearningDnf.ManyKeys.SplitGenerator
@[expose] public section


/-! Interface between the modular lookup of Appendix U and the shared-table
construction. Note 73's original split_generator takes a sum of products.
Here the input is a single *modular* sum with one pointer per position. -/
set_option synthInstance.maxSize 4096
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys
variable {q K T f μ C cost L : ℕ} [NeZero q]

abbrev View (K q T f : ℕ) := Fin K → F2 → Blocks T f → Fin q → F2
def unitVec (x : ZMod q) : Fin q → F2 := fun i => if i.val = x.val then 1 else 0
def residue (v : Fin q → F2) : ZMod q := ∑ i, if v i = 1 then (i.val : ZMod q) else 0

theorem residue_unitVec (x : ZMod q) : residue (unitVec x) = x := by
  let j : Fin q := ⟨x.val,x.val_lt⟩
  have e (i : Fin q) : unitVec x i = 1 ↔ i = j := by
    simp [unitVec, j, Fin.ext_iff]
  simp only [residue, e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact ZMod.natCast_zmod_val x

def D (x : ZMod q) : F2 := if (x + (↑(q/4 : ℕ) : ZMod q)).val < q/2 then 0 else 1

def pad (S : View K q T f) (p : V K) (y : Blocks T f) : F2 :=
  D (∑ i, residue (S i (p i) y))

theorem pad_on_residues (S : Fin K → F2 → Blocks T f → ZMod q) (p : V K) (y : Blocks T f) :
    pad (fun i a z => unitVec (S i a z)) p y = D (∑ i, S i (p i) y) := by
  simp [pad,residue_unitVec]

/-- The portion of U.1 used for one-bit pointers. The linear map depends
on y only, and the bound on each public output bit includes all inputs. -/
structure Identity (K q T f μ C cost : ℕ) [NeZero q] where
  digest : Blocks T f → V K →ₗ[F2] V μ
  table : View K q T f → Blocks T f → V μ → F2
  small : LocalCirc table (2 ^ cost)
  remainder : ∀ S p, IsCylinderSum C fun y => pad S p y + table S y (digest y p)

/-- The only public data transformed in this reduction are the residue
tables. The reduction never needs a hidden pointer. -/
theorem split_generator {A : Type} [Fintype A] (I : Identity K q T f μ C cost)
    (Ω : Coins) (S : Ω → A → View K q T f) (key : Ω → V K)
    (rand : RandomGiven (L + cost + 2 + 1) S (fun w a y => pad (S w a) (key w) y)) :
    Nonempty (SplitGenerator T f μ C Unit (Fin K) A L) := by
  let convert := fun (s : A → View K q T f) (a : A) (y : Blocks T f) (_ : Unit) (v : V μ) =>
    I.table (s a) y v
  refine ⟨{
    Ω := Ω
    key := key
    digest := fun y _ => I.digest y
    table := fun w => convert (S w)
    pad := fun w a y => pad (S w a) (key w) y
    remainder := fun w a => ?_
    hides := fun m => ?_ }⟩
  · simpa [convert] using I.remainder (S w a) (key w)
  · refine Alike.process (RandomGiven.hides rand m) (k := cost)
      (f := fun z => (convert z.1, z.2)) (.prodMk ?_ IsProj.id.snd.localCirc) le_rfl
    refine .pi fun a => .pi fun y => .pi fun _ => ?_
    exact IsProj.comp_local (g := fun h : Blocks T f → V μ → F2 => h y) (by fun_prop)
      (I.small.comp_proj (f := fun z : (A → View K q T f) × (A → Blocks T f → F2) => z.1 a)
        (by fun_prop))
end CompactFE.Modular
