module
public import FE.Placement
public import FE.ListFromLWE
public import ThreeXors.Paper.General.Hypothesis
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A hint description with the translated coefficients as its only
hidden data. The program itself ignores the first input bit. -/
noncomputable section
namespace CompactFE.Hint
open Cryptography Complexity ThreeXors.Paper Binary
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q d p n r : ℕ} [NeZero q]
abbrev Labels (n : ℕ) := Fin n → F2 → Str n
abbrev Pos (n : ℕ) := Fin n × Fin n
abbrev Data (q p n : ℕ) := Pos n → Row q p
abbrev Code (n : ℕ) := Description n (n^3) (n*n)
abbrev View (n : ℕ) := Code n × Labels n
def read (k : Str p) (z : Row q p) := Modular.D (z.2 - pick k z.1)
def slots (q p : ℕ) := gate q + p*(2*gate q) + (p+1)*Nat.clog 2 q

theorem read_cost (q p : ℕ) [NeZero q] :
    HasCirc (fun w : Row q p × Str p => read w.2 w.1) (gate q + p*(2*gate q)) := by
  let X := Row q p × Str p
  let g := fun (i : Fin p) (w : X) => if w.2 i = 1 then w.1.1 i else 0
  have he : len (ZMod q) = Nat.clog 2 q := by
    change Nat.card (Fin (Nat.clog 2 q)) = _
    rw [Nat.card_fin]
  have small (i : Fin p) : HasCirc (g i) (gate q) := by
    have h := (IsProj.apply i (δ := fun _ : Fin p => F2)).comp (IsProj.id (α := X)).snd
    apply ((h.hasCirc (s := 0)).ite
      (((IsProj.apply i).comp (IsProj.id (α := X)).fst.fst).hasCirc (s := 0))
      ((IsProj.const (0 : ZMod q)).hasCirc (s := 0))).mono
    rw [he,gate]
    have hq : 1 ≤ q*q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _))
    have h₁ := Nat.mul_le_mul_right (4 * Nat.clog 2 q) hq
    omega
  have sum := sum_cost Finset.univ g small
  rw [Finset.card_univ,Fintype.card_fin] at sum
  have hD : HasCirc (fun z : ZMod q × ZMod q => Modular.D (z.1-z.2)) (gate q) := by
    by_cases h : q = 1
    · subst q
      have c : (fun z : ZMod 1 × ZMod 1 => Modular.D (z.1-z.2)) =
          fun _ => Modular.D (0 : ZMod 1) := by funext z; rw [Subsingleton.elim (z.1-z.2) 0]
      rw [c]; exact (IsProj.const _).hasCirc
    apply (HasCirc.table _).mono
    rw [Fintype.card_prod,ZMod.card,len_prod,he,len_F2,gate]
    apply Nat.mul_le_mul_left
    have hq : 0 < q := NeZero.pos _
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
    omega
  exact (hD.comp (((IsProj.id (α := X)).fst.snd.hasCirc (s := 0)).prodMk sum)).mono (by omega)

variable (e : Fin p ↪ Fin n)
def project (x : Str n) : Str p := fun i => x (e i)
def target (w : Data q p n × Str n) : Str (n*n) :=
  fun i => read (project e w.2) (w.1 (finProdFinEquiv.symm i))

theorem code (hn : 1 ≤ n) (h : slots q p ≤ n) :
    ∃ c : Data q p n → Code n, IsProj c ∧
      ∀ z x i j, (c z).run x (finProdFinEquiv (i,j)) = read (project e x) (z (i,j)) := by
  have ht : HasCirc (target (q := q) e) (Fintype.card (Fin (n*n)) * (gate q + p*(2*gate q))) :=
    HasCirc.pi_const fun i => (read_cost q p).comp_proj
      (f := fun z : Data q p n × Str n => (z.1 (finProdFinEquiv.symm i),project e z.2))
      (by unfold project; fun_prop)
  have he : len (ZMod q) = Nat.clog 2 q := by
    change Nat.card (Fin (Nat.clog 2 q)) = _
    rw [Nat.card_fin]
  have hs : Fintype.card (Fin (n*n)) * (gate q+p*(2*gate q)) + len (Data q p n) ≤ n^3 := by
    simp only [Data,Pos,Row,Vec,len_fun,len_prod,Fintype.card_fin,Fintype.card_prod,he]
    apply le_trans _ (show n*n*slots q p ≤ n^3 by
      exact (Nat.mul_le_mul_left (n*n) h).trans_eq (by ring))
    unfold slots
    exact le_of_eq (by ring)
  obtain ⟨c,w,runs⟩ := Small.place _ ht hs hn
  exact ⟨c,w,fun z x i j => by simp [runs,target]⟩
end CompactFE.Hint
