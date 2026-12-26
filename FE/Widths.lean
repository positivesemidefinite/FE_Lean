module
public import FE.Length
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Full widths of item publications and of a finite table fallback. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper Topology AnyInput
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u w p x : ℕ} {sel : Bool} {ρ : ℝ} {I Y : Type} {run : I → Str p → Y}

def wiresAt (w k : ℕ) := ((w+2+((w+(w+2))+w))*(2*2)*(1+k)+w+2*(1+k))+w*(1+k)

theorem message_size (n k : ℕ) (f : Query n) (h : n+querySize f ≤ w) :
    Fintype.card (Idx (Message f k)) ≤ wiresAt w k := by
  have two : Fintype.card F2 = 2 := ZMod.card _
  rw [card_idx]
  simp only [Message,SheetFor,Sheet,Concrete.Table,Pke.Garble.Garbled,Pke.Garble.Row,
    Pke.Garble.Label,Pke.V,Pke.F2,Active,Lbl,Str,len_prod,len_fun,Fintype.card_fin,
    len_F2,mul_one,Fintype.card_prod,two,GC.Nodes,Fintype.card_sum]
  unfold querySize at h
  unfold wiresAt
  gcongr <;> omega

theorem expanded_length {E : Extension κ c₀ run} {F : Program run}
    (h : Realizes E F u x) (O : Obf κ c₀ a₀) (hF : F.n + querySize F.f ≤ w) :
    (E.print O).width ≤ wiresAt w (longSeed (dim u (2*x))) *
      (2*itemLength κ c₀ a₀ (20*(2*x))) := by
  have hc : E.count ≤ wiresAt w (longSeed (dim u (2*x))) := by
    rw [← h.dimension]
    exact message_size _ _ _ (by rw [h.gates,h.shape]; exact hF)
  have length (j) : len (Str ((E.items O) j).width) = 2*itemLength κ c₀ a₀ (20*(2*x)) := by
    change len (Str (len (Small.Package (E.jobs j).p a₀))) = _
    simp only [Small.Package,len_fun,len_prod,Fintype.card_fin,len_F2,mul_one]
    rw [length_eq (h.inner j),h.exponent,two_mul (itemLength _ _ _ _)]
  change len (E.layout.Listing (E.items O)) ≤ _
  unfold Layout.Listing
  rw [len_pi]
  simp only [length,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

def reserveLength (s : Setting κ c₀) (a₀ x k v : ℕ) :=
  let Z := 2^c₀ + (24*x+2) + (2*(x+v*(x+2*(1+k))+(1+k))+2)
  2*Z^(a₀*s.U^2)

theorem binary_room (n : ℕ) : 2^Nat.clog 2 n ≤ 2*n+2 := by
  by_cases hn : 1 < n
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hn),pow_succ]
    omega
  · interval_cases n <;> decide

theorem direct_length (s : Setting κ c₀) (x k v : ℕ) (h : 2^x ≤ v) :
    let T := 2^x*(x+2*(1+k))
    let P := parametersFor s (Nat.clog 2 (6*(2*x))) x (max T (1+k))
    len (Small.Package P a₀) ≤ reserveLength s a₀ x k v := by
  intro T P
  let Z := 2^c₀ + (24*x+2) + (2*(x+v*(x+2*(1+k))+(1+k))+2)
  have θ : 2^P.m ≤ Z := by
    change 2^max (max c₀ (Nat.clog 2 (6*(2*x)))) (Nat.clog 2 (max x (max T (1+k)))) ≤ _
    have ht : T ≤ v*(x+2*(1+k)) := Nat.mul_le_mul_right _ h
    have e := binary_room (6*(2*x))
    have f := binary_room (max x (max T (1+k)))
    unfold Z
    have eq (a b : ℕ) : 2^max a b = max (2^a) (2^b) := by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_right (by decide) h)]
      · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_right (by decide) h)]
    rw [eq,eq]
    have b : max x (max T (1+k)) ≤ x+v*(x+2*(1+k))+(1+k) :=
      max_le (by omega) (max_le (by omega) (by omega))
    have powPos := Nat.two_pow_pos c₀
    exact max_le (max_le (by omega) (e.trans (by omega))) (f.trans (by omega))
  simp only [Small.Package,Str,len_fun,len_prod,Fintype.card_fin,len_F2,mul_one,← two_mul]
  apply Nat.mul_le_mul_left 2
  change 2^(a₀*(s.U^2*P.m)) ≤ Z^(a₀*s.U^2)
  rw [← mul_assoc,mul_comm _ P.m,pow_mul]
  exact Nat.pow_le_pow_left θ _

end CompactFE.Dynamic.Construction
