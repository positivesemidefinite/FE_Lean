module
public import FE.Printing
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Section 3.5. The public topology specifies the list of outputs of
a garbling. A root used in several items has just one value per input.
Each small program is issued independently given the shared roots. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Cryptography Complexity
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2300000
variable {p k S H : ℕ} {I V J L Y : Type} {δ ε η : ℝ}

structure Layout (p k : ℕ) (I V J L Y : Type) where
  G : Str k → Str k × Str k
  order : Str p ≃ Fin (2^p)
  run : I → Str p → Y
  literal : I → Str p → (V → Str k) → J → L
  decode : (J → L) → Y
  exact : ∀ i x r, decode (literal i x r) = run i x

abbrev Root (V : Type) (k : ℕ) := V → Str k
abbrev Punctures (V : Type) (p k : ℕ) := V → Siblings p k
abbrev State (I V J L : Type) (p k : ℕ) :=
  I × I × ℕ × (Root V k ⊕ (Str p × Punctures V p k × (J → L)))

namespace Layout
variable (A : Layout p k I V J L Y)
def filling (i i' : I) (d : ℕ) (x : Str p) := if (A.order x).val < d then i' else i
def values (r : Root V k) (x : Str p) := fun v => leaf A.G id (r v) x
def holes (r : Root V k) (t : Str p) := fun v => cut A.G (r v) t

def item (j : J) : State I V J L p k → Str p → L
  | (i,i',d,.inl r) => fun x => A.literal (A.filling i i' d x) x (A.values r x) j
  | (i,i',d,.inr (t,w,y)) => fun x =>
    if t = x then y j else A.literal (A.filling i i' d x) x (fun v => off A.G id (w v) x) j

variable [Fintype V] [Fintype J] (P : ∀ j, Printed (A.item j))
abbrev Listing := ∀ j, Str (P j).width
def issue (z : State I V J L p k) : Law (A.Listing P) := Law.pi fun j => (P j).issue z

def real (i i' : I) (d : ℕ) : Law (A.Listing P) :=
  (unif (Root V k)).bind fun r => A.issue P (i,i',d,.inl r)
def insert (i i' : I) (d : ℕ) (t : Str p) (w : Punctures V p k) (y : J → L) :=
  A.issue P (i,i',d,.inr (t,w,y))
def eval (z : A.Listing P) (x : Str p) := A.decode fun j => (P j).eval (z j) x

theorem correct (small : ∀ j, (P j).Correct η) (i : I) :
    (A.real P i i 0).pr (fun z => ¬∀ x, A.eval P z x = A.run i x) ≤ Fintype.card J*η := by
  rw [real,Law.pr_bind]
  apply Law.ex_le_const
  intro r
  let z : State I V J L p k := (i,i,0,.inl r)
  let E (j : J) (out : A.Listing P) := ¬∀ x, (P j).eval (out j) x = A.item j z x
  have one (j : J) : (A.issue P z).pr (E j) ≤ η := by
    unfold E issue
    rw [Law.pr_pi_apply (fun j => (P j).issue z) j (fun s => ¬∀ x, (P j).eval s x = A.item j z x)]
    exact small j z
  apply le_trans _ (Law.pr_exists_le_card_mul_const (A.issue P z) (E := E) one)
  apply Law.pr_mono
  intro out bad
  by_contra good
  push Not at good
  apply bad
  intro x
  unfold eval
  have h (j : J) : (P j).eval (out j) x = A.item j z x := by simpa using good j x
  simp only [h,z,item,filling,ite_self,A.exact]

theorem rewrite_items (small : ∀ j, (P j).Private S ε)
    {z z' : State I V J L p k} (eq : ∀ j, A.item j z = A.item j z') :
    Indist S (Fintype.card J*ε) (A.issue P z) (A.issue P z') := by
  simpa only [issue,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Indist.pi (e := fun _ => ε) (fun j => small j z z' (eq j)))

def order_at (a : Fin (2^p)) := A.order.symm a

theorem shift (i i' : I) (d : ℕ) (t : Str p) (at_t : (A.order t).val = d)
    (b : Bool) (x : Str p) (ne : t ≠ x) :
    A.filling i i' (if b then d+1 else d) x = A.filling i i' d x := by
  have diff : (A.order t).val ≠ (A.order x).val := fun e => ne (A.order.injective (Fin.ext e))
  unfold filling
  split_ifs <;> first | rfl | omega

theorem entry (i i' : I) (d : ℕ) (t : Str p) (at_t : (A.order t).val = d)
    (b : Bool) (r : Root V k) (j : J) :
    A.item j (i,i',if b then d+1 else d,.inl r) =
    A.item j (i,i',d,.inr (t,A.holes r t,A.literal (if b then i' else i) t (A.values r t))) := by
  funext x
  simp only [item]
  by_cases ne : t = x
  · subst x
    simp only [if_true,filling,at_t]
    cases b <;> simp
  · rw [if_neg ne,A.shift i i' d t at_t b x ne]
    simp only [holes,off_cut _ _ _ ne]; rfl

end Layout
end CompactFE.Topology
