module
public import FE.Construction
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The controller cannot ask for a circuit larger than the description
buffer, even on a transcript that occurs with probability zero. -/
noncomputable section
namespace CompactFE.Target
open Complexity Dialogue Cryptography
variable {n w : ℕ} {K C : Type} [Coded K] [Coded C]

theorem unary_size (n : ℕ) : (enc n).word.length = 2*n+1 := by
  change (Complexity.Tree.ofList (List.replicate n Complexity.Tree.nil)).word.length = _
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,Complexity.Tree.ofList,Complexity.Tree.word,List.length_cons,
      List.length_append,List.length_nil,ih]
    omega

theorem encoded_size (f : Query n) : querySize f ≤ (encode f).length := by
  change f.2.1 + f.1 ≤ (Complexity.Tree.node (enc f.1) (.node (enc f.2.1) (enc f.2.2))).word.length
  simp only [Complexity.Tree.word,List.length_cons,List.length_append,unary_size]
  omega

theorem request_size {msg : Str w} {f : Query n} (e : request msg = some f) :
    querySize f ≤ w := by
  unfold request at e
  split at e
  next h =>
    obtain rfl := Option.some.inj e
    simpa using (encoded_size h.choose).trans h.choose_spec.length_le
  next => contradiction

def fitsWidth (w : ℕ) : Play (Str n) (Query n) K C → Prop
  | .halt _ => True
  | .ask f next => querySize f ≤ w ∧ ∀ k, fitsWidth w (next k)
  | .challenge _ next => ∀ ct, fitsWidth w (next ct)

theorem clock (step : Step n w) (fuel : ℕ) (st msg : Str w) :
    let A := interact (K := K) (C := C) step fuel st msg
    (∀ q ≥ fuel, Within A q) ∧ fitsWidth w A := by
  induction fuel generalizing st msg with
  | zero => simp [interact,Within,fitsWidth]
  | succ fuel ih =>
    dsimp only [interact]
    split
    · simp [Within,fitsWidth]
    split
    · rw [fitsWidth]
      exact ⟨fun q h => by rw [Within]; exact fun ct => (ih _ _).1 q (by omega),
        fun ct => (ih _ _).2⟩
    split
    · simp [Within,fitsWidth]
    next f h =>
      rw [fitsWidth]
      refine ⟨?_,request_size h,fun sk => (ih _ _).2⟩
      rintro (_|q) hq
      · omega
      rw [Within]
      exact fun sk => (ih _ _).1 q (by omega)
end CompactFE.Target
