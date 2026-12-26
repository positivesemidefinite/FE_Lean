module
public import FE.ReadLimit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A circuit bound on the exceptional part of the sender family,
where the number of input assignments already fits the public budget. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Filter Topology Shared ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u c w x p k v : ℕ} {O : Obf κ c₀ a₀}
variable {I : Type} {run : I → Str x → Lbl k}

def directWork (s : Setting κ c₀) (a₀ c x k v : ℕ) :=
  let T := v*(x+2*(1+k))+(1+k)
  let m := c₀ + 6*(2*x) + (x+T)
  (2*(s.W+s.j+m+x+T+reserveLength s a₀ x k v)+12)^c

theorem finite_wired (s : Setting κ c₀) (h : 0 < x) (hv : 2^x ≤ v)
    (ob : EvalBound O c) (run : I → Str x → Lbl k) :
    ∃ J : Job κ c₀ run, Nat.clog 2 (6*(2*x)) ≤ J.p.m ∧ J.p.l ≤ 2*x ∧
      (J.print O).width ≤ reserveLength s a₀ x k v ∧
      HasCirc (Function.uncurry (J.print O).eval) (directWork s a₀ c x k v) := by
  let T := 2^x*(x+2*(1+k))
  let P := parametersFor s (Nat.clog 2 (6*(2*x))) x (max T (1+k))
  have H (i) : HasCirc (run i) T := by
    apply (HasCirc.table _).mono
    simp [T,Lbl,Str,F2,ZMod.card]
  let J := Job.fromSize (run := run) P h (by simp [P,parametersFor])
    (by simp [P,parametersFor,Lbl]) (fun i => (H i).mono (le_max_left _ _))
  have len : len (Small.Package P a₀) ≤ reserveLength s a₀ x k v := direct_length s x k v hv
  refine ⟨J,(le_max_right _ _).trans (le_max_left _ _),by change x ≤ 2*x; omega,len,?_⟩
  have wire : Wired J := by
    exact ⟨(Small.padding (X := Str x) (l := x) (by simp)).writeWire,
      (Small.padding (X := F2 × Str k) (l := P.t) (by simp [P,parametersFor])).readWire⟩
  apply (read_job J wire (ob P)).mono
  simp only [Small.Package,Str,len_fun,len_prod,Fintype.card_fin,len_F2,mul_one] at len
  have L : P.length a₀ ≤ reserveLength s a₀ x k v :=
    (Nat.le_add_right _ _).trans len
  have ht : T ≤ v*(x+2*(1+k)) := Nat.mul_le_mul_right _ hv
  have he (m : ℕ) : Nat.clog 2 m ≤ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  unfold directWork
  apply Nat.pow_le_pow_left
  change 2*(s.W+s.j+max (max c₀ (Nat.clog 2 (6*(2*x)))) (Nat.clog 2 (max x (max T (1+k))))+
    x+max T (1+k)+P.length a₀)+12 ≤ _
  have := he (6*(2*x))
  have := he (max x (max T (1+k)))
  omega

end CompactFE.Dynamic.Construction
