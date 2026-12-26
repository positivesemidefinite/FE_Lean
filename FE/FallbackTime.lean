module
public import FE.FillingTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform direct jobs for both sides, usable on exceptional indices.
Their sizes are polynomial in the actual public data. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ u : ℕ} {sel : Bool} (D : Construction κ c₀ u sel)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

open ThreeXors.Paper
variable {a₀ : ℕ}

theorem direct_sender (s : Setting κ c₀) (a₀ : ℕ) (h : D.Samplers) (hp : PTime e p) :
    ∃ J : ∀ i, Job κ c₀ (D.core (p i)).seed, Direct e a₀ (fun i => power u (p i)) J := by
  obtain ⟨S,L⟩ := dims hp u sel
  have K := Machine.long L
  have A := Machine.short S
  have M : Bounded e (fun i => PublicMatrix (shortDim u (p i))) :=
    .pi (.fin (Machine.count S)) (.pi (.fin S.weaken)
      (Listed.zmod (modulus_time S).weaken.weaken).bounded)
  let X := fun i => PublicData u sel (p i)
  have bd : Bounded e X := .prod M (.sum (PSpace.cube K).bounded (branch_space hp u sel).bounded)
  have U : PTime (ext e X) (fun u => u.2) := PTime.var
  exact direct_jobs s a₀ A (fun i => (D.short _).bits)
    ((PTime.const 6).mulNat ((PTime.const 2).mulNat A)) bd (.prod (.const F2) (.cube K))
    (D.run_public_time h hp.weaken.weaken U.weaken PTime.var)

theorem direct_reader (s : Setting κ c₀) (a₀ : ℕ) (h : D.Samplers) (hp : PTime e p)
    {f : ∀ i, Query (p i).2} (hf : PTime e f) :
    ∃ J : ∀ i, Job κ c₀ ((D.core (p i)).reader (f i)), Direct e a₀ (fun i => power u (p i)) J := by
  obtain ⟨S,L⟩ := dims hp u sel
  have K := (PSpace.cube (Machine.long L)).bounded
  have B := (branch_space hp u sel).bounded
  have Y := body_space hp hf u sel
  have T := (PTime.const 2).mulNat (Machine.short S)
  let X := fun i => SecretData u sel (p i) (f i)
  have bd : Bounded e X := .prod (PSpace.cube hp.fst).bounded
    (.sum (.prod K K) (.prod B (.prod B Y.bounded)))
  have U : PTime (ext e X) (fun u => u.2) := PTime.var
  exact direct_jobs s a₀ T (fun i => Nat.mul_pos (by decide) (D.short _).bits)
    ((PTime.const 6).mulNat T) bd Y
    (D.run_secret_time h hp.weaken.weaken hf.weaken.weaken U.weaken PTime.var)

theorem direct_pair (s : Setting κ c₀) (a₀ : ℕ) (h : D.Samplers) :
    (∃ J : ∀ i, Job κ c₀ (D.core i).seed, Direct enc a₀ (fun i => power u i) J) ∧
    (∃ J : ∀ i : Request, Job κ c₀ ((D.core i.1).reader i.2),
      Direct enc a₀ (fun i => power u i.1) J) :=
  by
    have A : PTime enc (fun x : Request => x.1) := PTree.self.fst
    have B : PTime enc (fun x : Request => x.2) := PTree.self.snd
    have P : PTime enc (fun i : Index => i) := PTree.self
    exact ⟨D.direct_sender s a₀ h P,D.direct_reader s a₀ h A B⟩
end CompactFE.Dynamic.Construction
