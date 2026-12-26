module
public import FE.Generator
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Running a generator repeatedly. The matrix in the state never
changes. Each step releases one block and uses the other as its new seed. -/
noncomputable section
namespace CompactFE.Stretch
open Cryptography Complexity
open scoped Classical
variable {K X Y : Type} [Bits K] [Bits X] [Bits Y] {S B c r : ℕ} {ε : ℝ}

def link {m : ℕ} (p : X × (Fin m → X)) : Fin (m+1) → X := Fin.cons p.1 p.2
theorem link_proj {m : ℕ} : IsProj (link (X := X) (m := m)) := by
  apply IsProj.pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [link, Fin.cons_zero] using (IsProj.id (α := X × (Fin m → X))).fst
  | succ i =>
    simpa only [link, Fin.cons_succ] using
      (IsProj.apply i).comp (IsProj.id (α := X × (Fin m → X))).snd

def stream (g : K → X × K) : (m : ℕ) → K → Fin m → X
  | 0, _ => Fin.elim0
  | m+1, k => link ((g k).1,stream g m (g k).2)

def more (g : K → X × K) (m : ℕ) (p : X × K) := link (p.1,stream g m p.2)

variable {g : K → X × K}
theorem more_cost (h : HasCirc (stream g r) (r*c)) : HasCirc (more g r) (r*c) := by
  exact link_proj.comp_circ (((IsProj.id.fst.hasCirc (s := 0)).prodMk
    (h.comp_proj IsProj.id.snd)).mono (by omega))

theorem cost (hg : HasCirc g c) (r : ℕ) : HasCirc (stream g r) (r*c) := by
  induction r with
  | zero =>
    exact (IsProj.const (Fin.elim0 : Fin 0 → X)).hasCirc
  | succ r ih =>
    rw [Nat.succ_mul]
    exact (more_cost ih).comp hg

variable [Finite X] [Nonempty X] [Finite K] [Nonempty K]
theorem secure (hg : Pseudorandom (law g) B ε) (hc : HasCirc g c)
    (room : S + r*c ≤ B) :
    Pseudorandom (law (stream g r)) S (r*ε) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact Pseudorandom.of_eq (by
      have e : stream g 0 = fun _ => (Fin.elim0 : Fin 0 → X) := by funext x; rfl
      rw [e,law_const]
      exact (Law.ext' fun φ => by
        change φ Fin.elim0 = (unif (Fin 0 → X)).ex φ
        conv_lhs => rw [← Law.ex_const (unif (Fin 0 → X)) (φ Fin.elim0)]
        exact Law.ex_congr _ fun x => congrArg φ (Subsingleton.elim _ _))) le_rfl
  | succ r ih =>
    rw [Nat.succ_mul] at room
    have hu := ih (by omega)
    have h₀ : Pseudorandom (unif X) S 0 := Indist.refl _
    have h := (h₀.prod hu).map_proj (link_proj (m := r))
      (law_bijective (Fin.consEquiv (fun _ : Fin (r+1) => X)).bijective)
    have hm : Pseudorandom (law (more g r)) S (0+r*ε) := by
      unfold more
      rw [law_prod]
      exact h
    have last := hg.map hm (more_cost (cost hc r)) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    simpa only [zero_add] using! last

theorem expand [Finite Y] [Nonempty Y] (hg : Pseudorandom (law g) B ε) (hc : HasCirc g c)
    (room : S + r*c ≤ B) (take : (Fin r → X) → Y)
    (wires : IsProj take) (full : law take = unif Y) :
    Pseudorandom (law (fun x => take (stream g r x))) S (r*ε) ∧
    HasCirc (fun x => take (stream g r x)) (r*c) :=
  ⟨(secure hg hc room).map_proj wires full, wires.comp_circ (cost hc r)⟩
end CompactFE.Stretch
