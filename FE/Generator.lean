module
public import FE.Sample
@[expose] public section


/-! The public map of §2.2. Projection of the LWE reply uses precisely
the input wires of the binary residue representation in Assumption 2.1. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity Filter
open scoped Classical
variable {d m b : ℕ}

def serial (x : Fin m → ZMod (modulus d)) (i : Fin (m*ell d)) :=
  binary (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

theorem serial_uniform (d m : ℕ) : law (serial (d := d) (m := m)) = unif _ := by
  have all : (law fun x : Fin m → ZMod (modulus d) => fun i => binary (x i)) =
      unif (Fin m → Str (ell d)) := by
    rw [law_pi_eq_pi (fun _ : Fin m => binary (d := d)),unif_pi]
    simp only [law_bijective (binary_bijective d)]
  let e : (Fin m → Str (ell d)) ≃ Str (m*ell d) :=
    ⟨fun f i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
     fun f i j => f (finProdFinEquiv (i,j)),
     fun f => by funext i j; simp, fun f => funext fun i => congrArg f (finProdFinEquiv.apply_symm_apply i)⟩
  exact (law_comp all e).trans (law_bijective e.bijective)

def takeReply (h : b ≤ samples d * ell d) (x : Reply d) : Str b :=
  fun i => serial x (Fin.castLE h i)

theorem uniform_bits (h : b ≤ samples d * ell d) : law (takeReply h) = unif _ :=
  (law_comp (serial_uniform d (samples d)) (fun w i => w (Fin.castLE h i))).trans
    (law_restrict (e := Fin.castLE h) (Fin.castLE_injective h))

theorem wire_bits (h : b ≤ samples d * ell d) : IsProj (takeReply h) := by
  rintro ⟨i,_⟩
  let p : Fin (samples d) × Fin (ell d) := finProdFinEquiv.symm (Fin.castLE h i)
  let j : Fin (Nat.clog 2 (modulus d)) :=
    ⟨p.2.val, by rw [modulus,Nat.clog_pow _ _ (by decide)]; exact p.2.isLt⟩
  exact Or.inl ⟨⟨p.1,j⟩,rfl⟩

def generator (h : b ≤ samples d * ell d) (f : Str (coins d) → Reply d)
    (A : PublicMatrix d) (x : Str (shortSeed d)) := takeReply h (raw f A x)

theorem specified_generator (hd : 0 < d) {S : ℕ} {ε : ℝ}
    (hard : (experiment d hd).DecisionHard S ε) (h : b ≤ samples d * ell d)
    (f : Str (coins d) → Reply d)
    (close : Close (samplingLoss d) (law f) ((errors d hd).iid (Fin (samples d)))) :
    Indist S (samplingLoss d + ε)
      ((unif (PublicMatrix d)).bind fun A => law fun x => (A,generator h f A x))
      ((unif (PublicMatrix d)).prod (unif (Str b))) := by
  have hf := (publicLaw_close hd f close).indist.trans hard
  have p := hf.map_proj (IsProj.id.fst.prodMk ((wire_bits h).comp IsProj.id.snd))
  have eq : ((unif (PublicMatrix d)).prod (unif (Reply d))).map
      (fun z => (z.1,takeReply h z.2)) = (unif (PublicMatrix d)).prod (unif (Str b)) := by
    rw [← uniform_bits h]
    rfl
  rw [← eq]
  exact p

theorem public_generator (hd : 0 < d) {S : ℕ} {ε : ℝ}
    (hard : (experiment d hd).DecisionHard S ε) (h : b ≤ samples d * ell d) :
    ∃ f : Str (coins d) → Reply d, Indist S (samplingLoss d + ε)
      ((unif (PublicMatrix d)).bind fun A => law fun x => (A,generator h f A x))
      ((unif (PublicMatrix d)).prod (unif (Str b))) := by
  obtain ⟨f,hf⟩ := finite_sample hd
  exact ⟨f,specified_generator hd hard h f hf⟩

theorem fits (i : ℕ) (hi : 1 ≤ i) :
    2*shortSeed (4^i) ≤ samples (4^i)*ell (4^i) := by
  let d := 4^i
  have he : ell d = 16*i := by
    change 8 * Nat.log 2 ((2^2)^i) = _
    rw [← pow_mul,Nat.log_pow (by decide)]
    ring
  have hm : (2*d^2+1)^samples d ≤ 2^((4*i+2)*samples d) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have ed : d^2 = 2^(4*i) := by
      change ((2^2)^i)^2 = _
      rw [← pow_mul,← pow_mul,show 2*(i*2) = 4*i from by ring]
    rw [pow_add,← ed]
    have : 0 < d := by unfold d; positivity
    nlinarith
  have hb := Nat.clog_le_of_le_pow hm
  have hk : 2*d*ell d + 4*d ≤ 4*samples d := by
    unfold samples
    rw [he]
    nlinarith [Nat.mul_le_mul_left d hi]
  have hc := Nat.mul_le_mul_right (samples d) (show 2*(4*i+2)+4 ≤ 16*i by omega)
  rw [add_mul,mul_assoc 2,← he,mul_comm (ell d)] at hc
  change 2*shortSeed d ≤ _
  unfold shortSeed coins
  linarith

theorem public_from_lwe {ρ : ℝ} (h : Assumption21 ρ) :
    ∀ᶠ i : ℕ in atTop, ∃ hi : 1 ≤ i,
    ∃ f : Str (coins (4^i)) → Reply (4^i),
      Indist (2^level ρ (4^i)) (samplingLoss (4^i) + 1/(2:ℝ)^level ρ (4^i))
        ((unif (PublicMatrix (4^i))).bind fun A => law fun x => (A,generator (fits i hi) f A x))
        ((unif (PublicMatrix (4^i))).prod (unif (Str (2*shortSeed (4^i))))) := by
  filter_upwards [h,eventually_ge_atTop 1] with i hi hi'
  exact ⟨hi', public_generator (by positivity) hi (fits i hi')⟩

end CompactFE
