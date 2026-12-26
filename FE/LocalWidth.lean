module
public import FE.OuterCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Local tables, gates and pads fit from one bound on the number of
wires of the public topology. There is no common upper bound on the
size of keys issued in the actual scheme. -/
noncomputable section
namespace CompactFE.Dynamic.Extension
open Target Concrete Complexity Cryptography Filter Topology Arrays AnyInput Shared
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ p a u : ℕ} {I Y : Type} {run : I → Str p → Y} {ρ : ℝ}
variable (E : Extension κ c₀ run)

theorem table_counts (ha : 44 ≤ a) (hn : E.n + querySize E.f ≤ 2^a)
    (hk : Le (longSeed E.d) (a/4)) (ha' : Le (2*a) (a/4)) (hm : 2*(1*p+1)*p+1 ≤ 2^(2*a)) :
    E.Counts (2*a) ∧ len (Str (longSeed E.d) × Str (longSeed E.d)) ≤ 2^(2*a) ∧
    Draw.indexWork (Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.d ≤ 2^(2*a) := by
  unfold querySize at hn
  have n : Le E.n a := by unfold Le; omega
  have o : Le E.f.1 a := by unfold Le; omega
  have s : Le E.f.2.1 a := by unfold Le; omega
  have z : Le 2 1 := le_rfl
  have r : Le 1 0 := le_rfl
  have N : Le (E.n+2) (a+1) := (n.add z).mono (by omega)
  have G : Le (Fintype.card (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) (a+4) := by
    simp only [GC.Nodes,Fintype.card_sum,Fintype.card_fin]
    exact (N.add ((s.add N).add o)).mono (by omega)
  have t : Fintype.card F2 = 2 := ZMod.card _
  have K := r.add hk
  have W := z.mul hk
  have A := G.mul (z.mul z)
  refine ⟨⟨?_,?_,hm,N.mono (by omega),G.mono (by omega)⟩,?_,?_⟩
  · rw [count,card_idx]
    simp only [Message,SheetFor,Sheet,Table,Pke.Garble.Garbled,Pke.Garble.Row,
      Pke.Garble.Label,Pke.V,Pke.F2,Active,Lbl,Str,len_prod,len_fun,Fintype.card_fin,
      len_F2,mul_one,Fintype.card_prod,t]
    exact ((((A.mul K).add o).add (z.mul K)).add (n.mul K)).mono (by omega)
  · rw [wires,card_idx]
    simp only [TapeFor,Tape,GC.Randomness,Bundle,Str,Pke.Garble.Coins,Pke.V,Pke.F2,
      len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,t]
    exact ((N.add (N.mul W)).add (G.mul (r.add W))).mono (by omega)
  · simp only [Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
    exact (hk.add hk).mono (by omega)
  · let X := Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)
    have hX : Le (len X) (a+8+a/4) := by
      simp only [X,Pke.Garble.Pads,Pke.Garble.Row,Pke.Garble.Label,Pke.V,Pke.F2,
        len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,Fintype.card_prod,t]
      exact ((A.mul z).mul K).mono (by omega)
    have hd : Le (Draw.depth X) (a/4) :=
      ha'.down (Nat.clog_le_of_le_pow (hX.mono (by omega : a+8+a/4 ≤ 2*a)))
    have hw : Le (Draw.splitLen E.d) (a/4+1) := by
      simp only [Draw.splitLen,Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
      exact (hk.add hk).mono (by omega)
    exact (hX.mul (hd.mul hw)).mono (by omega)

theorem local_room (u : ℕ) :
    ∀ᶠ a : ℕ in atTop, 44 ≤ a ∧ Le (longSeed (dim u (2*a))) (a/4) ∧ Le (2*a) (a/4) ∧
    2*(1*(2*a)+1)*(2*a)+1 ≤ 2^(2*a) ∧
    ∀ h : 0 < dim u (2*a),
      HasCirc (fun v : Stretch.State (dim u (2*a)) => raw (Interval.sampler h) v.1 v.2) (2^(2*a)) := by
  let f (i : ℕ) := 2*(i+4)
  have hd := dim_poly (u := u) (d := f) (by unfold f; fun_prop)
    (by intro i; unfold f; omega)
  have hk : PolyBounded (fun i => longSeed (dim u (f i))) := by
    have hs := seed_poly hd (fun _ => ⟨_,le_max_left _ _,rfl⟩)
    have hm := sample_poly hd
    unfold longSeed
    exact ((hm.mul hd).mul (show PolyBounded (fun i => ell (dim u (f i))) by unfold ell; fun_prop)).add hs
  obtain ⟨a₀,h₀⟩ := eventually_atTop.1 (Construction.beats_poly
    (show PolyBounded (fun i => (longSeed (dim u (f i))+f i)^4) from
      (hk.add (show PolyBounded f by unfold f; fun_prop)).pow 4))
  obtain ⟨a₁,h₁⟩ := eventually_atTop.1 (Interval.local_circuit u)
  filter_upwards [eventually_ge_atTop (a₀+a₁+44),Construction.beats_poly
    (show PolyBounded (fun a => 2*(1*(2*a)+1)*(2*a)+1) by fun_prop)] with a h hs
  have g := h₀ (a-4) (by omega)
  beta_reduce at g
  rw [show f (a-4) = 2*a by unfold f; omega] at g
  have q : longSeed (dim u (2*a))+2*a ≤ 2^(a/4) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [← pow_mul]
    exact g.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨by omega,by unfold Le; omega,by unfold Le; omega,
    hs.trans (Nat.pow_le_pow_right (by decide) (by omega)),h₁ _ (by omega)⟩

end CompactFE.Dynamic.Extension
