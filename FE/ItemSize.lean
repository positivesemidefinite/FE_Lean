module
public import FE.LocalBudget
public import FE.ItemCircuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single polynomial in the tag length bounds all local programs
of every admissible topology, for fixed u. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Arrays Filter Shared
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ p a n k u : ℕ} {I Y : Type} {run : I → Str p → Y}

theorem depth_le (f : Query n) (ha : 44 ≤ a) (hn : n+querySize f ≤ 2^a)
    (hk : Le k (a/4)) :
    Draw.depth (Pke.Garble.Pads k (GC.Nodes (n+2) f.1 f.2.1)) ≤ 2*a := by
  apply Nat.clog_le_of_le_pow
  have two : Fintype.card F2 = 2 := ZMod.card _
  have x : Le (Fintype.card (GC.Nodes (n+2) f.1 f.2.1)) (a+3) := by
    simp only [GC.Nodes,Fintype.card_sum,Fintype.card_fin,Le]
    unfold querySize at hn
    rw [pow_add]; have := Nat.two_pow_pos a; omega
  simp only [Pke.Garble.Pads,Pke.Garble.Row,Pke.Garble.Label,Pke.V,Pke.F2,
    len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,Fintype.card_prod,two]
  have z : Le 2 1 := le_rfl
  exact (((x.mul (z.mul z)).mul z).mul ((Le.self 1).add hk)).mono (by omega)

def priceAt (u b : ℕ) :=
  let d := dim u b
  let g := Draw.splitLen d * Interval.rawGates d
  itemPrice b (longSeed d) g (b*g) + (2*b+2)^Local.Input.degree u

theorem price_poly (u : ℕ) : PolyBounded (priceAt u) := by
  let f (i : ℕ) := dim u i
  have hd : PolyBounded f := (show PolyBounded (fun i => 4*i^u) by fun_prop).of_eventually_le
    (by filter_upwards [eventually_ge_atTop 1] with i h using (dim_bounds i h).2)
  have hc := Interval.raw_poly hd (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have hk : PolyBounded (fun i => longSeed (f i)) := by
    have hs := seed_poly hd (fun _ => ⟨_,le_max_left _ _,rfl⟩)
    have hm := sample_poly hd
    unfold longSeed
    exact ((hm.mul hd).mul (show PolyBounded (fun i => ell (f i)) by unfold ell; fun_prop)).add hs
  have hs : PolyBounded (fun i => Draw.splitLen (f i)) := by
    simp only [Draw.splitLen,Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
    exact hk.add hk
  unfold priceAt itemPrice bodyPrice GC.price roots walk searchPrice
  dsimp only [walk]
  unfold f at hc hk hs
  fun_prop

theorem parameters (hk : 0 < κ) (c₀ u : ℕ) : ∀ᶠ a : ℕ in atTop, ∀ p ≤ 2*a,
    ∃ P : ThreeXors.Paper.ObfuscatorParameters κ c₀,
      P.l = p ∧ P.t = priceAt u (2*a) ∧ Selected P (20*(2*a)) := by
  obtain ⟨g,hg⟩ := polyBounded_iff_le_pow.mp (price_poly u)
  have lt : Tendsto (fun a : ℕ => 20*(2*a)) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with a ha using by omega
  filter_upwards [lt.eventually (Arrays.setting hk (by norm_num : (0:ℝ) < 1) c₀ 1 1 1 1),
    lt.eventually (Arrays.reserve g),lt.eventually (Arrays.tendsto_size.eventually (eventually_ge_atTop c₀)),
    eventually_ge_atTop 1] with a h lim big ha
  obtain ⟨s,w,j,_⟩ := h
  intro p hp
  let T := 20*(2*a)
  let P : ThreeXors.Paper.ObfuscatorParameters κ c₀ :=
    { toSetting := s, m := Arrays.size T, isScale := big, l := p, t := priceAt u (2*a)
      small := ⟨(show p ≤ 2*T+2 by unfold T; omega).trans lim.1,
        (hg (2*a)).trans ((Nat.pow_le_pow_left (by unfold T; omega : 2*a+2 ≤ T) _).trans lim.2)⟩ }
  exact ⟨P,rfl,rfl,w,j,rfl⟩

end CompactFE.Topology
