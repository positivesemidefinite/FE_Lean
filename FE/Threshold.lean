module
public import FE.Items
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The threshold hybrid of Section 3.5. The comparison at one input
samples a single tuple per wire, shared across every occurrence. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Cryptography Complexity
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2700000
variable {p k S H : ℕ} {I V J L Y : Type} {δ ε η ζ : ℝ}

def Processing {X Z : Type} [Bits X] [Bits Z] (S H : ℕ) (g : X → Law Z) :=
  ∀ c : Z → F2, HasCirc c S → Testable H (fun x => (g x).pr fun z => c z = 1)

theorem process {X Z : Type} [Bits X] [Bits Z] {g : X → Law Z} {μ ν : Law X}
    (h : Indist H ε μ ν) (cost : Processing S H g) :
    Indist S ε (μ.bind g) (ν.bind g) :=
  fun c small => (cost c small).bound h

namespace Layout
variable [Fintype V] [Fintype J] [Bits L] (A : Layout p k I V J L Y)
variable (P : ∀ j, Printed (A.item j))

def joint (t : Str p) := law fun r : Root V k => (A.holes r t,A.values r t)
def random (t : Str p) := (law fun r : Root V k => A.holes r t).prod (unif (Root V k))

theorem replace (t : Str p) (h : Omitted A.G id t H ζ) :
    Indist H (Fintype.card V*ζ) (A.joint t) (A.random t) := by
  let f := fun r : Str k => (cut A.G r t,leaf A.G id r t)
  let g := fun r : Str k => cut A.G r t
  let pair := fun x : V → Siblings p k × Str k => ((fun v => (x v).1),fun v => (x v).2)
  have project : IsProj pair := by unfold pair; fun_prop
  have cmp := (Indist.pi (e := fun _ : V => ζ) (μ := fun _ => law f)
    (ν := fun _ => (law g).prod (unif (Str k))) (fun _ => h)).map_proj project
  rw [← law_pi_eq_pi (fun _ : V => f),Law.pi_prod (fun _ : V => law g) (fun _ => unif (Str k)),
    ← law_pi_eq_pi (fun _ : V => g),← unif_pi (fun _ : V => Str k)] at cmp
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Law.map_map,pair,Law.map_id] at cmp
  exact cmp

def place (i i' : I) (d : ℕ) (t : Str p) (a : I) (w : Punctures V p k × Root V k) :=
  A.insert P i i' d t w.1 (A.literal a t w.2)

structure Costs (S H : ℕ) : Prop where
  wire : ∀ i i' d t a, Processing S H (A.place P i i' d t a)
  item : ∀ i i' d t w, Processing S H (A.insert P i i' d t w)

def literalLaw (a : I) (t : Str p) := law (A.literal a t)

theorem middle (cost : A.Costs P S H) (i i' : I) (d : ℕ) (t : Str p)
    (h : Indist H δ (A.literalLaw i t) (A.literalLaw i' t)) :
    Indist S δ ((A.random t).bind (A.place P i i' d t i))
      ((A.random t).bind (A.place P i i' d t i')) := by
  change Indist S δ ((law fun r => A.holes r t).bind fun w => (A.literalLaw i t).bind (A.insert P i i' d t w))
    ((law fun r => A.holes r t).bind fun w => (A.literalLaw i' t).bind (A.insert P i i' d t w))
  refine Indist.bind (law fun r => A.holes r t) ?_
  intro w
  exact process h (cost.item i i' d t w)

theorem edge (cost : A.Costs P S H) (small : ∀ j, (P j).Private S ε)
    (i i' : I) (d : ℕ) (t : Str p) (at_t : (A.order t).val = d) (b : Bool)
    (tree : Omitted A.G id t H ζ) :
    Indist S (Fintype.card J*ε + Fintype.card V*ζ)
      (A.real P i i' (if b then d+1 else d))
      ((A.random t).bind (A.place P i i' d t (if b then i' else i))) := by
  refine Indist.trans ?_ (process (A.replace t tree) (cost.wire i i' d t _))
  refine Indist.bind (unif (Root V k)) ?_
  intro r
  exact A.rewrite_items P small (A.entry i i' d t at_t b r)

theorem privacy (cost : A.Costs P S H) (small : ∀ j, (P j).Private S ε)
    (tree : ∀ t : Str p, Omitted A.G id t H ζ)
    (garble : ∀ i i' : I, ∀ t, A.run i t = A.run i' t →
      Indist H δ (A.literalLaw i t) (A.literalLaw i' t))
    (i i' : I) (eq : A.run i = A.run i') :
    let e := (Fintype.card J:ℝ)*ε
    let a := e + Fintype.card V*ζ
    Indist S (e + (2:ℝ)^p*(a + δ + a) + e) (A.real P i i 0) (A.real P i' i' 0) := by
  intro e a
  have first : Indist S e (A.real P i i 0) (A.real P i i' 0) := by
    refine Indist.bind (unif (Root V k)) fun r => A.rewrite_items P small ?_
    intro j
    funext x
    simp [item,filling]
  have last : Indist S e (A.real P i i' (2^p)) (A.real P i' i' 0) := by
    refine Indist.bind (unif (Root V k)) fun r => A.rewrite_items P small ?_
    intro j
    funext x
    simp [item,filling,(A.order x).isLt]
  have path : Indist S (((2^p : ℕ):ℝ)*(a+δ+a)) (A.real P i i' 0) (A.real P i i' (2^p)) := by
    apply Indist.chain (H := A.real P i i')
    intro d hd
    let t := A.order.symm ⟨d,hd⟩
    have ht : (A.order t).val = d := by simp [t]
    have h := A.edge (ζ := ζ) P cost small i i' d t ht
    exact ((h false (tree t)).trans
      (A.middle P cost i i' d t (garble i i' t (congrFun eq t)))).trans (h true (tree t)).symm
  rw [Nat.cast_pow,Nat.cast_ofNat] at path
  exact (first.trans path).trans last

end Layout
end CompactFE.Topology
