module
public import FE.OrdinaryDescription
public import FE.JointCompiler
public import FE.LocalPrint
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Arrays Filter Shared ThreeXors.Paper Machine Small
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z p a n k d u : ℕ} {I Y : Type} {run : I → Str p → Y}

section
variable {V J : Type} [Fintype V] [Fintype J] {f : ItemState I V J p k → Str p → F2}

def Ports (B : Job κ c₀ f) :=
  (∃ h : len (Str p) ≤ B.p.l, B.compile.input = (ordered h).write) ∧
  (∃ h : len F2 ≤ B.p.t, B.compile.output = (ordered h).read)

theorem ordered_job {t : ℕ} (P : ObfuscatorParameters κ c₀)
    (hp : 0 < p) (e : P.l = p) (g : P.t = t) (hy : len F2 ≤ t)
    (hc : ∀ i, HasCirc (f i) t)
    (hj : ∀ i i' d r, HasCirc
      (fun v : Data V J F2 p k × Str p => f (i,i',d,.inr (r,v.1)) v.2) t)
    (alg : I → Root V k → Description p t t)
    (good : ∀ i r, (alg i r).run = fun v => (ordered hy).write
      (f (i,i,0,.inl r) ((ordered (X := Str p) (l := p) (by simp)).read v))) :
    ∃ B : Job κ c₀ f, B.p = P ∧ Ports B ∧ Joint B ∧
      ∀ i r, enc (B.compile.code (i,i,0,.inl r)) = enc (alg i r) := by
  subst p t
  obtain ⟨C,_,H,hx,hz,L⟩ := extend_description P hp (by simp) hy hc hj alg good
  refine ⟨⟨P,C⟩,rfl,⟨⟨_,hx⟩,⟨hy,hz⟩⟩,H,fun i r => ?_⟩
  exact congrArg enc (L i r)
end

structure Generator (u : ℕ) where
  code : ∀ i : Local.Input u, Description i.p (priceAt u i.b) (priceAt u i.b)
  fast : PTime Local.Input.view code
  width : ∀ i : Local.Input u, len F2 ≤ priceAt u i.b
  good : ∀ i x, (code i).run x = (ordered (width i)).write (Local.Input.run i x)

end CompactFE.Topology
