module
public import FE.GarbleTime
public import Shared.Complexity.PolyTime.Calculus.MoreLists
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the sibling table and locating the off-path seed operate
on the polynomial list of positions of a single puncture. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Dynamic AnyInput
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {d n b l k : α → ℕ} {D : ∀ i, Draw (d i)}
    {t : ∀ i, Str (b i)} {r : ∀ i, Str (longSeed (d i))}
    {G : ∀ i, Str (k i) → Str (k i) × Str (k i)}

abbrev DoubleTime (e : α → Complexity.Tree) (G : ∀ i, Str (k i) → Str (k i) × Str (k i)) :=
  PTime (ext e fun i => Str (k i)) fun p => G p.1 p.2

theorem doubles (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) :
    DoubleTime e fun i => (D i).produce (Str (longSeed (d i)) × Str (longSeed (d i))) := by
  let R := fun i => Str (longSeed (d i))
  exact produce_time (e := ext e R) (d := fun p => d p.1) (Y := fun p => R p.1 × R p.1)
    (x := fun p => p.2) (D := fun p => D p.1) h.weaken (fun p => hd p.1) (fun p => hs p.1)
    (.prod (.cube (long h).weaken) (.cube (long h).weaken)) PTime.var

theorem sibling_space (hb : PTime e b) (hk : PTime e k) :
    PSpace e fun i => Siblings (b i) (k i) :=
  .prod (.arrow (.const (Fin 1)) (.cube hb)) (.arrow (.prod (.const (Fin 1)) (.fin hb)) (.cube hk))

theorem cut_time (hk : PTime e k) (hg : DoubleTime e G) (hb : PTime e b)
    {z : ∀ i, Str (k i)} (hz : PTime e z) (ht : PTime e t) :
    PTime e (fun i => cut (G i) (z i) (t i)) := by
  unfold DoubleTime at hg
  have B := (PSpace.cube hk).bounded
  unfold cut ggmPuncture OffPaths sibling ggm halfAt
  ptime

theorem punctured_time (hk : PTime e k) (hg : DoubleTime e G) (hb : PTime e b)
    {z : ∀ i, Siblings (b i) (k i)} (hz : PTime e z) (ht : PTime e t) :
    PTime e (fun i => ggmPunctured (G i) (z i) (t i)) := by
  unfold DoubleTime at hg
  have B := (PSpace.cube hk).bounded
  unfold ggmPunctured OffPaths sibling ggm halfAt
  ptime

theorem wrap_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hn : PTime e n) (hl : PTime e l)
    {j : ∀ i, Str (l i)} (hj : PTime e j)
    {w : ∀ i, Bundle (n i) (longSeed (d i))} (hw : PTime e w)
    {a : ∀ i, Rows (n i) (longSeed (d i))} (ha : PTime e a) :
    PTime e fun i => wrap (leaf ((D i).produce _) ((D i).produce _)) (j i) (w i) (a i) := by
  let E := ext (ext e fun i => Fin (n i)) fun _ => F2
  have M := mask_time (e := E) (d := fun p => d p.1.1) (D := fun p => D p.1.1)
    (l := fun p => l p.1.1) (r := fun p => (w p.1.1).2 p.1.2 p.2)
    (j := fun p => j p.1.1) h.weaken.weaken (fun p => hd p.1.1)
    (fun p => hs p.1.1) hw.snd.unlam.unlam hl.weaken.weaken hj.weaken.weaken
  have K := long h
  unfold wrap
  unfold E at M
  polytime

end CompactFE.Machine
