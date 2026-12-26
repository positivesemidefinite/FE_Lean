module
public import FE.RandomTests
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A clocked chain of random transitions uses one independent block of
coins per tick. The proof allows the transition and all intermediate
states to depend on the input of the test. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Stretch
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 800000

def ticks {V : Type} (step : V → Law V) : ℕ → V → Law V
  | 0, x => Law.pure x
  | n+1, x => (step x).bind (ticks step n)

theorem ticks_law {V R : Type} [Finite R] [Nonempty R]
    (step : V → Law V) (f : V × R → V) (h : ∀ x, step x = law fun r => f (x,r))
    (n : ℕ) (x : V) :
    ticks step n x = law fun w : Fin n → R => (List.ofFn w).foldl (fun s r => f (s,r)) x := by
  induction n generalizing x with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks,h,law_bind,law_finCons]
    apply Law.bind_congr
    intro r
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.foldl_cons]
    exact ih _

variable {α : Type} {e : α → Complexity.Tree} {X : α → Type} [∀ i, Coded (X i)]
    {n : α → ℕ} {x : ∀ i, X i}

theorem Sample.pure (h : PTime e x) : Sample e (fun i => Law.pure (x i)) :=
  ⟨fun _ => 0,fun i _ => x i,.const _,h.weaken,fun i => (law_const _).symm⟩

theorem Sample.space [∀ i, Bits (X i)] [∀ i, Coded (Idx (X i))]
    [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)] [∀ i, Finite (X i)]
    (h : PSpace e X) : Sample e (fun i => unif (X i)) :=
  ⟨fun i => len (X i),fun i => readWires (X i) le_rfl,PTime.len h.idx,
    wires_time (h.pull Sigma.fst ptree_ext) _ PTime.var,fun i => (wires_uniform _ le_rfl).symm⟩

theorem sample_ticks (h : Bounded e X) (hn : PTime e n) (hx : PTime e x)
    {step : ∀ i, X i → Law (X i)}
    (hs : Sample (ext e X) (fun p => step p.1 p.2)) :
    Sample e (fun i => ticks (step i) (n i) (x i)) := by
  obtain ⟨m,f,hm,hf,H⟩ := fixed_coins (μ := step) h hs
  let R := fun i => Str (m i)
  let W := fun i => Fin (n i) → R i
  have space : PSpace e W := .arrow (.fin hn) (.cube hm)
  let g := fun i (w : W i) => (List.ofFn w).foldl (fun s r => f i (s,r)) (x i)
  have hg : PTime (ext e W) (fun p => g p.1 p.2) := by
    have t : PTime (ext e W) (fun p => List.ofFn p.2) :=
      PTime.ofFn hn.weaken (PTime.var (ι := W)).unlam
    refine PTime.foldl (h.pull _ ptree_ext) t hx.weaken ?_
    let A := Σ p : Σ q : Σ i, W i, X q.1, R p.1.1
    exact hf.pull (fun p : A => ⟨p.1.1.1,p.1.2,p.2⟩)
      (PTree.self.fst.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))
  have eq : (fun i => ticks (step i) (n i) (x i)) = fun i => (unif (W i)).map (g i) :=
    funext fun i => ticks_law _ (f i) (H i) _ _
  rw [eq]
  exact (Sample.space space).map (f := g) hg

end CompactFE.Machine
