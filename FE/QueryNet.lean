module
public import FE.NetTime
public import FE.LeafTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two dummy inputs and the shifted gates are generated directly
from the query's encoded tables. -/
noncomputable section
namespace CompactFE.AnyInput
open Complexity Cryptography Machine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {n k : α → ℕ}
    {f : ∀ i, Query (n i)}

theorem expanded_gates (hf : PTime e f) :
    UGates e (fun i => enlarge (f i).2.2) := by
  have d : PTime e (fun i => ((f i).2.2.op,(f i).2.2.left,(f i).2.2.right,(f i).2.2.out)) :=
    (PTree.snd hf).snd
  have c : UGates e (fun i => (f i).2.2) :=
    ⟨(PTree.snd hf).fst,d.fst.unlam,d.snd.fst.unlam,d.snd.snd.fst.unlam,d.snd.snd.snd.unlam⟩
  exact c.rename (ι' := fun i => Fin (n i+2)) (φ := fun _ => Fin.castAdd 2) (by ptime)

theorem network_time (hn : PTime e n) (hf : PTime e f) :
    PTime e (fun i => (network (f i)).left) ∧
    PTime e (fun i => (network (f i)).right) ∧
    PTime e (fun i => (network (f i)).out) := by
  let T := fun i => GC.Nodes (n i+2) (f i).1 (f i).2.1
  have Γ := nodes hn hf
  have o : PTime e (fun i => (f i).1) := PTree.fst hf
  have adj := GC.net_time (e := ext e T) (hn.addNat (.const 2)).weaken
    ((expanded_gates hf).pull Sigma.fst ptree_ext) (fun _ => by omega) PTime.var
  exact ⟨.lam Γ adj.1,.lam Γ adj.2,
    PTime.lam (.fin o) (PTime.inr (PTime.inr PTime.var))⟩

theorem sheet_space (hn : PTime e n) (hf : PTime e f) (hk : PTime e k) :
    PSpace e (fun i => SheetFor (f i) (k i)) := by
  have Γ := nodes hn hf
  have o : PTime e (fun i => (f i).1) := PTree.fst hf
  have label := (PSpace.const (e := e) F2).prod (PSpace.cube hk)
  exact .prod (.prod (.arrow (.prod Γ (.const (F2 × F2))) label) (.cube o))
    (.arrow (.const (Fin 2)) label)

theorem attach_time (hn : PTime e n)
    {v : ∀ i, Active (n i) (k i)} {a : ∀ i, Active 2 (k i)}
    (hv : PTime e v) (ha : PTime e a) :
    PTime e (fun i => attach (v i) (a i)) := by
  unfold attach
  ptime

end CompactFE.AnyInput
