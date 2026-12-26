module
public import FE.Printing
public import FE.BatchTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Running the obfuscator and its evaluator, including generation
of the common reference string and conversion to binary programs. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Small Dynamic ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {κ c₀ a₀ z : ℕ} {O : Obf κ c₀ a₀}
    {P : α → ObfuscatorParameters κ c₀}

theorem publish_time (ho : ObfuscationWorks κ c₀ a₀ z O)
    (hp : PTime e P) (hl : PTime e fun i => (P i).length a₀)
    {c : ∀ i, Description (P i).l (P i).t (P i).t} (hc : PTime e c) :
    Sample e fun i => publish (P i) (O (P i)) (c i) := by
  let R := fun i => Package (P i) a₀
  have spc : PSpace e R := .prod (.cube hl) (.cube hl)
  have w : PTime (ext e R) (fun u => u.2) := PTime.var
  have obs := ho.efficient.1.ptime.pull
    (fun u : Σ i, R i => ⟨P u.1,u.2.1,c u.1,u.2.2⟩)
    (PTree.node hp.weaken (w.fst.pair (hc.weaken.pair w.snd)))
  exact (Sample.space spc).map (Y := R)
    (f := fun i w => (w.1,(O (P i) w.1).obf (c i,w.2))) (w.fst.pair obs)

variable {I X Y : α → Type} {run : ∀ i, I i → X i → Y i}
    (J : ∀ i, Job κ c₀ (run i))

theorem job_issue (ho : ObfuscationWorks κ c₀ a₀ z O)
    (hp : PTime e fun i => (J i).p) (hl : PTime e fun i => (J i).p.length a₀)
    {x : ∀ i, I i} (hc : PTime e fun i => (J i).compile.code (x i)) :
    Sample e fun i => ((J i).print O).issue (x i) := by
  have draw := publish_time ho hp hl hc
  have R := (PSpace.cube hl).prod (.cube hl)
  exact draw.map (Y := fun i => Str ((J i).print O).width)
    (f := fun i => (ordered (X := Package (J i).p a₀) le_rfl).write)
    (write_time ((PSpace.cube hl.weaken).prod (.cube hl.weaken))
      (PTime.len R.idx).weaken (fun _ => le_rfl) PTime.var)

theorem job_eval [∀ i, Coded (Y i)] (ho : ObfuscationWorks κ c₀ a₀ z O)
    (hp : PTime e fun i => (J i).p) (hl : PTime e fun i => (J i).p.length a₀)
    {w : ∀ i, Str ((J i).print O).width} (hw : PTime e w)
    {x : ∀ i, X i} (hx : PTime e fun i => (J i).compile.input (x i))
    (hy : PTime (ext e fun i => Str (J i).p.t) fun u => (J u.1).compile.output u.2) :
    PTime e fun i => ((J i).print O).eval (w i) (x i) := by
  let R := fun i => Package (J i).p a₀
  let r := fun i => (ordered (X := R i) le_rfl).read (w i)
  have hr : PTime e r := read_time ((PSpace.cube hl).prod (.cube hl)) (fun _ => le_rfl) hw
  have ev := ho.efficient.2.ptime.pull
    (fun i => ⟨(J i).p,(r i).1,(r i).2,(J i).compile.input (x i)⟩)
    (PTree.node hp (hr.fst.pair (hr.snd.pair hx)))
  exact hy.pull (fun i => ⟨i,(O (J i).p (r i).1).eval ((r i).2,(J i).compile.input (x i))⟩)
    (PTree.self.node ev)

end CompactFE.Machine
