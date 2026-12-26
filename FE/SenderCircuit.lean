module
public import FE.SharedCircuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single public circuit for the two sender programs. -/
noncomputable section
namespace CompactFE.Dynamic.Core
open Target Complexity Cryptography Topology
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n a b k l g c : ℕ} {M : Type} [Bits M] (C : Core n a b k l M)

def senderPrice (m a b k g c : ℕ) :=
  branchPrice m k (b+b*k) a (1+k) (walk b k g+c)
    (c+2*b+(siblingsWork b k g+c)+3*(1+k))

theorem sender_program (hg : HasCirc C.G g)
    (ht : HasCirc (fun z : M × Str a => C.tag z.1 z.2) c) :
    ∃ F : Program C.seed, IsProj F.read ∧ F.n + querySize F.f = senderPrice (len M) a b k g c := by
  let X := M × Str k × Str a
  let Y := M × Siblings b k × Str a
  have H : HasCirc (fun z : X => (z.2.1,C.tag z.1 z.2.2)) c := by
    exact (((IsProj.id.snd.fst).hasCirc (s := 0)).prodMk
      (ht.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd))).mono (by omega)
  have R : HasCirc (fun z : X => C.seed (z.1,.inl z.2.1) z.2.2) (walk b k g+c) := by
    have T := (hasCirc_ggm hg).comp H
    exact (((IsProj.const (1:F2)).hasCirc (s := 0)).prodMk T).mono
      (by simp [walk])
  have tag : HasCirc (fun z : Y => C.tag z.1 z.2.2) c :=
    ht.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd)
  have key : HasCirc (fun z : Y => z.2.1) 0 := IsProj.id.snd.fst.hasCirc
  have point : HasCirc (fun z : Y => z.2.1.1 0) 0 :=
    (IsProj.apply 0).comp_circ (IsProj.id.fst.comp_circ key)
  have T := (siblings_cost hg).comp (key.prodMk tag)
  have P : HasCirc (fun z : Y => C.seed (z.1,.inr z.2.1) z.2.2)
      (c+2*b+(siblingsWork b k g+c)+3*(1+k)) := by
    refine (((tag.eqTest point).ite ((IsProj.const (0 : Lbl k)).hasCirc (s := 0))
      (((IsProj.const (1:F2)).hasCirc (s := 0)).prodMk T)).mono ?_).congr fun z => ?_
    · simp [Lbl]
    · simp [seed]
  obtain ⟨F,w,hF⟩ := branches C.seed R P
  exact ⟨F,w,by simpa [senderPrice,Siblings,PuncturedKey,Lbl] using hF⟩

end CompactFE.Dynamic.Core
