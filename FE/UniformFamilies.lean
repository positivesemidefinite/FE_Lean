module
public import FE.DecodeAlgorithm
public import FE.ProgramTime
public import FE.ReadTime
public import FE.RequestTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniformity and security must concern the same choice of the two print
jobs. The remaining four interfaces are the two printers and the two
published program evaluators. Garbled-table decoding is proved below. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1700000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def readProgram (i : Index) (x : ReadInput u i) :=
  ((D.family O).code i).readEval x.1 x.2.1 x.2.2
def decodeProgram (i : Index) (x : DecodeInput u sel i) :=
  ((D.family O).code i).decode x.1 x.2.1 x.2.2

structure UniformPrograms : Prop where
  publicPrinter : PPT (D.printPublic O)
  keyPrinter : PPT (D.printReader O)
  seed : Efficient (D.Evaluation O)
  reader : Efficient (D.readProgram O)

theorem decoder_uniform (h : D.Samplers) : Efficient (D.decodeProgram O) := by
  let A := Σ i : Index, DecodeInput u sel i
  have p : PTime enc (fun x : A => x.1) := PTree.self.fst
  have f : PTime enc (fun x : A => x.2.1) := PTree.self.snd.fst
  have s : PTime enc (fun x : A => x.2.2.1) := PTree.self.snd.snd.fst
  have v : PTime enc (fun x : A => x.2.2.2) := PTree.self.snd.snd.snd
  exact (readSheet_time (D := fun x : A => D.long x.1) (dims p u sel).2
    (fun x => lp u sel x.1) (fun x => h.long x.1) p.snd f s v).polyTime

theorem decrypt_uniform (h : D.Samplers) (r : Efficient (D.readProgram O)) :
    Efficient (fun i (z : Key i × Cipher u sel i) => ((D.family O).code i).scheme.dec z.1 z.2) :=
  decryption (u := u) (sel := sel) D.long (D.readProgram O) (D.decodeProgram O) h.long r
    (D.decoder_uniform O h)

theorem program_machines (h : D.Samplers) (p : D.UniformPrograms O) : D.Machines O :=
  ⟨D.setup_uniform O p.publicPrinter,D.issue_uniform O p.keyPrinter,
   D.encrypt_uniform O h p.seed,D.decrypt_uniform O h p.reader⟩

theorem program_families (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, (∃ D : Construction κ c₀ u sel, D.Costed O) ∧
        ∀ D : Construction κ c₀ u sel, D.Costed O →
          Correct (D.family O) ∧ D.Compact O ∧
          (∀ i, Fintype.card (Cipher u sel i) = 2^(b u i + i.2*(1+k u sel i))) ∧
          Efficient (fun (i : Index) (x : PublicMatrix (shortDim u i) × Str (a u i)) =>
            ((D.family O).code i).tag x.1 x.2) ∧
          (Efficient (D.Evaluation O) → Efficient (D.family O).encrypt) ∧
          (D.ControllerCost O ρ → Secure (D.family O)) ∧
          (D.UniformPrograms O → Uniform (D.family O)) ∧
          (D.UniformPrograms O → D.ControllerCost O ρ → Satisfies (D.family O)) := by
  obtain ⟨u,hu,κ,hκ,c₀,a₀,z,O,hO,h⟩ := compact_families hr hr' lwe
  refine ⟨u,hu,κ,hκ,c₀,a₀,z,O,hO,fun s => ⟨(h s).1,fun D hD => ?_⟩⟩
  obtain ⟨hc,hs,hl,hsec,hm,ha⟩ := (h s).2 D hD
  have sm := hD.1.1.samplers
  exact ⟨hc,hs,hl,D.tag_uniform O sm,D.encrypt_uniform O sm,hsec,
    fun p => hm (D.program_machines O sm p),fun p => ha (D.program_machines O sm p)⟩

end CompactFE.Dynamic.Construction
