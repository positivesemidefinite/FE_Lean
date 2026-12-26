module
public import FE.TapeTest
@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine Concrete Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def SmallTape (i : Index) (Q W S : ℕ) (step : Step i.2 W) (bit : Bool)
    (x : Branches u sel i) (v : Bundle i.2 (k u sel i)) (t : Str (b u i)) (J : IDs Q i.1) :=
  ∀ fuel ≤ Q, ∀ st old log a j (raw : Str W) (f : Query i.2), request raw = some f →
    Testable S (D.tapeScore O i Q W step bit x v t J fuel st old log a j f)

structure TapeCase (u : ℕ) (sel : Bool) (c : ℕ) extends SendCase u sel c where
  x : Branches u sel p
  v : Bundle p.2 (k u sel p)
  fuel : ℕ
  left : fuel ≤ (p.1+2)^c
  j : Str p.1
  mem : MonitorMachine.State p.2 ((p.1+2)^c) w

theorem tape_budget (h : D.Narrow O) (printer : PPT (D.puncturedKey O))
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ W ≤ (l+2)^c, ∀ step : Step n W,
    HasCirc step ((l+2)^c) → ∀ bit x v t (J : IDs ((l+2)^c) l),
      D.SmallTape O (l,n) ((l+2)^c) W (hardness ρ (shortDim u (l,n))) step bit x v t J := by
  let A := TapeCase u sel c
  let Q := fun i : A => (i.p.1+2)^c
  let base := fun i : A => enc (i.p,Q i,i.w,(D.family O).width i.p,i.bit)
  let data := fun i : A => (((i.m,i.r,i.t,i.J),i.x,i.v),i.fuel,i.j,i.mem)
  let e := fun i : A => Complexity.Tree.node (base i) (enc (data i))
  have p0 : PTime base (fun i => i.p) := PTree.self.fst
  have q0 : PTime base Q := PTree.self.snd.fst
  have w0 : PTime base (fun i => i.w) := PTree.self.snd.snd.fst
  have S := advice_data (u := u) (sel := sel) p0 q0
    (fun i => i.m) (fun i => i.r) (fun i => i.t) (fun i => i.J)
  have L := (q0.pbound.of_le (m := fun i => i.fuel) (fun i => i.left)).size_enc_nat
  have J := (PSpace.cube p0.fst).bounded.psize (fun i => i.j)
  have M := (MonitorMachine.state_bound p0.snd w0 q0).psize (fun i => i.mem)
  have X := (branch_space p0 u sel).bounded.psize (fun i => i.x)
  have V := (bundle_space p0 u sel).bounded.psize (fun i => i.v)
  have sd : PSize base data := (S.pair (X.pair V)).pair (L.pair (J.pair M))
  have P : PBound base (fun i => (e i).size) := (PBound.size.add sd).add (.const 1)
  have H := D.advice_base O (p := fun i : A => i.p) (w := fun i => i.w) (q := Q)
    h (c := c) (fun _ => rfl) (fun i => i.message) (fun i => i.width) (fun i => i.bit)
  have hp : PTime e (fun i => i.p) := PTree.self.fst.fst
  have hq : PTime e Q := PTree.self.fst.snd.fst
  have hw : PTime e (fun i => i.w) := PTree.self.fst.snd.snd.fst
  have hb : PTime e (fun i => i.bit) := PTree.self.fst.snd.snd.snd.snd
  have hd : PTime e data := PTree.self.snd
  have mem : PTime e (fun i => i.mem) := hd.snd.snd.snd
  have F := readQuery_time hp.snd hw mem.snd.snd.snd.snd.snd
  obtain ⟨B,hB,tests⟩ := D.tape_test O (step := fun i : A => i.step) h.1.samplers printer hp hq hw hb
    hd.fst.snd.fst hd.fst.snd.snd hd.fst.fst.snd.snd.fst hd.fst.fst.snd.snd.snd hd.snd.fst
    mem.snd.snd.snd.snd.fst mem.snd.fst mem.snd.snd.fst mem.snd.snd.snd.fst
    hd.snd.snd.fst F (fun i => i.gates)
  have final : PBound (fun i : A => enc i.p.1) B := (hB.pull_of_size id P).pull_of_size id H
  filter_upwards [small_test (p := fun i : A => i.p) final hr hr' hu] with l hl
  intro n hn w hw step hs bit x v t J fuel hle st old log a j raw f he
  let i : A := ⟨⟨(l,n),w,hn,hw,step,hs,bit,0,0,t,J⟩,x,v,fuel,hle,j,MonitorMachine.start old log a st raw⟩
  rw [← readQuery_eq he]
  exact (tests i).mono (hl i rfl)

end CompactFE.Dynamic.Construction

