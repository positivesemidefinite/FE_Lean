module
public import FE.LiteralTests
@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine Concrete Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

structure SmallLiterals (i : Index) (Q W S : ℕ) (step : Step i.2 W) (pair : Pair i.2)
    (x : Branches u sel i) (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2)
    (J : IDs Q i.1) : Prop where
  mask : ∀ msg, Testable S (D.maskScore O i Q W step msg x t y a J pair)
  tables : ∀ fuel ≤ Q, ∀ st seen c j (raw : Str W) (f : Query i.2), request raw = some f →
    Testable S (D.tableScore O i Q W step pair x t y a J fuel st seen c j f)

structure LiteralCase (u : ℕ) (sel : Bool) (c : ℕ) extends SendCase u sel c where
  x : Branches u sel p
  pair : Pair p.2
  y : Chosen u sel p
  a : Str p.2
  fuel : ℕ
  left : fuel ≤ (p.1+2)^c
  j : Str p.1
  mem : Memory ((p.1+2)^c) w

theorem literal_budget (h : D.Narrow O) (printer : PPT (D.puncturedKey O))
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ W ≤ (l+2)^c, ∀ step : Step n W,
    HasCirc step ((l+2)^c) → ∀ pair x t y a (J : IDs ((l+2)^c) l),
      D.SmallLiterals O (l,n) ((l+2)^c) W (hardness ρ (shortDim u (l,n))) step pair x t y a J := by
  let A := LiteralCase u sel c
  let Q := fun i : A => (i.p.1+2)^c
  let base := fun i : A => enc (i.p,Q i,i.w,(D.family O).width i.p,i.bit)
  let data := fun i : A => (((i.m,i.r,i.t,i.J),i.x,i.pair,i.y,i.a),i.fuel,i.j,i.mem)
  let e := fun i : A => Complexity.Tree.node (base i) (enc (data i))
  have p0 : PTime base (fun i => i.p) := PTree.self.fst
  have q0 : PTime base Q := PTree.self.snd.fst
  have w0 : PTime base (fun i => i.w) := PTree.self.snd.snd.fst
  have S := advice_data (u := u) (sel := sel) p0 q0
    (fun i => i.m) (fun i => i.r) (fun i => i.t) (fun i => i.J)
  have L := (q0.pbound.of_le (m := fun i => i.fuel) (fun i => i.left)).size_enc_nat
  have J := (PSpace.cube p0.fst).bounded.psize (fun i => i.j)
  have M := (memory_bound q0 w0).psize (fun i => i.mem)
  have X := (branch_space p0 u sel).bounded.psize (fun i => i.x)
  have B := (PSpace.cube p0.snd).bounded
  have V := (B.prod B).psize (fun i => i.pair)
  have Y := (chosen_space p0 u sel).bounded.psize (fun i => i.y)
  have Z := B.psize (fun i => i.a)
  have sd : PSize base data := (S.pair (X.pair (V.pair (Y.pair Z)))).pair (L.pair (J.pair M))
  have P : PBound base (fun i => (e i).size) := (PBound.size.add sd).add (.const 1)
  have H := D.advice_base O (p := fun i : A => i.p) (w := fun i => i.w) (q := Q)
    h (c := c) (fun _ => rfl) (fun i => i.message) (fun i => i.width) (fun i => i.bit)
  have hp : PTime e (fun i => i.p) := PTree.self.fst.fst
  have hq : PTime e Q := PTree.self.fst.snd.fst
  have hw : PTime e (fun i => i.w) := PTree.self.fst.snd.snd.fst
  have hd : PTime e data := PTree.self.snd
  have mem : PTime e (fun i => i.mem) := hd.snd.snd.snd
  have F := readQuery_time hp.snd hw mem.snd.snd.snd.snd
  have ht := hd.fst.fst.snd.snd.fst
  have hx := hd.fst.snd.fst
  have hv := hd.fst.snd.snd.fst
  have hy := hd.fst.snd.snd.snd.fst
  have ha := hd.fst.snd.snd.snd.snd
  have hj := hd.fst.fst.snd.snd.snd
  obtain ⟨B,hB,tests⟩ := D.table_test O (step := fun i : A => i.step) h.1.samplers printer hp hq hw
    hv hx ht hy ha hj hd.snd.fst mem.snd.snd.snd.fst mem.snd.fst mem.snd.snd.fst
    hd.snd.snd.fst F (fun i => i.gates)
  obtain ⟨C,hC,masks⟩ := D.mask_test O (step := fun i : A => i.step) h.1.samplers printer hp hq hw
    hx ht hy ha hj hv mem.snd.snd.snd.snd (fun i => i.gates)
  have final : PBound (fun i : A => enc i.p.1) B := (hB.pull_of_size id P).pull_of_size id H
  have final' : PBound (fun i : A => enc i.p.1) C := (hC.pull_of_size id P).pull_of_size id H
  filter_upwards [small_test (p := fun i : A => i.p) final hr hr' hu,
    small_test (p := fun i : A => i.p) final' hr hr' hu] with l hl hl'
  intro n hn w hw step hs pair x t y a J
  constructor
  · intro msg
    let i : A := ⟨⟨(l,n),w,hn,hw,step,hs,false,0,0,t,J⟩,x,pair,y,a,0,Nat.zero_le _,0,
      live false (Fin.last _) 0 msg⟩
    exact (masks i).mono (hl' i rfl)
  · intro fuel hle st seen c' j raw f he
    let i : A := ⟨⟨(l,n),w,hn,hw,step,hs,false,0,0,t,J⟩,x,pair,y,a,fuel,hle,j,live seen c' st raw⟩
    rw [← readQuery_eq he]
    exact (tests i).mono (hl i rfl)

end CompactFE.Dynamic.Construction


