module
public import FE.ReaderCircuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Exact dimensions for the two programs before the item compiler.
The sender has no dependence on the number of input rows except
through the long dimension. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Topology AnyInput Concrete Core
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 850000
variable {u : ℕ} {sel : Bool}
def body (u : ℕ) (sel : Bool) (i : Index) := make (shortDraw u i) (longDraw u sel i) i.2 i.1

def sendBound (t d : ℕ) :=
  let k := longSeed d
  senderPrice (samples t*(t*ell t)) (shortSeed t) (2*shortSeed t) k
    ((k+k)*Interval.rawGates d) (Interval.rawGates t)

def payloadLen (n k o s : ℕ) :=
  let N := n+2+((s+(n+2))+o)
  ((N*(2*2)*(1+k)+o)+2*(1+k))+n*(2*(1+k))

def readBound (n l b d o s : ℕ) :=
  let k := longSeed d
  let c := Interval.rawGates d
  let N := n+2+((s+(n+2))+o)
  let r := n+n*(2*k)
  let t := (n+2+(n+2)*(2*k))+N*(1+2*k)
  let w := N*(2*2)*2*(1+k)
  let y := payloadLen n k o s
  readerPrice n b k l y ((k+k)*c) ((1+k)*c) (r*c) (y*GC.price k (w*c)+t*c)

theorem sender_wired (i : Index) :
    ∃ F : Program (body u sel i).seed, IsProj F.read ∧ F.n + querySize F.f =
      sendBound (shortDim u i) (longDim u sel i) := by
  let T := shortDraw u i
  let D := longDraw u sel i
  have H := Interval.raw_cost (sp u i) ⟨_,rfl⟩
  have tag : HasCirc (fun z : Stretch.State (shortDim u i) => T.tag z.1 z.2)
      (Interval.rawGates (shortDim u i)) := (wire_bits T.fits).comp_circ H
  have G := D.expand_cost (Str (k u sel i) × Str (k u sel i)) (Interval.raw_cost (lp u sel i) ⟨_,rfl⟩)
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one] at G
  have he (v : ℕ) : len (ZMod (modulus v)) = ell v := by
    change Nat.card (Fin (Nat.clog 2 (modulus v))) = _
    rw [Nat.card_fin,modulus,Nat.clog_pow _ _ (by decide)]
  obtain ⟨F,w,hF⟩ := (body u sel i).sender_program G tag
  refine ⟨F,w,?_⟩
  rw [hF]
  simp only [PublicMatrix,sendBound,len_matrix,Fintype.card_fin,he,Target.k]

theorem sender_bound (i : Index) :
    ∃ F : Program (body u sel i).seed, F.n + querySize F.f =
      sendBound (shortDim u i) (longDim u sel i) := by
  obtain ⟨F,_,h⟩ := sender_wired (u := u) (sel := sel) i
  exact ⟨F,h⟩

theorem reader_bound (i : Index) (f : Query i.2) :
    ∃ F : Program ((body u sel i).reader f), F.n + querySize F.f =
      readBound i.2 i.1 (b u i) (longDim u sel i) f.1 f.2.1 := by
  let k := Target.k u sel i
  let D := longDraw u sel i
  let C := body u sel i
  have H : HasCirc (fun w : Stretch.State (longDim u sel i) => raw D.sampler w.1 w.2)
      (Interval.rawGates (longDim u sel i)) := Interval.raw_cost (lp _ _ _) ⟨_,rfl⟩
  have G := D.expand_cost (Str k × Str k) H
  have R := D.expand_cost (Bundle i.2 k) H
  have O := D.expand_cost (Lbl k) H
  have T := D.expand_cost (TapeFor f k) H
  have P := D.expand_cost (Pke.Garble.Pads k (GC.Nodes (i.2+2) f.1 f.2.1)) H
  have two : Fintype.card F2 = 2 := ZMod.card _
  simp only [Str,Lbl,Bundle,TapeFor,Tape,GC.Randomness,Pke.Garble.Coins,Pke.Garble.Pads,
    Pke.Garble.Row,Pke.Garble.Label,Pke.V,Pke.F2,GC.Nodes,len_prod,len_fun,Fintype.card_fin,
    len_F2,mul_one,Fintype.card_prod,Fintype.card_sum,two] at G R O T P
  have W := (encoding_cost f _ P.localCirc).comp T
  obtain ⟨F,hF⟩ := C.reader_program f G O R W
  refine ⟨F,?_⟩
  rw [hF]
  simp only [k,Target.k,Target.b,Target.a,readBound,payloadLen,Payload,Literal,SheetFor,Sheet,
    Table,Pke.Garble.Garbled,Pke.Garble.Row,Pke.Garble.Label,Pke.V,Pke.F2,Active,Lbl,Rows,Str,
    GC.Nodes,
    len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,Fintype.card_prod,Fintype.card_sum,two]

end CompactFE.Dynamic.Construction
