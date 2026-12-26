module
public import FE.SenderCircuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A reader can compute an arbitrary number of output bits. Its
public topology takes both circuits' private input data in one format. -/
noncomputable section
namespace CompactFE.Dynamic.Core
open Target Complexity Cryptography Topology AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n a b k l g c e r o h : ℕ} {M : Type} (C : Core n a b k l M)

theorem encoding_cost (f : Query n) (pad : PadFor f k) (hp : LocalCirc pad c) :
    HasCirc (AnyInput.encode f pad) (len (Payload f k) * GC.price k c) := by
  apply LocalCirc.hasCirc
  have act (i : Fin (n+2)) (v : F2) :
      LocalCirc (fun w : TapeFor f k => outer w.1 i v) (GC.price k c) := by
    have H := (GC.active (k := k) i).comp_proj
      (show IsProj (fun x : TapeFor f k => ((fun _ : Fin (n+2) => v),x.1))
        from (IsProj.const _).prodMk IsProj.id.fst)
    exact (H.mono (by unfold GC.price; omega : 2+3*k ≤ GC.price k c)).localCirc
  have U := (GC.local_encode pad (network f) hp).comp_proj
    ((IsProj.const (0 : Str (n+2))).prodMk IsProj.id)
  have Q := IsProj.id.fst.comp_local U
  refine LocalCirc.prodMk (LocalCirc.prodMk Q
    (LocalCirc.pi fun i => act (Fin.natAdd n i) 0))
    (LocalCirc.pi fun i => LocalCirc.pi fun v => act (Fin.castAdd 2 i) v)

def masksPrice (n k l g o : ℕ) :=
  n*(2*(1+3*(1+k)+(o+walk l k g)+(1+k)))

theorem masks (hg : HasCirc C.G g) (ho : HasCirc C.out o) :
    HasCirc (fun z : Str l × Bundle n k × Rows n k => wrap C.mask z.1 z.2.1 z.2.2)
      (masksPrice n k l g o) := by
  let X := Str l × Bundle n k × Rows n k
  unfold masksPrice
  conv_rhs => lhs; rw [← Fintype.card_fin n]
  apply HasCirc.pi_const
  intro i
  conv_rhs => lhs; rw [show (2:ℕ) = Fintype.card F2 from (ZMod.card 2).symm]
  apply HasCirc.pi_const
  intro v
  have bit : HasCirc (fun z : X => v + z.2.1.1 i) 1 :=
    IsProj.op (·+·) (IsProj.const v) (by unfold X; fun_prop)
  have pick (u : F2) : HasCirc (fun z : X => z.2.2 i u) 0 := IsProj.hasCirc (by unfold X; fun_prop)
  have U := GC.switch bit pick
  have V := ho.comp ((hasCirc_ggm hg).comp_proj
    (show IsProj (fun z : X => (z.2.1.2 i v,z.1)) by unfold X; fun_prop))
  exact (U.add V).mono (by simp [Lbl,walk])

def finish (f : Query n) (z : Str l × Bundle n k × Payload f k) : Payload f k :=
  (z.2.2.1,wrap C.mask z.1 z.2.1 z.2.2.2)

theorem finish_cost (hg : HasCirc C.G g) (ho : HasCirc C.out o) (f : Query n) :
    HasCirc (C.finish f) (masksPrice n k l g o) := by
  have V := (C.masks hg ho).comp_proj
    (show IsProj (fun z : Str l × Bundle n k × Payload f k => (z.1,z.2.1,z.2.2.2)) by fun_prop)
  exact ((IsProj.id.snd.snd.fst.hasCirc (s := 0)).prodMk V).mono (by omega)

def readerPrice (n b k l y g o r h : ℕ) :=
  let v := masksPrice n k l g o
  let u := siblingsWork b k g
  branchPrice l (k+k) ((b+b*k)+((b+b*k)+y)) b y
    (v+((r+walk b k g)+(h+walk b k g))) (2*b+(v+((r+u)+(h+u)))+3*y)

theorem reader_program (f : Query n) (hg : HasCirc C.G g) (ho : HasCirc C.out o)
    (hr : HasCirc C.R r) (hc : HasCirc (C.gc f) h) :
    ∃ F : Program (C.reader f),
      F.n + querySize F.f = readerPrice n b k l (len (Payload f k)) g o r h := by
  let X := Str l × (Str k × Str k) × Str b
  let Y := Str l × (Siblings b k × Siblings b k × Payload f k) × Str b
  have J : HasCirc (fun z : X => z.1) 0 := IsProj.id.fst.hasCirc
  have K : HasCirc (fun z : Y => z.1) 0 := IsProj.id.fst.hasCirc
  have V := C.finish_cost hg ho f
  have W := hasCirc_ggm (l := b) hg
  have A := W.comp_proj (show IsProj (fun z : X => (z.2.1.1,z.2.2)) by unfold X; fun_prop)
  have B := W.comp_proj (show IsProj (fun z : X => (z.2.1.2,z.2.2)) by unfold X; fun_prop)
  have R := V.comp (J.prodMk ((hr.comp A).prodMk (hc.comp B)))
  have S := siblings_cost (p := b) hg
  have U := S.comp_proj (show IsProj (fun z : Y => (z.2.1.1,z.2.2)) by unfold Y; fun_prop)
  have T := S.comp_proj (show IsProj (fun z : Y => (z.2.1.2.1,z.2.2)) by unfold Y; fun_prop)
  have pred : HasCirc (fun z : Y => if z.2.2 = z.2.1.1.1 0 then (1:F2) else 0) (2*b) := by
    have L : HasCirc (fun z : Y => z.2.2) 0 := IsProj.id.snd.snd.hasCirc
    have M : HasCirc (fun z : Y => z.2.1.1.1 0) 0 := IsProj.hasCirc (by unfold Y Siblings; fun_prop)
    exact (L.eqTest M).mono (by simp)
  have P := pred.ite (show HasCirc (fun z : Y => z.2.1.2.2) 0 from IsProj.id.snd.fst.snd.snd.hasCirc)
    (V.comp (K.prodMk ((hr.comp U).prodMk (hc.comp T))))
  obtain ⟨F,_,hF⟩ := branches (C.reader f) R (P.congr (by
    rintro ⟨j,⟨p,q,z⟩,x⟩
    simp [reader,cutRead,finish,off]))
  refine ⟨F,?_⟩
  simpa only [readerPrice,walk,Siblings,PuncturedKey,Str,len_prod,len_fun,len_F2,
    Fintype.card_prod,Fintype.card_fin,mul_one,one_mul,zero_add,add_zero] using hF

end CompactFE.Dynamic.Core
