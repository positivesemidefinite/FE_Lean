module
public import FE.Dynamic
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Reduction for a single construction. N bounds the requests in an
observer's reduction. The construction and the issue algorithm never use N. -/
noncomputable section
namespace CompactFE.Dynamic.Core
open Complexity Cryptography AnyInput Target Programs Local Concrete
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 3200000
variable {n a b k l w S N Q B c : ℕ} {M : Type} [Bits M] {η ε γ ζ : ℝ}
variable (C : Core n a b k l M) (P : Printed C.sender) (K : ∀ f, Printed (C.reader f))

def result (f : Query n) (y : Answer) : Str f.1 :=
  fun i => if h : i.val < y.1 then y.2 ⟨i.val,h⟩ else 0
@[simp] theorem result_eval (f : Query n) (x : Str n) : result f (queryEval f x) = f.2.run x := by
  funext i
  simp [result,queryEval]
def fake (f : Query n) (y : Answer) :=
  (simulate f (C.pad f) (result f y)).map fun z => (store z.1,z.2)

structure Supplies (Q S N B c : ℕ) (γ ζ : ℝ) : Prop where
  tag : Indist S γ (C.maps.bind fun m => law fun σ => (m,C.tag m σ)) (C.maps.prod (unif (Str b)))
  tree : Pseudorandom (law C.G) B ζ
  root : Pseudorandom (law C.R) B ζ
  final : Pseudorandom (law C.out) B ζ
  treeCost : HasCirc C.G c
  rootCost : HasCirc C.R c
  finalCost : HasCirc C.out c
  tape : ∀ f, querySize f ≤ N → Pseudorandom (law (C.tape f)) B ζ
  tapeCost : ∀ f, querySize f ≤ N → HasCirc (C.tape f) c
  garble : ∀ f, querySize f ≤ N → Pseudorandom (law (C.pad f)) B ζ
  room : S + 1*c + (1*b + 1)*(b*c) ≤ B
  maskRoom : S + Q*c + Q*(l*c) ≤ B
  gcRoom : S + (2*S+1)*2 ≤ B

theorem private_key (h : ∀ f, querySize f ≤ N → (K f).Private S ε)
    (f : Query n) (j : Str l) (r s : Str k) (t : Str b) :
    let D := C.tests P K S N
    On D.readTests ε f (D.secret f j r s)
      (D.punctureSecret f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t)) := by
  intro D test cost
  let z := C.reader f (j,.inl (r,s)) t
  have eq : C.reader f (j,.inl (r,s)) =
      C.reader f (j,.inr (cut C.G r t,cut C.G s t,z)) :=
    read_eq C.G C.R C.mask (fun _ : Unit => C.gc f) () j r s t
  have g := cost.2.bound (h f cost.1 _ _ eq)
  have he : recover f (D.scheme.read f j r s t) = z := by
    change recover f ((C.code P K).scheme.read f j r s t) = _
    rw [read_encoded,recover_save]
  change |((K f).issue (j,.inl (r,s))).ex (fun x => test (string x)) -
    ((K f).issue (j,.inr (cut C.G r t,cut C.G s t,recover f (D.scheme.read f j r s t)))).ex
      (fun x => test (string x))| ≤ _
  rw [he]
  exact g

def OffImage (S : ℕ) (ε : ℝ) :=
  ∀ m r t, t ∉ Set.range (C.tag m) →
    Indist S ε (P.issue (m,.inl r)) (P.issue (m,.inr (cut C.G r t)))

theorem security (h : C.Supplies Q S N B c γ ζ)
    (good : P.Correct η) (pub : C.OffImage P S ε)
    (key : ∀ f, querySize f ≤ N → (K f).Private S ε) :
    (C.tests P K S N).Security S η ε γ (missingLoss b ζ) := by
  refine ⟨fun m r => good (m,.inl r),h.tag,
    pub,
    fun f j r s t _ => C.private_key P K key f j r s t,
    fun t => omitted C.G C.R t h.tree h.root h.treeCost h.rootCost h.room,?_⟩
  intro t f test cost
  exact cost.2.bound (omitted C.G (C.tape f) t h.tree (h.tape f cost.1)
    h.treeCost (h.tapeCost f cost.1) h.room)

theorem table_privacy (h : C.Supplies Q S N B c γ ζ) (x : Str n) (f : Query n) :
    let D := C.tests P K S N
    On D.tableTests (tableLoss (n+2) N N ζ) f (Literals.selected D.tables x f)
      (C.fake f (D.eval f x)) := by
  intro D test cost
  have hz := Indist.nonneg h.tree
  have le : tableLoss (n+2) f.1 f.2.1 ζ ≤ tableLoss (n+2) N N ζ := by
    have e : f.2.1 + f.1 ≤ N := cost.1
    unfold tableLoss
    simp only [GC.Nodes,Fintype.card_sum,Fintype.card_fin]
    gcongr <;> omega
  have p := cost.2.bound (Indist.mono (AnyInput.privacy f (C.pad f) x
    (h.garble f cost.1) h.gcRoom) le_rfl le)
  change |(Literals.selected D.tables x f).ex test - (C.fake f (queryEval f x)).ex test| ≤ _
  unfold fake
  rw [result_eval]
  simp only [D,Literals.selected,Variable.tables,tests,code,Law.ex_map,law,load_store,save]
  exact p

variable (A : Observer M (Str P.width) n b k l (Query n) BitsOut)
structure Cost (Q S N : ℕ) : Prop where
  first : ∀ i, (C.tests P K S N).Costs A i Q S
  mask : ∀ j : IDs Q l, Function.Injective j → ∀ m u t p v z i,
    let D := C.tests P K S N
    Testable S (fun pad => Literals.rows D.P j (D.fiber A Q m u t v) D.tables
      (D.literalPost p t j) (side i v) z (transpose pad))
  tables : ∀ j : IDs Q l, Function.Injective j → ∀ m u t p v z i,
    let D := C.tests P K S N
    FitsAt D.tableTests (D.fiber A Q m u t v z) (Literals.release D.P j (D.literalPost p t j) z)
      (fun _ => Literals.selected D.tables (side i v))

theorem private_inputs (h : C.Supplies Q S N B c γ ζ) (cost : C.Cost P K A Q S N) :
    (C.tests P K S N).Private A S Q (maskingLoss Q l ζ) (tableLoss (n+2) N N ζ) C.fake := by
  refine ⟨?_, C.table_privacy P K h, cost.mask,cost.tables⟩
  intro j hj
  exact hidden_pads C.G C.out h.tree (Indist.mono h.final (by have := h.maskRoom; omega) le_rfl)
    h.treeCost h.finalCost h.maskRoom hj

theorem bounds (h : C.Supplies Q S N B c γ ζ) (cost : C.Cost P K A Q S N)
    (good : P.Correct η) (pub : C.OffImage P S ε)
    (key : ∀ f, querySize f ≤ N → (K f).Private S ε) (he : 0 ≤ ε) :
    let I := (C.code P K).scheme
    let Δ := |accept queryEval A false I.real - accept queryEval A true I.real|
    let L := loss a b Q η ε γ (missingLoss b ζ)
    let R := n*maskingLoss Q l ζ + Q*tableLoss (n+2) N N ζ
    Δ ≤ 2*L + 2^(2*n+1)*R + (Q.choose 2:ℝ)/2^l ∧
    (∀ v, (∀ pk, Announces v (A pk)) → Δ ≤ 2*L + 2*R + (Q.choose 2:ℝ)/2^l) := by
  have hz := Indist.nonneg h.tree
  have hd : 0 ≤ missingLoss b ζ := by unfold missingLoss; positivity
  have ha : 0 ≤ maskingLoss Q l ζ := by unfold maskingLoss; positivity
  have hb : 0 ≤ tableLoss (n+2) N N ζ := by unfold tableLoss; positivity
  have sec := C.security P K h good pub key
  have pri := C.private_inputs P K A h cost
  let D := C.tests P K S N
  exact ⟨D.adaptive A sec cost.first pri he hd ha hb,
    fun v sel => D.selective A v sel sec cost.first pri he hd ha hb⟩

end CompactFE.Dynamic.Core
