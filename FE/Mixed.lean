module
public import FE.Reduction
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A bounded interface for variable gate counts and variable output lengths
in one transcript. The bound is common to the experiment. -/
noncomputable section
namespace CompactFE.Mixed
open Complexity Cryptography Concrete Small Programs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000
variable {n w a b k l q : ℕ} {M T U V : Type}

abbrev Request (n w : ℕ) := {f : Query n // querySize f ≤ w}

def eval (f : Request n w) : Str n → Answer := queryEval f.val

def outputs (f : Request n w) : Padding (Str f.val.1) w :=
  padding (by
    simp only [Str,len_fun,Fintype.card_fin,len_F2,mul_one]
    exact (Nat.le_add_left _ _).trans f.property)

theorem realize (f : Request n w) : ∃ C : Circuit n w w, ∀ x,
    C.run x = (outputs f).write (f.val.2.run x) := by
  have cost : HasCirc f.val.2.run w := by
    apply HasCirc.mono (s := f.val.2.1) _ ((Nat.le_add_right _ _).trans f.property)
    apply hasCirc_iff_gates.mpr
    refine ⟨f.val.2.2.rename (fun i => ⟨i,()⟩) (fun j => j.1),fun x => ?_⟩
    rw [Gates.run_rename]
    rfl
  obtain ⟨C,h⟩ := hasCirc_iff_gates.mp ((outputs f).writeWire.comp_circ cost)
  refine ⟨C.rename (fun i => i.1) (fun j => ⟨j,()⟩),fun x => ?_⟩
  rw [Gates.run_rename]
  exact funext fun j => congrFun (h x) ⟨j,()⟩

def expand (f : Request n w) := (realize f).choose
theorem agree (f : Request n w) (v : Str n × Str n) :
    Allowed eval f v = Allowed (fun C : Circuit n w w => C.run) (expand f) v := by
  unfold Allowed eval queryEval expand
  simp only [(realize f).choose_spec]
  exact propext (by simp only [Sigma.mk.injEq,heq_eq_eq,true_and,
    (outputs f).left.injective.eq_iff])

variable (I : Ingredients n a b k l (Circuit n w w) (Str w) M T U V)
def adapt : Ingredients n a b k l (Request n w) Answer M T U V where
  eval := eval
  maps := I.maps
  tag := I.tag
  R := I.R
  P := I.P
  garble f := I.garble (expand f)
  decode f z active := ⟨f.val.1,(outputs f).read (I.decode (expand f) z active)⟩
  packSend := I.packSend
  packRead f := I.packRead (expand f)
  sendEval := I.sendEval
  readEval f := I.readEval (expand f)

theorem correct (ev : I.eval = fun C => C.run) (gc : I.GarblingCorrect) :
    (adapt I).GarblingCorrect := by
  intro f s t x
  simp only [adapt,eval,queryEval]
  rw [gc (expand f) s t x,ev]
  change Sigma.mk _ ((outputs f).read ((realize f).choose.run x)) = _
  rw [(realize f).choose_spec,(outputs f).left _]

abbrev Key (n w l : ℕ) (V : Type) := Issued l (Request n w) V
abbrev Fixed (n w l : ℕ) (V : Type) := Issued l (Circuit n w w) V
def liftPlay :
    Play (Str n) (Request n w) (Key n w l V) (CT b n k) →
    Play (Str n) (Circuit n w w) (Fixed n w l V) (CT b n k)
  | .halt z => .halt z
  | .ask f next => .ask (expand f) fun sk => liftPlay (next (f,sk.2))
  | .challenge v next => .challenge v fun c => liftPlay (next c)

theorem announces (v : Pairing n) (A : Play (Str n) (Request n w) (Key n w l V) (CT b n k))
    (h : Announces v A) : Announces v (liftPlay A) := by
  induction A with
  | halt => trivial
  | ask f next ih => exact fun sk => ih (f,sk.2) (h _)
  | challenge => exact h

theorem same (ev : I.eval = fun C => C.run) (r : Str k) (enc : Str n → Law (CT b n k)) (i : Bool)
    (A : Play (Str n) (Request n w) (Key n w l V) (CT b n k))
    (ok : Pairing n → Prop) (old : Option (Pairing n)) :
    run eval ((adapt I).keygen r) enc i A ok old =
      run I.eval (I.keygen r) enc i (liftPlay A) ok old := by
  induction A generalizing ok old with
  | halt => rfl
  | ask f next ih =>
    rw [liftPlay,run,run]
    have h : Allowed eval f = Allowed I.eval (expand f) := by rw [ev]; exact funext (agree f)
    simp only [ih,h]
    rfl
  | challenge v next ih =>
    cases old with
    | none => simp only [liftPlay,run,ih]
    | some => rfl

theorem probability (ev : I.eval = fun C => C.run)
    (A : Observer M U n b k l (Request n w) V) (i : Bool) :
    accept eval A i (adapt I).real = accept I.eval (fun pk => liftPlay (A pk)) i I.real := by
  simp only [accept,Ingredients.real,Law.ex_map,same I ev]
  rfl

open Ingredients

def liftKeys : {q : ℕ} → Requests (Request n w) (Key n w l V) q →
    Requests (Circuit n w w) (Fixed n w l V) q
  | _, .stop => .stop
  | _+1, .ask f next => .ask (expand f) fun sk => liftKeys (next (f,sk.2))

theorem good (ev : I.eval = fun C => C.run) (pk : M × U) (f : Request n w) (j : Str l) (v : V)
    (h : I.KeyGood pk (expand f) (expand f,j,v)) :
    (adapt I).KeyGood pk f (f,j,v) := by
  intro x σ
  change Sigma.mk f.val.1 ((outputs f).read (I.dec (expand f,j,v) (I.enc pk x σ))) =
    queryEval f.val x
  rw [h x σ,ev]
  change Sigma.mk _ ((outputs f).read ((realize f).choose.run x)) = _
  rw [(realize f).choose_spec,(outputs f).left _]
  rfl

theorem failure (ev : I.eval = fun C => C.run) (pk : M × U) (r : Str k)
    (A : Requests (Request n w) (Key n w l V) q) :
    (adapt I).failure pk r A ≤ I.failure pk r (liftKeys A) := by
  induction A with
  | stop => exact le_rfl
  | ask f next ih =>
    rw [liftKeys,Ingredients.failure,Ingredients.failure]
    simp only [keygen,Law.ex_bind,Law.ex_map]
    apply Law.ex_mono
    intro j
    apply Law.ex_mono
    intro s
    apply Law.ex_mono
    intro v
    by_cases h : I.KeyGood pk (expand f) (expand f,j,v)
    · rw [if_pos h,if_pos (good I ev pk f j v h)]
      exact ih _
    · rw [if_neg h]
      split_ifs
      · exact (adapt I).failure_range _ _ _
      · exact le_rfl

open ThreeXors.Paper
variable {κ c₀ a₀ t d Q β : ℕ} {p : ObfuscatorParameters κ c₀} {γ ζ : ℝ}

/-- The same loss applies when the observer can adaptively vary both
the number of gates and the output length within the experiment. -/
theorem transfer (E : Instance n w w l t d (Package p a₀) (Package p a₀))
    (h : Guarantee (p := p) (a₀ := a₀) E Q β γ ζ) :
    let η := 1/(2:ℝ)^2^p.m
    let ε := 2^p.l/(2:ℝ)^β + η
    let A₀ := loss (shortSeed t) (2*shortSeed t) Q η ε γ (missingLoss (2*shortSeed t) ζ)
    let B₀ := n*maskingLoss Q l ζ + Q*tableLoss n w w ζ
    let J := adapt E.scheme
    (∀ R : PublicMatrix t × Package p a₀ →
        Requests (Request n w) (Key n w l (Package p a₀)) Q,
      (J.setup.ex fun z => J.failure z.1 z.2 (R z.1)) ≤ (Q+1:ℝ)*η) ∧
    (∀ A : Observer (PublicMatrix t) (Package p a₀) n (2*shortSeed t) (longSeed d) l
        (Request n w) (Package p a₀), ObserverCost E (fun pk => liftPlay (A pk)) Q (2^β) →
      let adv := |accept eval A false J.real - accept eval A true J.real|
      adv ≤ 2*A₀ + 2^(2*n+1)*B₀ + (Q.choose 2:ℝ)/2^l ∧
      (∀ v, (∀ pk, Announces v (A pk)) → adv ≤ 2*A₀ + 2*B₀ + (Q.choose 2:ℝ)/2^l)) := by
  obtain ⟨ev,hc,hs⟩ := h
  intro η ε A₀ B₀ J
  constructor
  · intro R
    apply le_trans _ (hc (fun pk => liftKeys (R pk)))
    exact Law.ex_mono E.scheme.setup (fun z => failure E.scheme ev z.1 z.2 (R z.1))
  · intro A cost
    dsimp only [J]
    rw [probability E.scheme ev A false,probability E.scheme ev A true]
    obtain ⟨ad,sel⟩ := hs (fun pk => liftPlay (A pk)) cost
    exact ⟨ad,fun v hv => sel v fun pk => announces v _ (hv pk)⟩

end CompactFE.Mixed
