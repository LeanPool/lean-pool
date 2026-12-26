/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzxCylinderFlux

/-! Supports the binary-movie formalization, beginning with `regPin`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (C : Rival X)
/-- Set of regular paths pinned to state `e` at time `s`. -/
def regPin (s : ℝ) (e : X) := {f : RegularPath X | f.val s=e}
omit [DecidableEq X] in
omit [Fintype X] in
theorem regPin_meas [Finite X] (s : ℝ) (e : X) : MeasurableSet (regPin s e) := by
  classical
  let := Fintype.ofFinite X
  exact
    (pinPath_meas s e).preimage measurable_subtypeVal
omit [DecidableEq X] in
omit [Fintype X] in
theorem joint_regPin [Finite X] (e : X) : MeasurableSet {q : ℝ × RegularPath
    X | q.2.val q.1 = e} := by
  classical
  let := Fintype.ofFinite X
  let A :=
    {p : ℝ × RegularPath X |
      ∃ r : ℚ, p.1 < (r : ℝ) ∧ ∀ q : ℚ, p.1 < (q : ℝ) → q < r → p.2.val q = e}
  have eqn : {q : ℝ × RegularPath X | q.2.val q.1 = e} = A := by
    ext p
    obtain ⟨b, hb, agree⟩ := (p.2.property p.1).1
    constructor
    · intro h; obtain ⟨r, pr, rb⟩ := exists_rat_btwn hb;
      exact
        ⟨r, pr, fun q pq qr =>
          (agree q pq.le ((by exact_mod_cast qr : (q : ℝ) < r).trans rb)).trans h⟩
    · rintro ⟨r, pr, ok⟩; obtain ⟨q, pq, qr⟩ := exists_rat_btwn (lt_min pr hb)
      exact
        (agree q pq.le (lt_min_iff.mp qr).2).symm.trans
          (ok q pq (by exact_mod_cast (lt_min_iff.mp qr).1))
  rw [eqn]; dsimp only [A]; simp only [ofPred_exists, ofPred_and, ofPred_forall]
  apply MeasurableSet.iUnion; intro r
  apply (measurableSet_lt measurable_fst measurable_const).inter
  apply MeasurableSet.iInter; intro q
  by_cases h : q < r
  · simp only [h, true_implies]
    rw [show
        {p : ℝ × RegularPath X | p.1 < (q : ℝ) → p.2.val q = e} =
          {p | p.1 < (q : ℝ)}ᶜ ∪ Prod.snd ⁻¹' regPin q e
        by ext p; simp [regPin, imp_iff_not_or]]
    exact
      (measurableSet_lt measurable_fst measurable_const).compl.union
        ((regPin_meas ..).preimage measurable_snd)
  · simp [h]
/-- Pinned path measure normalized by the stationary mass of its pinned state. -/
def pinned (P : Measure (RegularPath X)) (s : ℝ) (e : X) :=
  (ENNReal.ofReal (C.π e))⁻¹ • P.restrict (regPin s e)
/-- Apply a state observable at each time of a regular hidden path. -/
def observeReg (c : X → Y) (f : RegularPath X) (t : ℝ) := c (f.val t)
omit [DecidableEq X] [Fintype Y] [MeasurableSingletonClass Y] in
omit [Fintype X] in
theorem observeReg_meas [Finite X] (c : X → Y) : Measurable (observeReg c) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval fun t => (measurable_of_countable c).comp ((measurable_pi_apply t).comp
          measurable_subtypeVal)
/-- Use a constant observed value before the cut time and the observed path from that time
onward. -/
def spliceRead (c : X → Y) (y : Y) (s : ℝ) (f : RegularPath X) (t : ℝ) := if t<s then y else c
    (f.val t)
omit [DecidableEq X] in
omit [Fintype Y] [MeasurableSingletonClass Y] in
omit [Fintype X] in
theorem spliceRead_meas [Finite X] (c : X → Y) (y : Y) : Measurable (fun p :
    ℝ×RegularPath X => spliceRead c y p.1 p.2) := by
  classical
  let := Fintype.ofFinite X
  apply Measurable.of_eval;intro t
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
    (((measurable_pi_apply t).comp (observeReg_meas c)).comp measurable_snd)
/-- Pull an observed-state frame back to its hidden-state constraint without changing the time. -/
def liftObs (c : X → Y) (q : Obs Y) : Obs X := (q.1,c ⁻¹' q.2)
omit [Fintype Y] in
theorem traceMeas [Finite Y] (l : List (Obs Y)) : MeasurableSet (traceEvent l) := by
  let : Fintype Y := Fintype.ofFinite Y
  induction l with
  | nil => simp [traceEvent]
  | cons q l ih =>
    have eq : traceEvent (q::l)=((fun f :
      ℝ→Y => f q.1) ⁻¹' q.2) ∩ traceEvent l := by ext f;simp [traceEvent]
    rw [eq];
    exact ((measurable_pi_apply _) (Set.Countable.measurableSet (Set.to_countable _))).inter ih
omit [Fintype Y] in
omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem realFrames_eq [Finite Y]
    (c : X → Y) (s : ℝ) (e : X) (l : List (Obs Y)) (ord : weakFrames l) (lo :
    ∀ q ∈ l, s ≤ q.1) :
    traceMass (rivalSkeleton C) (some (s,e)) (l.map
      (liftObs c))=ENNReal.ofReal (realFrames C c s e l) := by
  let : Fintype Y := Fintype.ofFinite Y
  classical
  induction l generalizing s e with
  | nil => simp [traceMass,realFrames]
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    have st : s≤t:=lo (t,E) List.mem_cons_self
    have nn (j : X) := (native_flow C (t-s) (sub_nonneg.mpr st) e).1 j
    have n2 (j : X) := frames_nn C c l t j ord.of_cons (List.pairwise_cons.mp ord).1
    simp only [List.map_cons,liftObs,traceMass,realFrames,walk,rivalSkeleton,rivalStep,mem_preimage]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (nn j)
      (by split <;> first | exact n2 j | exact le_rfl))]
    apply Finset.sum_congr rfl;
    intro j _;
    rw [ENNReal.ofReal_mul (nn j)];
    by_cases h : c j∈E <;> simp only [h,ite_true,ite_false,ENNReal.ofReal_zero,mul_zero];
    congr 1
    exact ih _ _ ord.of_cons (List.pairwise_cons.mp ord).1
omit [Fintype Y] in
theorem actual_frames [Finite Y] (P : Measure (RegularPath X))
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (c : X → Y) (s : ℝ) (e : X)
    (l : List (Obs Y)) (ord : weakFrames l) (lo : ∀ q ∈ l, s ≤ q.1) :
    pinned C P s e (observeReg c ⁻¹' traceEvent l) = ENNReal.ofReal (realFrames C c s e l) := by
  classical
  let := Fintype.ofFinite Y
  let L := (s, ({ e } : Set X)) :: l.map (liftObs c)
  have ordL : weakFrames L :=
    List.pairwise_cons.mpr
      ⟨fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact lo q hq,
        ord.map _ (fun _ _ h => h)⟩
  have eq : (observeReg c ⁻¹' traceEvent l) ∩ regPin s e = Subtype.val ⁻¹' traceEvent L := by
    ext f
    change ((∀ q ∈ l, c (f.val q.1) ∈ q.2) ∧ f.val s = e) ↔ ∀ q ∈ L, f.val q.1 ∈ q.2
    simp only [L, List.forall_mem_cons, List.forall_mem_map, liftObs, mem_singleton_iff,
      mem_preimage];
    tauto
  rw [pinned, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply ((traceMeas _).preimage (observeReg_meas c)), eq, ←
    Measure.map_apply measurable_subtypeVal (traceMeas L),
    hidden_weak_rectangles _ law (fun t x y => by rw [rival_instant]; split <;> simp_all) L
      ordL]
  simp only [L, traceMass, rivalSkeleton, rivalStep, mem_singleton_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (C.positive e)).ne' ENNReal.ofReal_ne_top,
    one_mul]
  exact realFrames_eq C c s e l ord lo
theorem pinned_mass (P : Measure (RegularPath X)) (law : hiddenLaw (rivalSkeleton C)
    (P.map Subtype.val)) (s : ℝ) (e : X) :
    pinned C P s e univ=1 := by
  have h:=actual_frames C P law (fun _ => true) s e [] (.nil) (by simp)
  simpa [traceEvent,realFrames] using h
omit [Fintype Y] in
theorem actual_cut_frames [Finite Y]
    (P : Measure (RegularPath X)) (law : hiddenLaw (rivalSkeleton C)
    (P.map Subtype.val))
    (c : X → Y) (y : Y) (s : ℝ) (e : X) (l : List (Obs Y)) (ord : weakFrames l) :
    pinned C P s e (spliceRead c y s ⁻¹' traceEvent l)=afterCut C c y s e l := by
  let : Fintype Y := Fintype.ofFinite Y
  classical
  induction l with
  | nil => simpa [traceEvent,afterCut] using pinned_mass C P law s e
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    by_cases h : t<s
    · by_cases yes : y∈E
      · have eq : spliceRead c y s ⁻¹' traceEvent ((t,
          E)::l)=spliceRead c y s ⁻¹' traceEvent l := by ext f;simp [traceEvent,spliceRead,h,yes]
        rw [eq,ih ord.of_cons];simp [afterCut,h,yes]
      · have eq : spliceRead c y s ⁻¹' traceEvent ((t,E)::l)=∅ := by ext f;simp [traceEvent,
          spliceRead,h,yes]
        simp [eq,afterCut,h,yes]
    · have low (q) (hq : q∈(t,
        E)::l) : s≤q.1 := by
          rcases List.mem_cons.mp hq with rfl|hh
          focus (exact le_of_not_gt h)
          exact (le_of_not_gt h).trans ((List.pairwise_cons.mp ord).1 q hh)
      have eq : spliceRead c y s ⁻¹' traceEvent ((t,E)::l)=observeReg c ⁻¹' traceEvent ((t,
          E)::l) := by
        ext f;change (∀ q∈(t,E)::l,spliceRead c y s f q.1∈q.2) ↔ ∀ q∈(t,E)::l,observeReg c f q.1∈q.2
        constructor <;> intro hh q hq <;> simpa [spliceRead,observeReg,
            not_lt.mpr (low q hq)] using hh q hq
      rw [eq,actual_frames C P law c s e _ ord low];simp [afterCut,h]

end A62U12.Ideal
