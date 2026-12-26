/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B179.LocalMass

/-! Native full directed Campbell formula with the actual observed
postjump microscopic ray as its mark. -/

@[expose] public section
namespace U12B179
open A62U12.Ideal A62U12.Path U12B172 U12B176 MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem afterRay_shift (L a t : ℝ) (f : RegularPath X) :
    afterRay L t (timeShift a f)=afterRay L (a+t) f := by
  funext q
  change f.val (q.val+t+a)=f.val (q.val+(a+t))
  exact congrArg f.val (by ring)

/-- Times in `E` from which the next length-`L` window belongs to the specified event. -/
def queryTimes (L : ℝ) (E : Set ℝ) (B : Set (Icc 0 L → X)) (f : RegularPath X) : Set ℝ :=
  E∩{t | afterRay L t f∈B}

/-- Dyadic-cell test for a marked first jump with a qualifying future window. -/
def futureCell (n i : ℕ) (L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X)) :=
  timeShift (beginning n i) ⁻¹' firstFuture (mesh n) L x e (relative (beginning n i) E) B

omit [DecidableEq X] in
omit [Fintype X] in
theorem futureCell_meas (n i : ℕ) (L : ℝ) (hL : 0 ≤ L) (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) [Finite X] :
    MeasurableSet (futureCell n i L x e E B) := by
  classical
  let := Fintype.ofFinite X
  exact
    (firstFuture_meas _ L (mesh_pos n) hL x e ((measurable_const.add measurable_id) mE) mB).preimage
        (timeShift_meas _)

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem futureCell_literal [Finite X]
    (n i : ℕ) (L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X))
    (f : RegularPath X) : f∈futureCell n i L x e E B↔f∈markedCell n i x e (queryTimes L E B f) := by
  let : Fintype X := Fintype.ofFinite X
  rw [marked_cell_literal]
  change (∃ t∈relative (beginning n i) E,
    First (timeShift (beginning n i) f) 0 (mesh n) x e t ∧
      afterRay L t (timeShift (beginning n i) f)∈B)↔_
  simp_rw [first_shift,afterRay_shift]
  constructor
  · rintro ⟨t,ht,q,b⟩
    exact ⟨_,⟨ht,b⟩,q⟩
  · rintro ⟨t,⟨ht,b⟩,q⟩
    refine ⟨t-beginning n i,?_,?_,?_⟩
    · simpa [relative] using ht
    · simpa [ending] using q
    · simpa using b

/-- Number of cells containing a qualifying first jump and future-window observation. -/
def observedFuture (n : ℕ) (L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X))
    (f : RegularPath X) : ℝ≥0∞ :=
  ∑ i : Fin (2^n),(futureCell n i.val L x e E B).indicator (fun _=>1) f

omit [DecidableEq X] [Fintype X] in
theorem observedFuture_meas [Finite X] (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (x e : X) {E : Set ℝ} (mE :
    MeasurableSet E)
    {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) : Measurable (observedFuture n L x e E B) := by
  classical
  let := Fintype.ofFinite X
  exact
    Finset.measurable_sum _ (fun i _=>measurable_const.indicator
        (futureCell_meas n i.val L hL x e mE mB))

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem observedFuture_exact [Finite X]
    (n : ℕ) (L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X))
    (f : RegularPath X) : observedFuture n L x e E B f=observedMarked n x e (queryTimes L E B
      f) f := by
  let : Fintype X := Fintype.ofFinite X
  unfold observedFuture observedMarked
  apply Finset.sum_congr rfl
  intro i _
  have v := futureCell_literal n i.val L x e E B f
  by_cases a : f∈futureCell n i.val L x e E B
  · rw [Set.indicator_of_mem a,Set.indicator_of_mem (v.mp a)]
  · rw [Set.indicator_of_notMem a,Set.indicator_of_notMem (mt v.mpr a)]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem futureCell_mass (n i : ℕ) (L : ℝ) (hL : 0 ≤ L) (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    P (futureCell n i L x e E B)=P (markedCell n i x e E)*futureMass C P L e B := by
  let a := beginning n i
  let F := relative a E
  have mF : MeasurableSet F := mE.preimage (measurable_const.add measurable_id)
  have v := native_time_shift C P law x a
  unfold futureCell markedCell
  rw [v.measure_preimage (firstFuture_meas _ L (mesh_pos n) hL x e mF mB).nullMeasurableSet,
    v.measure_preimage (firstMarked_meas _ x e mF).nullMeasurableSet,
    native_first_future_mass C P law _ L (mesh_pos n) hL x e mF mB]

include law in
theorem expected_observed_future (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (x e : X) {E : Set ℝ}
    (mE : MeasurableSet E) {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    (∫⁻ f,observedFuture n L x e E B f ∂P) =
      (∫⁻ f,observedMarked n x e E f ∂P)*futureMass C P L e B := by
  unfold observedFuture observedMarked
  rw [lintegral_finsetSum _ (fun i _=>measurable_const.indicator
    (futureCell_meas n i.val L hL x e mE mB)),
    lintegral_finsetSum _ (fun i _=>measurable_const.indicator (marked_cell_meas n i.val x e mE)),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (futureCell_meas n i.val L hL x e mE mB),
    lintegral_indicator (marked_cell_meas n i.val x e mE),setLIntegral_one,setLIntegral_one]
  exact futureCell_mass C P law n i.val L hL x e mE mB

include law in
/-- The complete true directed crossing count, jointly marked by arbitrary
measurable physical time sets and arbitrary measurable native rays on
a finite relative future horizon, has the exact stationary flux law. -/
theorem native_future_campbell (L : ℝ) (hL : 0 ≤ L) (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    (∫⁻ f,((jumpSet f x e∩queryTimes L E B f).ncard:ℝ≥0∞) ∂P)=
      directedFlux C x e*volume (E∩Ioo 0 1)*futureMass C P L e B := by
  have hA := good_ae C P law x e
  have ex : ∀ᵐ f ∂P, (⨆ n,observedFuture n L x e E B f)=
      ((jumpSet f x e∩queryTimes L E B f).ncard:ℝ≥0∞) :=
    hA.mono (fun f h => by
      simpa only [observedFuture_exact] using marked_count_sup h (queryTimes L E B f))
  have mono (n : ℕ) : ∀ᵐ f ∂P,observedFuture n L x e E B f≤observedFuture (n+1) L x e E B f :=
    hA.mono (fun f g=>by
      rw [observedFuture_exact,observedFuture_exact]
      exact marked_count_mono g (queryTimes L E B f) (Nat.le_succ n))
  calc
    _=(∫⁻ f,⨆ n,observedFuture n L x e E B f ∂P) := lintegral_congr_ae (ex.mono (fun _ h=>h.symm))
    _=⨆ n,∫⁻ f,observedFuture n L x e E B f ∂P :=
      lintegral_iSup_ae (fun n=>observedFuture_meas n L hL x e mE mB) mono
    _=(⨆ n,∫⁻ f,observedMarked n x e E f ∂P)*futureMass C P L e B := by
      simp_rw [expected_observed_future C P law _ L hL x e mE mB]
      rw [ENNReal.iSup_mul]
    _=_ := by
      rw [iSup_eq_of_tendsto
        (fun _ _ h=>lintegral_mono_ae (hA.mono (fun _ g=>marked_count_mono g E h)))
        (native_marked_flux_limit C P law x e mE)]

end
end U12B179
