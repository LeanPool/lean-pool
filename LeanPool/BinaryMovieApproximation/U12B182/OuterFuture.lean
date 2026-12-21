/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.Reroot

/-! At the actual central count-Palm crossing, the entire native
forward ray from the matched outer A is sampled by the stationary
outer-entrance flux-weighted native future law. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Test the entire future of a path relative to its marked time origin. -/
def outerFutureMark (B : Set (PositiveRay X)) : Set (Points X) :=
  anchored (wholeMovie ⁻¹' B)

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem section_outer_future (B : Set (PositiveRay X)) (f : RegularPath X) :
    sectionMark (outerFutureMark B) f=wholeTimes univ B f := by
  ext t
  simp [sectionMark,outerFutureMark,anchored,wholeTimes,wholeAfter]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_outer_future_mean (d : X → Bool) {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (outerFutureMark B) f ∂P)=
      ∑ e : Inside d,ENNReal.ofReal (entering C d e)*(pinnedFuture C P e) B := by
  have ae (x e : X) :
      AEMeasurable (fun f=>((jumpSet f x e∩wholeTimes univ B f).ncard:ℝ≥0∞)) P := by
    simp_rw [←pathCount_apply x e univ _ mB]
    exact pathCount_ae C P law x e MeasurableSet.univ mB
  have gae (e : Inside d) :
      AEMeasurable (fun f=>((arrivals d f e (wholeTimes univ B f)).ncard:ℝ≥0∞)) P := by
    simp_rw [arrival_card,Nat.cast_sum]
    exact Finset.aemeasurable_fun_sum _ (fun (x : Inside (opp d)) _=>ae x e)
  calc
    _=(∫⁻ f,((crossings d f (wholeTimes univ B f)).ncard:ℝ≥0∞) ∂P) := by
      apply lintegral_congr_ae
      exact (native_count_open_agree_ae C P law d (outerFutureMark B)).mono (fun f h=>by
        rw [section_outer_future] at h
        exact h.symm)
    _=_ := by
      simp_rw [crossing_card,Nat.cast_sum]
      rw [lintegral_finsetSum' (μ:=P) (Finset.univ : Finset (Inside d)) (fun e _=>gae e)]
      simp_rw [native_entrance_future C P law d _ MeasurableSet.univ mB]
      simp

include law in
/-- The actual central-entry sample of the full forward microscopic
movie from its matched outer A has exactly the stationary
entrance-flux mixture. No exchangeability or renewal is assumed. -/
theorem native_central_outer_future (seed : X) (d : X → Bool) (n : ℕ)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount (opp d) 0 (pullMark (toOuter d n) (outerFutureMark B)) f ∂P)=
      ∑ e : Inside d,ENNReal.ofReal (entering C d e)*(pinnedFuture C P e) B := by
  rw [outerFutureMark,←native_outer_central_transport C P law seed d n
    (mB.preimage wholeMovie_meas)]
  exact native_outer_future_mean C P law d mB

include law in
theorem native_central_total_mass (seed : X) (d : X → Bool) (n : ℕ) :
    (∫⁻ f,nativeCount (opp d) 0 univ f ∂P)=
      ENNReal.ofReal (∑ e : Inside d,entering C d e) := by
  have h := native_central_outer_future C P law seed d n
    (B:=univ) MeasurableSet.univ
  have a : outerFutureMark (univ : Set (PositiveRay X))=univ := by
    simp [outerFutureMark,anchored]
  have m (e : Inside d) : (pinnedFuture C P e) univ=1 :=
    (pinnedFuture_probability C P law e).measure_univ
  rw [a] at h
  simp only [pullMark,preimage_univ,m,mul_one] at h
  rw [h,ENNReal.ofReal_sum_of_nonneg (fun e _=>U12B161.entering_nonneg C d e)]

include law in
theorem native_normalized_central_outer (seed : X) (d : X → Bool) (n : ℕ)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount (opp d) 0 (pullMark (toOuter d n) (outerFutureMark B)) f ∂P) /
      (∫⁻ f,nativeCount (opp d) 0 univ f ∂P)=
      ∑ e : Inside d,(ENNReal.ofReal (entering C d e) /
        ENNReal.ofReal (∑ x : Inside d,entering C d x))*(pinnedFuture C P e) B := by
  rw [native_central_outer_future C P law seed d n mB,native_central_total_mass C P law seed d n,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [div_eq_mul_inv]
  ac_rfl

end
end U12B182
