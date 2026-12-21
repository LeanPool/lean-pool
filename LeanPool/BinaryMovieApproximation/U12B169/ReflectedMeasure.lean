/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.HeldWeight
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Integrated reversal and overlap on the complete held histories.
The common reference is the actual gap/state product, not a
declaration that the physical oriented weights are themselves equal. -/

@[expose] public section
namespace U12B169
open A62U12.Ideal MeasureTheory Set
open scoped ENNReal
noncomputable section



variable {A : Type*} [MeasurableSpace A]

theorem withDensity_rev (r : A ≃ᵐ A) (h : Function.Involutive r)
    (μ : Measure A) (pr : MeasurePreserving r μ μ) (f : A → ℝ≥0∞) :
    (μ.withDensity f).map r=μ.withDensity (f∘r) := by
  apply Measure.ext
  intro S mS
  rw [Measure.map_apply r.measurable mS,withDensity_apply _ (r.measurable
    mS),withDensity_apply _ mS,
    ←lintegral_indicator (r.measurable mS),←lintegral_indicator mS]
  calc
    (∫⁻ x, (r⁻¹' S).indicator f x ∂μ) =
        ∫⁻ x,(S.indicator (f∘r)) (r x) ∂μ := by
      apply lintegral_congr
      intro x
      by_cases t : r x∈S
      · rw [Set.indicator_of_mem (show x∈r⁻¹' S from t),Set.indicator_of_mem t]
        exact congrArg f (h x).symm
      · rw [Set.indicator_of_notMem (show x∉r⁻¹' S from t),Set.indicator_of_notMem t]
    _ = _ := (pr.lintegral_map_equiv _ r).symm

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool) (k : ℕ)

/-- Accepted forward density evaluated within the trace’s own length component. -/
def density (z : AllTraces X) : ℝ :=
  heldDensity C d k z.2

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem density_nn (z : AllTraces X) : 0≤density C d k z := heldDensity_nn C d k z.2

omit [DecidableEq X] in
theorem density_measurable : Measurable (density C d k) := by
  classical
  exact
    sigma_measurable _ (fun _=>heldDensity_measurable C d k)

/-- Trace law formed by weighting the reference measure with the accepted forward density. -/
def law : Measure (AllTraces X) := allRef.withDensity (fun z=>ENNReal.ofReal (density C d k z))

instance law_sigma : SigmaFinite (law C d k) := by unfold law;infer_instance

/-- Geometric mean of the densities of a trace and its reversal. -/
def rootWeight (z : AllTraces X) : ℝ :=
  Real.sqrt (density C d k z)*Real.sqrt (density C d k (allRev z))

/-- Overlap measure with density equal to the geometric mean of the forward and reversed trace
densities. -/
def overlap : Measure (AllTraces X) := allRef.withDensity (fun z=>ENNReal.ofReal
    (rootWeight C d k z))

omit [DecidableEq X] in
theorem rootWeight_measurable : Measurable (rootWeight C d k) := by
  classical
  exact
    ((density_measurable C d k).sqrt).mul (((density_measurable C d k).comp allRev_measurable).sqrt)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem rootWeight_reverse (z : AllTraces X) : rootWeight C d k (allRev z)=rootWeight C d k z := by
  unfold rootWeight
  rw [allRev_invol z,mul_comm]

omit [DecidableEq X] in
/-- Literal held-record reversal, integrated over all microscopic lengths,
is the completed block density of the true stationary reversed generator. -/
theorem law_reverses : (law C d k).map allRev=law (reversedRival C) d k := by
  classical
  unfold law
  change ((allRef (X:=X)).withDensity _).map allRevE=_
  rw [withDensity_rev allRevE allRev_invol allRef all_ref_preserving]
  congr 1
  funext z
  exact congrArg ENNReal.ofReal (heldDensity_reversal C d k z.2)

omit [DecidableEq X] in
theorem overlap_reverses : (overlap C d k).map allRev=overlap C d k := by
  unfold overlap
  change ((allRef (X:=X)).withDensity _).map allRevE=_
  rw [withDensity_rev allRevE allRev_invol allRef all_ref_preserving]
  congr 1
  funext z
  exact congrArg ENNReal.ofReal (rootWeight_reverse C d k z)

omit [DecidableEq X] in
/-- The RN quotient is for the actual pair of integrated explicit held
densities, not for the coarsened clock/selector data. -/
theorem integrated_rn :
    (law C d k).rnDeriv (law (reversedRival C) d k) =ᵐ[law (reversedRival C) d k]
      fun z=>ENNReal.ofReal (density C d k z)/ENNReal.ofReal (density C d k (allRev z)) := by
  classical
  have ac : ∀ R : Rival X,law R d k ≪ allRef :=
    fun R=>withDensity_absolutelyContinuous _ _
  have eq := Measure.rnDeriv_eq_div (ac C) (ac (reversedRival C))
  have e1 := Measure.rnDeriv_withDensity allRef (density_measurable C d k).ennreal_ofReal
  have e2 := Measure.rnDeriv_withDensity allRef (density_measurable
    (reversedRival C) d k).ennreal_ofReal
  filter_upwards [eq,(ac (reversedRival C)) e1,(ac (reversedRival C)) e2] with z q f g
  change (law C d k).rnDeriv allRef z=_ at f
  change (law (reversedRival C) d k).rnDeriv allRef z=_ at g
  rw [q, f, g]
  exact congrArg (ENNReal.ofReal (density C d k z) / ·)
    (congrArg ENNReal.ofReal ((heldDensity_reversal C d k z.2).symm))

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem root_amgm (z : AllTraces X) :
    rootWeight C d k z≤(density C d k z + density C d k (allRev z))/2 := by
  classical
  unfold rootWeight
  nlinarith only [sq_nonneg (Real.sqrt (density C d k z)-Real.sqrt (density C d k (allRev z))),
    Real.sq_sqrt (density_nn C d k z),Real.sq_sqrt (density_nn C d k (allRev z))]

omit [DecidableEq X] in
theorem law_balanced_set {S : Set (AllTraces X)} (mS : MeasurableSet S)
    (symm : ∀ z, allRev z ∈ S ↔ z ∈ S) : law (reversedRival C) d k S=law C d k S := by
  classical
  rw [←law_reverses C d k,Measure.map_apply allRev_measurable mS]
  congr 1
  exact Set.ext symm

omit [DecidableEq X] in
/-- Integrated geometric overlap is dominated on every reversible
measurable restriction, without any independence or clock cap.
The argument works directly with ENNReal measures on all strata. -/
theorem overlap_on_symmetric {S : Set (AllTraces X)} (mS : MeasurableSet S)
    (symm : ∀ z, allRev z ∈ S ↔ z ∈ S) :
    overlap C d k S≤law C d k S := by
  classical
  calc
    _ = ∫⁻ z in S,ENNReal.ofReal (rootWeight C d k z) ∂allRef := withDensity_apply _ mS
    _ ≤ ∫⁻ z in S,ENNReal.ofReal ((density C d k z+density C d k (allRev z))/2) ∂allRef :=
      lintegral_mono fun z=>ENNReal.ofReal_le_ofReal (root_amgm C d k z)
    _ = ENNReal.ofReal (1/2)*(law C d k S+law (reversedRival C) d k S) := by
      have a (z : AllTraces X) :
          ENNReal.ofReal ((density C d k z+density C d k (allRev z))/2)=
          ENNReal.ofReal (1/2)*(ENNReal.ofReal (density C d k z)+
            ENNReal.ofReal (density (reversedRival C) d k z)) := by
        rw [show ∀ h v : ℝ,(h+v)/2=(1/2)*(h+v) by intros;ring,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
          ENNReal.ofReal_add (density_nn C d k z) (density_nn C d k (allRev z))]
        exact congrArg (fun a=>ENNReal.ofReal (1/2)*(ENNReal.ofReal
          (density C d k z)+ENNReal.ofReal a))
          (heldDensity_reversal C d k z.2)
      simp_rw [a]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left]
      · simp only [law,withDensity_apply _ mS]
      · exact (density_measurable C d k).ennreal_ofReal
    _ = law C d k S := by
      rw [law_balanced_set C d k mS symm,←two_mul,←mul_assoc]
      have a : ENNReal.ofReal (1/2)*(2:ℝ≥0∞)=1 := by
        have e : (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) := by norm_num
        rw [e,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
        norm_num
      rw [a,one_mul]

end
end U12B169
