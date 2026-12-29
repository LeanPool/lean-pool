/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.K4FullInverse
public import LeanPool.WeightedClockIdentifiability.ControlledReadingPolynomials
public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse

/-! The literal prime K4 is jointly clock-scaled by 1/3. The 21 actual
nonflat expressions and every positive symmetric-control inverse prerequisite
are discharged at this normalized seed. No ambient realization is asserted. -/

@[expose] public section

namespace CXS6106n.K4NormalizedSeed
open Matrix K4ObservationBridge K4BranchCompleteness K4FullInverse
open ControlledReadingPolynomials RationalCertificateClearing
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PartialStationarity
open CellObservationUniqueness PhysicalCellObservations ObservationSeparation
noncomputable section

/-- Positive-star generators have the same inverse-defined and positive laws.
The equality follows from stationary normalization and invertibility. -/
theorem inverse_law_eq_positiveLaw {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hL : IsPositiveSensorGenerator L) :
    law L = positiveLaw L := by
  have hp := (positiveLaw_stationary_unique L hL).1
  have hm := (positive_generator_determinants L hL).1
  rw [law, ← normalized_mulVec L (positiveLaw L) hp, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), Matrix.one_mulVec]

/-- Every barrier multiplies both directions of the normalized base rates. -/
def controlledGenerator (b : Edge → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  generator (fun e => b e * normalizedForward e) (fun e => b e * normalizedReverse e)

theorem positive_control_generator (b : Edge → ℝ) (hb : ∀ e, 0 < b e) :
    IsPositiveSensorGenerator (controlledGenerator b) :=
  rateGenerator_positive_sensor src dst _ _
    (fun e => mul_pos (hb e) (normalized_rates_positive.1 e))
    (fun e => mul_pos (hb e) (normalized_rates_positive.2 e)) k4_sensor_support

/-- Killed unit, nonzero scalar Schur normalizer, actual row-normalization
unit, and block normalization unit hold for every positive multiplier. -/
theorem positive_control_inverse_prerequisites (b : Edge → ℝ) (hb : ∀ e, 0 < b e) :
    IsUnit (killed (controlledGenerator b)) ∧
    CXS61.PhysicalRankOne.normalizer (killed (controlledGenerator b))
      (injections (controlledGenerator b)) ≠ 0 ∧
    IsUnit (normalized (controlledGenerator b)) ∧
    IsUnit (CXS61.PhysicalRankOne.normalizationMatrix (killed (controlledGenerator b))
      (injections (controlledGenerator b))) := by
  have hL := positive_control_generator b hb
  have hk := positive_generator_rankone_prerequisites _ hL
  have hm : IsUnit (normalized (controlledGenerator b)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (positive_generator_determinants _ hL).1)
  refine ⟨hk.1,ne_of_gt hk.2.1,hm,?_⟩
  rw [← normalization_coordinates _ hL.1]
  exact (Matrix.isUnit_submatrix_equiv rootEquiv rootEquiv).mpr hm

theorem positive_control_law (b : Edge → ℝ) (hb : ∀ e, 0 < b e) :
    law (controlledGenerator b) = positiveLaw (controlledGenerator b) :=
  inverse_law_eq_positiveLaw _ (positive_control_generator b hb)

/-- The inverse-defined law is the actual stationary law and is positive. -/
theorem positive_control_stationary (b : Edge → ℝ) (hb : ∀ e, 0 < b e) :
    IsNormalizedStationary (controlledGenerator b) (law (controlledGenerator b)) ∧
      (∀ i, 0 < law (controlledGenerator b) i) := by
  rw [positive_control_law b hb]
  exact ⟨(positiveLaw_stationary_unique _ (positive_control_generator b hb)).1,
    (positiveLaw_stationary_unique _ (positive_control_generator b hb)).2.1⟩

/-- Expressions are valid and equal the inverse-defined actual sensor law. -/
theorem positive_control_expression_spec (b : Edge → ℝ) (hb : ∀ e, 0 < b e) :
    (readingExpression src dst b).ValidAt (rateAssignment normalizedForward normalizedReverse) ∧
    (readingExpression src dst b).evaluate (rateAssignment normalizedForward normalizedReverse) =
      law (controlledGenerator b) 0 := by
  have hs := readingExpression_positive_spec src dst normalizedForward normalizedReverse b
    normalized_rates_positive.1 normalized_rates_positive.2 hb k4_sensor_support
  refine ⟨hs.1,?_⟩
  rw [positive_control_law b hb]
  exact hs.2

/-- Connected-response raw readings coincide with the positive-law protocol. -/
theorem normalized_actual_reading (θ : ℝ) (c : Edge → ℝ)
    (hc : ∀ e, 0 < barrier c e) :
    ConnectedEdgeResponse.reading src dst normalizedForward normalizedReverse θ c =
      PhysicalCellObservations.reading src dst normalizedForward normalizedReverse θ c := by
  unfold ConnectedEdgeResponse.reading PhysicalCellObservations.reading
  change θ * law (controlledGenerator (barrier c)) 0 =
    θ * positiveLaw (controlledGenerator (barrier c)) 0
  rw [positive_control_law _ hc]

/-- All 43 inverse-law readings are the exact source fractions, including
the baseline, six two-amplitude singleton and fifteen unordered pair controls. -/
theorem normalized_protocol_inverse_readings (s : Fin 43) :
    ConnectedEdgeResponse.reading src dst normalizedForward normalizedReverse 1
      (protocolIncrement s) = (K4Witness.observations s : ℝ) := by
  have hb : ∀ e, 0 < barrier (protocolIncrement s) e := by
    rw [← protocol_is_actual]
    simpa only [barrier, add_sub_cancel] using multipliers_positive s
  rw [normalized_actual_reading 1 _ hb, k4_protocol_reading, normalized_seed_observations]

/-- Joint clock normalization preserves each protocol's actual reading. -/
theorem normalized_protocol_eq_prime (s : Fin 43) :
    PhysicalCellObservations.reading src dst normalizedForward normalizedReverse 1
      (protocolIncrement s) =
    PhysicalCellObservations.reading src dst referenceForward referenceReverse 1
      (protocolIncrement s) := by
  rw [k4_protocol_reading, k4_protocol_reading, normalized_seed_observations,
    reference_sensor_observations]

theorem normalized_singletonDifference_eq_prime (e : Edge) :
    (singletonDifferenceExpression src dst e).evaluate
      (rateAssignment normalizedForward normalizedReverse) =
    (singletonDifferenceExpression src dst e).evaluate
      (rateAssignment referenceForward referenceReverse) := by
  have hn := singletonDifference_reading src dst normalizedForward normalizedReverse 1
    normalized_rates_positive.1 normalized_rates_positive.2 k4_sensor_support e
  have hp := singletonDifference_reading src dst referenceForward referenceReverse 1
    reference_rates_positive.1 reference_rates_positive.2 k4_sensor_support e
  rw [one_mul] at hn hp
  rw [← hn, ← hp, ← protocol_singleton1 e, ← protocol_singleton2 e,
    normalized_protocol_eq_prime, normalized_protocol_eq_prime]

theorem normalized_pairDifference_eq_prime (e g : Edge) (heg : e ≠ g) :
    (pairDifferenceExpression src dst e g).evaluate
      (rateAssignment normalizedForward normalizedReverse) =
    (pairDifferenceExpression src dst e g).evaluate
      (rateAssignment referenceForward referenceReverse) := by
  have hn := pairDifference_reading src dst normalizedForward normalizedReverse 1
    normalized_rates_positive.1 normalized_rates_positive.2 k4_sensor_support e g
  have hp := pairDifference_reading src dst referenceForward referenceReverse 1
    reference_rates_positive.1 reference_rates_positive.2 k4_sensor_support e g
  rw [one_mul] at hn hp
  rw [← hn, ← hp, ← protocol_pair1 e g heg, ← protocol_pair2 e g heg,
    normalized_protocol_eq_prime, normalized_protocol_eq_prime]

/-- The same positive normalized point discharges all 6+15 expression witnesses. -/
theorem normalized_guard_spec (i : NonflatGuardIndex) :
    (cellGuardExpression src dst id i).ValidAt
      (rateAssignment normalizedForward normalizedReverse) ∧
    (cellGuardExpression src dst id i).evaluate
      (rateAssignment normalizedForward normalizedReverse) ≠ 0 := by
  refine ⟨cellGuard_valid src dst normalizedForward normalizedReverse
    normalized_rates_positive.1 normalized_rates_positive.2 k4_sensor_support id i,?_⟩
  cases i with
  | inl e =>
    change (singletonDifferenceExpression src dst e).evaluate _ ≠ 0
    rw [normalized_singletonDifference_eq_prime]
    exact k4_seed_singletonDifference_nonzero e
  | inr p =>
    change (pairDifferenceExpression src dst p.val.1 p.val.2).evaluate _ ≠ 0
    rw [normalized_pairDifference_eq_prime _ _ (ne_of_lt p.property)]
    exact k4_seed_pairDifference_nonzero _ _ (ne_of_lt p.property)

theorem normalized_guard_witnesses : ∀ i : NonflatGuardIndex,
    ∃ x : Edge × Bool → ℝ,
      (cellGuardExpression src dst id i).ValidAt x ∧
      (cellGuardExpression src dst id i).evaluate x ≠ 0 :=
  fun i => ⟨rateAssignment normalizedForward normalizedReverse,normalized_guard_spec i⟩

/-- Pole guards as well as nonflat numerators are nonzero at the normalized seed. -/
theorem normalized_nonflat_factors (i : NonflatGuardIndex) :
    MvPolynomial.eval (rateAssignment normalizedForward normalizedReverse)
      (cellNonflatFactor src dst id i) ≠ 0 :=
  (RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mpr
    ⟨RationalExpression.validAt_safety _ _ (normalized_guard_spec i).1,
      (normalized_guard_spec i).2⟩

theorem normalized_raw_nonflat (θ : ℝ) (hθ : 0 < θ) :
    NonflatTable (fun i j : Fin 6 => i ≠ j)
      (rawTable src dst normalizedForward normalizedReverse θ id) := by
  apply difference_guards_imply_raw_nonflat src dst normalizedForward normalizedReverse
    normalized_rates_positive.1 normalized_rates_positive.2 k4_sensor_support id
  · intro e
    rw [normalized_singletonDifference_eq_prime]
    exact k4_seed_singletonDifference_nonzero e
  · intro e g heg
    change (pairDifferenceExpression src dst e g).evaluate _ ≠ 0
    rw [normalized_pairDifference_eq_prime _ _ heg]
    exact k4_seed_pairDifference_nonzero e g heg
  · exact hθ

end
end CXS6106n.K4NormalizedSeed
