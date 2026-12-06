/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.CubicalVectorBivectorIsometry

/-!
# Geometric normalization and reference-action radial controls

This module keeps two logically different results explicit.

* The common Euclidean cubical Clifford metric forces the relative kinetic
  weight `B = 1`; a C19-multiplicity-weighted metric would instead force
  `B = 19`.  A common cubical turn by itself selects neither value.
* The retained quartic reference action gives the historical candidate radial
  response values `38 / 63`, `38`, and `722` for three normalization controls.

The radial comparison is deliberately scoped to `sitePotential`, the quartic
reference potential used to derive the free transverse tangent.  It is not a
claim about `substrateRadialWell`, the sixth-power radial well in the current
substrate action.  The current and reference actions agree exactly only on the
selected uniform-vacuum transverse family proved in
`TransverseActionCompatibility`.
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-! ## Normalization parameters and geometric classification -/

/-- Relative two-sector kinetic density with chi weight `B`. -/
def relativeKineticMetric (B : ℝ) (psi chi : C3) : ℝ :=
  density psi + B * density chi

/-- A quarter-turn in the first cubical coordinate plane. -/
def cubeQuarterTurn (v : C3) : C3
  | 0 => -v 1
  | 1 => v 0
  | _ => v 2

/-- Historical small-kappa control retained for comparison only. -/
def legacyKappaControl : ℝ := 1 / 63

/-- Historical kinetic-weight control paired with `legacyKappaControl`. -/
def legacyBControl : ℝ := 1197

/-- Kappa associated with assigning the C19 multiplicity as the chi weight. -/
def c19WeightKappaControl : ℝ := 1

/-- Relative chi weight in the C19-multiplicity control. -/
def c19WeightBControl : ℝ := 19

/-- Kappa selected by the common Euclidean cubical Clifford metric. -/
def equalMetricKappa : ℝ := 19

/-- Relative chi weight selected by the common Euclidean cubical metric. -/
def equalMetricB : ℝ := 1

/-- Reciprocal relation between candidate normalization parameters. -/
def NormalizationRelation (candidateKappa candidateB : ℝ) : Prop :=
  candidateB * candidateKappa = chi0

theorem cube_quarter_turn_preserves_density (v : C3) :
    density (cubeQuarterTurn v) = density v := by
  simp [density, cubeQuarterTurn, Fin.sum_univ_three]
  ring

theorem common_cubic_turn_preserves_every_relative_weight
    (B : ℝ) (psi chi : C3) :
    relativeKineticMetric B (cubeQuarterTurn psi) (cubeQuarterTurn chi) =
      relativeKineticMetric B psi chi := by
  simp [relativeKineticMetric, cube_quarter_turn_preserves_density]

theorem equal_inherited_metric_holds_at_B_one (v : C3) :
    equalMetricB * density (cubicalVectorToBivector v) = density v := by
  simp [equalMetricB, cube_vector_bivector_density_isometry]

theorem equal_inherited_metric_forces_B_one
    (B : ℝ)
    (hmetric : ∀ v : C3,
      B * density (cubicalVectorToBivector v) = density v) :
    B = 1 := by
  have h := hmetric (basis 0)
  norm_num [density, cubicalVectorToBivector, basis,
    Fin.sum_univ_three, Complex.normSq] at h
  exact h

theorem c19_weighted_metric_holds_at_B_nineteen (v : C3) :
    c19WeightBControl * density (cubicalVectorToBivector v) =
      chi0 * density v := by
  simp [c19WeightBControl, chi0, cube_vector_bivector_density_isometry]

theorem c19_weighted_metric_forces_B_nineteen
    (B : ℝ)
    (hmetric : ∀ v : C3,
      B * density (cubicalVectorToBivector v) = chi0 * density v) :
    B = 19 := by
  have h := hmetric (basis 0)
  norm_num [density, cubicalVectorToBivector, basis, chi0,
    Fin.sum_univ_three, Complex.normSq] at h
  exact h

theorem B_one_relation_forces_kappa_nineteen
    (candidateKappa : ℝ)
    (hrelation : NormalizationRelation candidateKappa 1) :
    candidateKappa = 19 := by
  norm_num [NormalizationRelation, chi0] at hrelation ⊢
  exact hrelation

theorem B_nineteen_relation_forces_kappa_one
    (candidateKappa : ℝ)
    (hrelation : NormalizationRelation candidateKappa 19) :
    candidateKappa = 1 := by
  norm_num [NormalizationRelation, chi0] at hrelation ⊢
  linarith

/-- Classification of equal and C19-weighted cubical kinetic metrics. -/
structure KineticMetricClassificationCertificate : Prop where
  /-- The hodge isometry component of this certificate. -/
  hodgeIsometry : ∀ v, density (cubicalVectorToBivector v) = density v
  /-- The equal metric candidate component of this certificate. -/
  equalMetricCandidate : ∀ v,
    equalMetricB * density (cubicalVectorToBivector v) = density v
  /-- The equal metric unique component of this certificate. -/
  equalMetricUnique : ∀ B,
    (∀ v : C3, B * density (cubicalVectorToBivector v) = density v) → B = 1
  /-- The c19 metric candidate component of this certificate. -/
  c19MetricCandidate : ∀ v,
    c19WeightBControl * density (cubicalVectorToBivector v) =
      chi0 * density v
  /-- The c19 metric unique component of this certificate. -/
  c19MetricUnique : ∀ B,
    (∀ v : C3,
      B * density (cubicalVectorToBivector v) = chi0 * density v) → B = 19
  /-- The common turn all b component of this certificate. -/
  commonTurnAllB : ∀ B psi chi,
    relativeKineticMetric B (cubeQuarterTurn psi) (cubeQuarterTurn chi) =
      relativeKineticMetric B psi chi

theorem kinetic_metric_classification :
    KineticMetricClassificationCertificate where
  hodgeIsometry := cube_vector_bivector_density_isometry
  equalMetricCandidate := equal_inherited_metric_holds_at_B_one
  equalMetricUnique := equal_inherited_metric_forces_B_one
  c19MetricCandidate := c19_weighted_metric_holds_at_B_nineteen
  c19MetricUnique := c19_weighted_metric_forces_B_nineteen
  commonTurnAllB := common_cubic_turn_preserves_every_relative_weight

/-! ## Quartic reference-action radial response -/

/-- One-site pure-chi radial state with scalar amplitude `q`. -/
def referenceRadialScalarState (q : ℝ) : State Unit where
  psi := fun _ => 0
  chi := fun _ component => if component = 0 then q else 0

/-- Quartic reference potential restricted to the pure radial chi slice. -/
def referenceRadialScalarPotential (q : ℝ) : ℝ :=
  (q ^ 2 - chi0 ^ 2) ^ 2 / 4

theorem reference_radial_scalar_state_chi_density (q : ℝ) :
    density ((referenceRadialScalarState q).chi ()) = q ^ 2 := by
  simp [referenceRadialScalarState, density, Fin.sum_univ_three,
    Complex.normSq]
  ring

theorem reference_radial_scalar_potential_is_native_site_slice (q : ℝ) :
    sitePotential chi0 (referenceRadialScalarState q) () =
      referenceRadialScalarPotential q := by
  simp [sitePotential, referenceRadialScalarState,
    referenceRadialScalarPotential, density, Fin.sum_univ_three,
    Complex.normSq]
  ring

/-- Restoring force candidate obtained from the quartic reference slice. -/
def referenceRadialScalarForce (q : ℝ) : ℝ :=
  -(q ^ 2 - chi0 ^ 2) * q

theorem reference_radial_force_expansion (eps : ℝ) :
    referenceRadialScalarForce (chi0 + eps) =
      -(2 * chi0 ^ 2) * eps - 3 * chi0 * eps ^ 2 - eps ^ 3 := by
  simp [referenceRadialScalarForce]
  ring

/-- Quartic-reference candidate squared frequency in terms of `B`. -/
def referenceRadialFrequencySquareFromB (candidateB : ℝ) : ℝ :=
  2 * chi0 ^ 2 / candidateB

/-- Quartic-reference candidate squared frequency in terms of kappa. -/
def referenceRadialFrequencySquareFromKappa
    (candidateKappa : ℝ) : ℝ :=
  2 * chi0 * candidateKappa

theorem reference_frequency_parameterizations_agree
    (candidateKappa candidateB : ℝ) (hB : candidateB ≠ 0)
    (hrelation : NormalizationRelation candidateKappa candidateB) :
    referenceRadialFrequencySquareFromB candidateB =
      referenceRadialFrequencySquareFromKappa candidateKappa := by
  unfold referenceRadialFrequencySquareFromB
    referenceRadialFrequencySquareFromKappa NormalizationRelation at *
  rw [← hrelation]
  field_simp [hB]

theorem legacy_reference_radial_frequency_square :
    referenceRadialFrequencySquareFromKappa legacyKappaControl = 38 / 63 := by
  norm_num [referenceRadialFrequencySquareFromKappa,
    legacyKappaControl, chi0]

theorem c19_weight_reference_radial_frequency_square :
    referenceRadialFrequencySquareFromKappa c19WeightKappaControl = 38 := by
  norm_num [referenceRadialFrequencySquareFromKappa,
    c19WeightKappaControl, chi0]

theorem equal_metric_reference_radial_frequency_square :
    referenceRadialFrequencySquareFromKappa equalMetricKappa = 722 := by
  norm_num [referenceRadialFrequencySquareFromKappa, equalMetricKappa, chi0]

theorem reference_candidate_radial_frequency_squares_strictly_ordered :
    referenceRadialFrequencySquareFromKappa legacyKappaControl <
      referenceRadialFrequencySquareFromKappa c19WeightKappaControl ∧
    referenceRadialFrequencySquareFromKappa c19WeightKappaControl <
      referenceRadialFrequencySquareFromKappa equalMetricKappa := by
  norm_num [referenceRadialFrequencySquareFromKappa, legacyKappaControl,
    c19WeightKappaControl, equalMetricKappa, chi0]

/-- Scoped certificate for the retained quartic reference-action radial slice. -/
structure ReferenceRadialResponseCertificate : Prop where
  /-- The native potential slice component of this certificate. -/
  nativePotentialSlice : ∀ q,
    sitePotential chi0 (referenceRadialScalarState q) () =
      referenceRadialScalarPotential q
  /-- The native force component of this certificate. -/
  nativeForce : ∀ eps,
    referenceRadialScalarForce (chi0 + eps) =
      -(2 * chi0 ^ 2) * eps - 3 * chi0 * eps ^ 2 - eps ^ 3
  /-- The parameter bridge component of this certificate. -/
  parameterBridge : ∀ candidateKappa candidateB,
    candidateB ≠ 0 →
    NormalizationRelation candidateKappa candidateB →
    referenceRadialFrequencySquareFromB candidateB =
      referenceRadialFrequencySquareFromKappa candidateKappa
  /-- The legacy square component of this certificate. -/
  legacySquare :
    referenceRadialFrequencySquareFromKappa legacyKappaControl = 38 / 63
  /-- The c19 weight square component of this certificate. -/
  c19WeightSquare :
    referenceRadialFrequencySquareFromKappa c19WeightKappaControl = 38
  /-- The equal metric square component of this certificate. -/
  equalMetricSquare :
    referenceRadialFrequencySquareFromKappa equalMetricKappa = 722
  /-- The ordering component of this certificate. -/
  ordering :
    referenceRadialFrequencySquareFromKappa legacyKappaControl <
      referenceRadialFrequencySquareFromKappa c19WeightKappaControl ∧
    referenceRadialFrequencySquareFromKappa c19WeightKappaControl <
      referenceRadialFrequencySquareFromKappa equalMetricKappa

theorem reference_radial_response : ReferenceRadialResponseCertificate where
  nativePotentialSlice := reference_radial_scalar_potential_is_native_site_slice
  nativeForce := reference_radial_force_expansion
  parameterBridge := reference_frequency_parameterizations_agree
  legacySquare := legacy_reference_radial_frequency_square
  c19WeightSquare := c19_weight_reference_radial_frequency_square
  equalMetricSquare := equal_metric_reference_radial_frequency_square
  ordering := reference_candidate_radial_frequency_squares_strictly_ordered

end
end LeanDirac
