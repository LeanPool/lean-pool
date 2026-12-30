/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedLongSurvival

/-! # Variation of the spaced long-survival prefix -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PathLaws

/-- The actual conditioned compact prefix and the compact Doob law have
vanishing signed variation on the positive-survival domain, by
`tendsto_spaced_doob_path_density_l1` and
`brownianChamber_conditioned_prefix_doob_density` (DOV `SS:brownian`). -/
theorem tendsto_spaced_conditioned_prefix_totalVariation {n : ℕ}
    (s : ℝ≥0) (hs : 0 < s) :
    let E := {ε : {ε : ℝ // 0 < ε} //
      s < (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ ∧
      0 < brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ}
    let x := fun ε : E => (⟨fun i : Fin n => ε.val.val * (i : ℝ),
      strictMono_spaced_start ε.val.property⟩ : BrownianChamber n)
    let T : E → ℝ≥0 := fun ε => (⟨ε.val.val, ε.val.property.le⟩ : ℝ≥0)⁻¹
    let P : E → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) := fun ε =>
      ⟨(brownianChamberKernel n (s + (T ε - s)) (x ε).val Set.univ)⁻¹ •
        (((brownianChamberPathsKernel n (s + (T ε - s)) (x ε).val).restrict
          (brownianChamberSurvival (s + (T ε - s)))).map
            (brownianChamberPathRestrict s (T ε - s))),
        ⟨(brownianChamber_conditioned_prefix_density s (T ε - s) (x ε).val (by
          have ht : s + (T ε - s) = T ε := by
            rw [add_comm]; exact tsub_add_cancel_of_le ε.property.1.le
          rw [ht]; exact ε.property.2)).1⟩⟩
    let Q : E → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) := fun ε =>
      ⟨brownianChamberDoobPathLaw s (x ε), ⟨brownianChamberDoobPathLaw_mass s (x ε)⟩⟩
    Tendsto (fun ε => (((P ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure -
      (Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure).totalVariation Set.univ))
      (comap Subtype.val (comap Subtype.val (𝓝[>] (0 : ℝ)))) (𝓝 0) := by
  intro E x T P Q
  let f := fun (ε : E) X =>
      ((brownianChamberKernel n (T ε - s) (brownianChamberEndpoint s X) Set.univ).toReal /
        (Matrix.vandermonde (brownianChamberEndpoint s X)).det) /
      ((brownianChamberKernel n (T ε) (x ε).val Set.univ).toReal /
        (Matrix.vandermonde (x ε).val).det)
  -- The actual prefix is the Doob law with the accepted endpoint density.
  have hd (ε : E) : (P ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))) = (Q ε : Measure (Fin n
    → C(Set.Icc (0 : ℝ) s, ℝ))).withDensity
      (fun X => ENNReal.ofReal (f ε X)) := by
    have ht : s + (T ε - s) = T ε := by
      rw [add_comm]; exact tsub_add_cancel_of_le ε.property.1.le
    have hp : 0 < brownianChamberKernel n (s + (T ε - s)) (x ε).val Set.univ := by
      rw [ht]; exact ε.property.2
    have h := brownianChamber_conditioned_prefix_doob_density s (T ε - s) (x ε) hp
    conv at h => rhs; rw [ht]
    exact h
  have hi (ε : E) : Integrable (f ε) (Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))) := by
    have ht : s + (T ε - s) = T ε := by
      rw [add_comm]; exact tsub_add_cancel_of_le ε.property.1.le
    have hp : 0 < brownianChamberKernel n (s + (T ε - s)) (x ε).val Set.univ := by
      rw [ht]; exact ε.property.2
    have h := (brownianChamber_conditioned_prefix_doob_density_mean s (T ε - s) (x ε) hp).1
    rw [ht] at h
    exact h
  have hn (ε : E) : 0 ≤ᵐ[(Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))] f ε := by
    have hsupport : ∀ᵐ X ∂(Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))),
      StrictMono (brownianChamberEndpoint s X) := by
      apply (withDensity_absolutelyContinuous _ _).ae_le
      exact brownianChamber_killed_prefix_endpoint_ae s (x ε).val
    filter_upwards [hsupport] with X hX
    exact div_nonneg (div_nonneg ENNReal.toReal_nonneg
      (vandermonde_det_pos_of_strictMono _ hX).le)
      (div_nonneg ENNReal.toReal_nonneg (vandermonde_det_pos_of_strictMono _ (x ε).property).le)
  -- The signed variation is the L¹ distance of the density from one.
  have hv (ε : E) : (((P ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure -
      (Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure).totalVariation Set.univ) =
      ENNReal.ofReal (∫ X, |f ε X - 1| ∂(Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ)))) := by
    have hsig : (P ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure = (Q ε : Measure
      (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).withDensityᵥ (f ε) := by
      ext A hA
      rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def, hd ε,
        withDensity_apply _ hA, withDensityᵥ_apply (hi ε) hA,
        ← ofReal_integral_eq_lintegral_ofReal (hi ε).integrableOn (ae_restrict_of_ae (hn ε)),
        ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (hn ε)))]
    have hq : (Q ε : Measure (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).toSignedMeasure = (Q ε : Measure
      (Fin n → C(Set.Icc (0 : ℝ) s, ℝ))).withDensityᵥ (fun _ => (1 : ℝ)) := by
      ext A hA
      rw [Measure.toSignedMeasure_apply_measurable hA, withDensityᵥ_apply (integrable_const 1) hA]
      simp [integral_const, measureReal_def]
    rw [hsig, hq, ← withDensityᵥ_sub' (hi ε) (integrable_const 1),
      SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ (f := fun X => f ε X - 1) ((hi ε).sub (integrable_const 1)),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (ofReal_integral_norm_eq_lintegral_eNorm ((hi ε).sub (integrable_const 1))).symm
  -- Transfer the already established L¹ limit to the positive-survival subtype.
  simp_rw [hv]
  have h := (tendsto_spaced_doob_path_density_l1 (n := n) s hs).2.comp
    (tendsto_comap : Tendsto (Subtype.val : E → {ε : ℝ // 0 < ε}) _ _)
  have hc : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt
  exact hc.comp h

end PathLaws
