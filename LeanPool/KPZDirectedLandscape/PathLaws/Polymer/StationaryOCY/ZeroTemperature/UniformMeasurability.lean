/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Moments
public import Mathlib.Topology.Order.IsLUB

/-! # Uniform measurability -/

@[expose] public section

/-!
# Measurability of the zero-temperature observables

R, `FE_blpp` and `B_poly`. Continuous profiles allow the compact error to be
computed on a countable dense subset. The pathwise result is an explicit
parallel-task dependency, with its complete approved contract.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY.BF

private theorem continuous_terminal_environment {n : ℕ} (α : ℝ) :
    Continuous (R.terminalEnvironment (n := n) α) := by
  apply continuous_pi
  intro i
  unfold R.terminalEnvironment
  split <;> fun_prop

private theorem measurable_free_energy (n : ℕ+) (α : ℝ)
    (β : PositiveReal) (u : ℝ) :
    Measurable (fun M : R.Model α n.val => R.F M β u) := by
  have ht : Measurable (fun M : R.Model α n.val => R.terminalEnvironment α M.val) :=
    (continuous_terminal_environment α).measurable.comp measurable_subtype_coe
  have hc : Measurable (fun M : R.Model α n.val => R.atTemperature M β) := ht.subtype_mk
  have hm : Measurable (fun M : R.Model α n.val => (R.atTemperature M β, u)) :=
    hc.prodMk measurable_const
  have hf : Measurable (fun z : Model β n.val × ℝ => StationaryOCY.F z.1 z.2 0) :=
    (measurable_Z_F (β := β) (n := n.val) 0).2
  change Measurable ((fun z : Model β n.val × ℝ => StationaryOCY.F z.1 z.2 0) ∘
    (fun M : R.Model α n.val => (R.atTemperature M β, u)))
  exact hf.comp hm

private theorem measurable_last_passage (n : ℕ+) (α : ℝ) (u : ℝ) :
    Measurable (fun M : R.Model α n.val => R.L M u) := by
  -- The model guard bounds the variational supremum, whose summands are continuous.
  have hc (γ : closedSimplex (n.val - (0 : Fin (n.val + 1)).val)) :
      Continuous (fun M : R.Model α n.val =>
        lastPassageEnergy (R.terminalEnvironment α M.val) u 0 γ) := by
    unfold lastPassageEnergy
    have hh : Continuous (fun M : R.Model α n.val =>
        H (R.terminalEnvironment α M.val) u 0 γ.val) :=
      (continuous_H_joint (0 : Fin (n.val + 1))).comp
      ((((continuous_terminal_environment α).comp continuous_subtype_val).prodMk
        continuous_const).prodMk continuous_const)
    exact hh.sub continuous_const
  exact (lowerSemicontinuous_ciSup (fun M : R.Model α n.val => M.property.2 u 0)
    (fun γ => (hc γ).lowerSemicontinuous)).measurable

/-- The free energy, last-passage value, and every positive power of their
compact uniform error are measurable under the Brownian input law;
R, `FE_blpp`, `B_poly`. The full pathwise-limit contract is supplied by
`KH-PROVE-BF-R-PATH` in parallel mode. -/
theorem zero_temperature_measurability_of_deps
    (hpath : ∀ (n : ℕ+) (α : ℝ) (M : R.Model α n.val)
      (A : ℝ) (_ : 1 ≤ A)
      (_ : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
      (J : Set ℝ) (_ : IsCompact J),
      Continuous (R.L M) ∧
      Filter.Tendsto (fun β => R.uniformError M β 0 J)
        R.zeroTemperatureLimit (𝓝 0))
    (n : ℕ+) (α : ℝ)
    (P : Measure (R.Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) :
    (∀ β u, AEMeasurable (fun M => R.F M β u) P) ∧
    (∀ u, AEMeasurable (fun M => R.L M u) P) ∧
    ∀ (β : PositiveReal) (p : ℝ), 0 < p →
      AEMeasurable (fun M => R.uniformError M β 0 J ^ p) P := by
  refine ⟨fun β u => (measurable_free_energy n α β u).aemeasurable,
    fun u => (measurable_last_passage n α u).aemeasurable, ?_⟩
  intro β p _hp
  -- B_poly chooses one finite envelope for every spatial point and level.
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  have hfin := (PathLaws.polynomial_brownian_envelope_moments_provider θ P
    (fun i M => M.val i) hB).1
  have hcont : ∀ᵐ M ∂P, Continuous (fun u => R.F M β u - R.L M u) := by
    filter_upwards [hfin] with M hM
    obtain ⟨hA, hbM⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
    obtain ⟨D, hD, hd⟩ := R.terminalEnvironment_polynomial_bound α M.val _
      (zero_le_one.trans hA) hbM
    have hZ := continuous_Z_of_polynomial (R.atTemperature M β) D hD hd 0
    have hF : Continuous (R.F M β) :=
      (hZ.log (fun u => (M.property.1 β u 0).2.ne')).const_mul _
    exact hF.sub (hpath n α M _ hA hbM J hJ).1
  -- On a compact set, continuity identifies the supremum with a countable one.
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense J
  have : Countable S := hScount.to_subtype
  have hmeas : AEMeasurable (fun M : R.Model α n.val =>
      ⨆ u : S, ENNReal.ofReal (|R.F M β u.val.val - R.L M u.val.val|)) P :=
    AEMeasurable.iSup fun u => by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((measurable_free_energy n α β u.val.val).sub
          (measurable_last_passage n α u.val.val)).norm.ennreal_ofReal.aemeasurable
  have heq : (fun M : R.Model α n.val =>
      ⨆ u : S, ENNReal.ofReal (|R.F M β u.val.val - R.L M u.val.val|)) =ᵐ[P]
        (fun M => R.uniformError M β 0 J) := by
    filter_upwards [hcont] with M hM
    exact hSdense.ciSup' ((ENNReal.continuous_ofReal.comp hM.abs).comp continuous_subtype_val)
  exact (hmeas.congr heq).pow_const p

end PathLaws.StationaryOCY.BF
