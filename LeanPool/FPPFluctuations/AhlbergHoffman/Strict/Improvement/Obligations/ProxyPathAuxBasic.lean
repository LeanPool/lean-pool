/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAux
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Real-variable and integration lemmas for `proxy_path`

Source: Part V, Proposition 2.3 and Section 2 (proof of Part V, Proposition 2.3). The raw bounded
minimum is measurable in the configuration; the
exponential tails of the proof combine to a single `exp(-c R^{1/4})`; the polynomial terms `R^{7/8}`
and
`R exp(-c R^{1/4})` are `o(R)`; and `E |C - g| ≤ (E C - g) + 2 (s + g P(T < g - s))` when `T ≤ C`,
`T ≥ 0`
(the identity `E |C - g| = E (C - T) + 2 E (g - C)₊` of Part V, Section 2 with `(g - C)₊ ≤ (g -
T)₊`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ProxyPath

/-- The raw bounded minimum is measurable in the configuration. -/
theorem measurable_boundedMinimum (x y : ℤ × ℤ) (L : ℕ) :
    Measurable fun ω : Config => boundedMinimum ω x y L := by
  have : Countable (grid.Walk x y) := SimpleGraph.Walk.support_injective.countable
  unfold boundedMinimum
  refine Measurable.iInf fun γ => Measurable.iInf_Prop _ ?_
  exact (AhlbergHoffman.Shape.measurable_walkCost γ).coe_nnreal_ennreal

/-- The three exponential tails of the proof are bounded by one exponential in the fourth root of
`R`.
-/
theorem tail_combine (C₁ c₁ c₂ : ℝ) (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (k R : ℕ) (hk : 1
  ≤ k)
    (hR : 1 ≤ R) :
    C₁ * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) + 2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ))) +
        2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 4 : ℝ))) ≤
      (C₁ + 4) * Real.exp (-(min c₁ c₂ * (R : ℝ) ^ (1 / 4 : ℝ))) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : (0 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hqR : (R : ℝ) ^ (1 / 4 : ℝ) ≤ R := by
    calc (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one _
  have hqh : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hm1 : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hm2 : min c₁ c₂ ≤ c₂ := min_le_right _ _
  have hmpos : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  set m := min c₁ c₂ with hm
  set q := (R : ℝ) ^ (1 / 4 : ℝ) with hq
  have e1 : Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) ≤ Real.exp (-(m * q)) := by
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h1 : q ≤ k * R + 1 := by nlinarith
    nlinarith
  have e2 : Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ))) ≤ Real.exp (-(m * q)) := by
    refine Real.exp_le_exp.2 ?_
    have : m * q ≤ c₂ * (R : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
    linarith
  have e3 : Real.exp (-(c₂ * q)) ≤ Real.exp (-(m * q)) := by
    refine Real.exp_le_exp.2 ?_
    have : m * q ≤ c₂ * q := by nlinarith
    linarith
  nlinarith [mul_le_mul_of_nonneg_left e1 hC₁]

/-- The polynomial terms `R^{7/8}` and `R exp(-c R^{1/4})` are `o(R)`. -/
theorem l1_small (C c w ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R →
      2 * (C * (R : ℝ) ^ (7 / 8 : ℝ) + w * R * (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))))) ≤
        ε * R := by
  have hnat : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun R : ℕ => (R : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hnat
  have h2 : Tendsto (fun R : ℕ => Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop (by norm_num)).comp hnat))
  have h3 : Tendsto (fun R : ℕ => 2 * (C * (R : ℝ) ^ (-(1 / 8 : ℝ)) +
      w * (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ)))))) atTop (𝓝 0) := by
    simpa using ((h1.const_mul C).add ((h2.const_mul C).const_mul w)).const_mul 2
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hε))
  refine ⟨R₀, fun R hR hR1 => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have h78 : (R : ℝ) ^ (7 / 8 : ℝ) = R * (R : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [show (7 / 8 : ℝ) = 1 + -(1 / 8) by norm_num, Real.rpow_add hR0, Real.rpow_one]
  have := hR₀ R hR
  rw [h78]
  have h5 : 2 * (C * ((R : ℝ) * (R : ℝ) ^ (-(1 / 8 : ℝ))) +
      w * R * (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))))) =
      R * (2 * (C * (R : ℝ) ^ (-(1 / 8 : ℝ)) + w * (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))))))
        := by
    ring
  rw [h5, mul_comm (ε : ℝ) (R : ℝ)]
  exact mul_le_mul_of_nonneg_left this.le hR0.le

/-- `E |C - g| ≤ (E C - g) + 2 (s + g P(T < g - s))` for `0 ≤ T ≤ C` and `0 ≤ g`, `0 ≤ s`. -/
theorem integral_abs_sub_le {P : Measure Config} [IsProbabilityMeasure P] {Cz Tz : Config → ℝ}
    (hCz : Integrable Cz P) (hTz : Measurable Tz) (hT0 : ∀ ω, 0 ≤ Tz ω) (hTC : ∀ ω, Tz ω ≤ Cz ω)
    {g s : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s) :
    ∫ ω, |Cz ω - g| ∂P ≤
      ((∫ ω, Cz ω ∂P) - g) + 2 * (s + g * P.real {ω | Tz ω < g - s}) := by
  have hA : MeasurableSet {ω | Tz ω < g - s} := measurableSet_lt hTz measurable_const
  have hind : Integrable ({ω | Tz ω < g - s}.indicator (fun _ => g)) P :=
    (integrable_const g).indicator hA
  have hpt : ∀ ω, |Cz ω - g| ≤ (Cz ω - g) + 2 * s + 2 * {ω | Tz ω < g - s}.indicator (fun _ =>
    g) ω := by
    intro ω
    have h0 := hT0 ω
    have h1 := hTC ω
    by_cases hω : ω ∈ {ω | Tz ω < g - s}
    · rw [Set.indicator_of_mem hω]
      rw [abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hω]
      have : g - s ≤ Tz ω := not_lt.1 hω
      rw [abs_le]
      constructor <;> linarith
  calc ∫ ω, |Cz ω - g| ∂P
      ≤ ∫ ω, ((Cz ω - g) + 2 * s + 2 * {ω | Tz ω < g - s}.indicator (fun _ => g) ω) ∂P :=
        integral_mono (hCz.sub (integrable_const g)).abs
          (((hCz.sub (integrable_const g)).add (integrable_const _)).add (hind.const_mul 2)) hpt
    _ = ((∫ ω, Cz ω ∂P) - g) + 2 * (s + g * P.real {ω | Tz ω < g - s}) := by
        have i1 : Integrable (fun ω => Cz ω - g) P := hCz.sub (integrable_const g)
        have i2 : Integrable (fun ω => Cz ω - g + 2 * s) P := i1.add (integrable_const _)
        have i3 : Integrable (fun ω => 2 * {ω | Tz ω < g - s}.indicator (fun _ => g) ω) P :=
          hind.const_mul 2
        have e1 : ∫ ω, 2 * {ω | Tz ω < g - s}.indicator (fun _ => g) ω ∂P = 2 * (P.real {ω | Tz ω <
          g - s} * g) := by
          rw [integral_const_mul, integral_indicator_const _ hA, smul_eq_mul]
        have e2 : ∫ ω, (Cz ω - g) ∂P = (∫ ω, Cz ω ∂P) - g := by
          rw [integral_sub hCz (integrable_const g), integral_const, probReal_univ, one_smul]
        rw [integral_add i2 i3, integral_add i1 (integrable_const _), e1, e2, integral_const,
          probReal_univ,
          one_smul]
        ring

end AhlbergHoffman.Strict.Improvement.ProxyPath
