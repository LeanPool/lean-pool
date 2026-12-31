/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.TimeShift
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.WeightedShortBlock

/-! Splitting exponential occupation at deterministic block endpoints in [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- Exponential occupation up to an initial-interval endpoint. This is
the past weight used in [BI-4.2]. -/
noncomputable def prefixExponential (α : ℝ≥0) (V : ℝ → ℝ≥0)
    (B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)) (d : ℝ) (s : Iic T) (ω : Ω) : ℝ≥0∞ :=
  potentialOccupationExponential α V (fun u : Iic s.val => d + B (prefixTime s u) ω 0)

/-- The initial exponential weight is measurable in the specified past.
On continuous paths this supplies valid conditioning weights in [BI-4.2]. -/
theorem measurable_prefixExponential
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (hc : ∀ ω, Continuous (fun u => B u ω))
    (V : ℝ → ℝ≥0) (hV : Measurable V) (d : ℝ) (α : ℝ≥0) (s : Iic T) :
    Measurable[ℱ s.val] (prefixExponential α V B d s) := by
  have hp : Measurable[(inferInstance : MeasurableSpace (Iic s.val)).prod (ℱ s.val)]
      (fun p : Iic s.val × Ω => d + B (prefixTime s p.1) p.2 0) := by
    apply measurable_uncurry_of_continuous_of_measurable (m := ℱ s.val)
      (u := fun (u : Iic s.val) (ω : Ω) => d + B (prefixTime s u) ω 0)
    · intro ω
      exact (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => d + z 0).comp
        ((hc ω).comp (continuous_subtypeVal.subtype_mk _))
    · intro u
      exact measurable_const.add
        ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp
          ((hB.adapted (prefixTime s u)).mono (ℱ.mono u.property) le_rfl))
  exact (PathLaws.measurable_potentialOccupation_provider (mΩ := ℱ s.val) V hV _ hp α).2

/-- Zero time has exponential occupation one, the initial value for
block iteration in [BI-4.2]. -/
theorem prefixExponential_zero (α : ℝ≥0) (V : ℝ → ℝ≥0)
    (B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)) (d : ℝ) (ω : Ω) :
    prefixExponential α V B d ⟨0, T.val_nonneg⟩ ω = 1 := by
  simp only [prefixExponential, potentialOccupationExponential, potentialOccupation,
    occupationTimeMeasure_zero, lintegral_zero_measure, mul_zero,
    EReal.coe_ennreal_zero, EReal.exp_zero]

/-- Splitting the time integral multiplies the two extended exponential
weights, as used at every block endpoint in [BI-4.2]. -/
theorem prefixExponential_split (α : ℝ≥0) (V : ℝ → ℝ≥0)
    (B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)) (d : ℝ)
    (s t : Iic T) (hst : s ≤ t) (ω : Ω) :
    prefixExponential α V B d t ω = prefixExponential α V B d s ω *
      potentialOccupationExponential α V (fun u => d + B (intervalTime s t hst u) ω 0) := by
  have h := lintegral_prefix_add_interval (fun u => (V (d + B u ω 0) : ℝ≥0∞)) s t hst
  unfold prefixExponential potentialOccupationExponential potentialOccupation
  rw [h, mul_add, EReal.coe_ennreal_add, EReal.exp_add]

/-- Conditioning on one short block multiplies the expectation of the
past weight by at most two, exactly as in [BI-4.2]. -/
theorem expected_prefixExponential_step
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (hc : ∀ ω, Continuous (fun u => B u ω))
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (α : ℝ≥0)
    (s t : Iic T) (hst : s ≤ t)
    (hsmall : (α : ℝ) * Real.sqrt (((t.val - s.val : ℝ≥0) : ℝ) / Real.pi) ≤ 1 / 2) :
    (∫⁻ ω, prefixExponential α V B d t ω ∂P) ≤
      2 * ∫⁻ ω, prefixExponential α V B d s ω ∂P := by
  obtain ⟨F, hF, hshift⟩ := brownian_shift_interval hB s t hst
  let C := fun u ω => B (intervalTime s t hst u) ω - B s ω
  have hC : ∀ ω, Continuous (fun u => C u ω) := fun ω =>
    ((hc ω).comp ((continuous_const.add continuous_subtypeVal).subtype_mk _)).sub continuous_const
  have hF0 : F 0 = ℱ s.val := (hF 0).trans (congrArg ℱ (add_zero s.val))
  let D := fun ω => d + B s ω 0
  have hD : Measurable[F 0] D := by
    rw [hF0]
    exact measurable_const.add
      ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp (hB.adapted s))
  have hw : Measurable[F 0] (prefixExponential α V B d s) := by
    rw [hF0]
    exact measurable_prefixExponential hB hc V hV d α s
  have hb := brownian_weighted_short_block hshift hC V hV hmass α hsmall D hD _ hw
  have hpath (ω : Ω) : (fun u => D ω + C u ω 0) =
      (fun u => d + B (intervalTime s t hst u) ω 0) := by
    funext u
    dsimp only [D, C]
    rw [PiLp.sub_apply]
    ring
  calc
    _ = ∫⁻ ω, prefixExponential α V B d s ω *
        potentialOccupationExponential α V (fun u => D ω + C u ω 0) ∂P := by
      apply lintegral_congr
      intro ω
      rw [prefixExponential_split α V B d s t hst ω, hpath ω]
    _ ≤ _ := hb

end PathLaws.OccupationExponential
