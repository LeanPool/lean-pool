/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ConditioningVariation
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Conditioning mixture variation -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PathLaws

/-- Eventwise estimate derived in Lean from the law of total probability for the
conditioning comparison of Dauvergne–Virág, Theorem 7.2, (64). -/
private theorem cond_event_bound {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {G A : Set Ω}
    (hG : MeasurableSet G) (hpos : Q G ≠ 0) :
    |(Q[|G] A).toReal - (Q A).toReal| ≤ (Q Gᶜ).toReal := by
  let : IsProbabilityMeasure Q[|G] := cond_isProbabilityMeasure hpos
  -- Expand the original law over the conditioning event and its complement.
  have hm := cond_add_cond_compl_eq (t := A) hG Q
  have hm' := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hm'
  have hg := measureReal_add_measureReal_compl (μ := Q) hG
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hg
  -- Both conditional probabilities lie between zero and one.
  have hp : (Q[|G] A).toReal ≤ 1 := measureReal_le_one
  have hp0 : 0 ≤ (Q[|G] A).toReal := ENNReal.toReal_nonneg
  have hc : (Q[|Gᶜ] A).toReal ≤ 1 := measureReal_le_one
  have hc0 : 0 ≤ (Q[|Gᶜ] A).toReal := ENNReal.toReal_nonneg
  have hgc0 : 0 ≤ (Q Gᶜ).toReal := ENNReal.toReal_nonneg
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hp0 hgc0, mul_nonneg hc0 hgc0,
    mul_nonneg (sub_nonneg.mpr hp) hgc0, mul_nonneg (sub_nonneg.mpr hc) hgc0]

/-- Averaging the conditioning estimate in Dauvergne–Virág, Theorem 7.2,
after (68), bounds the variation by the mean mass outside strict acceptance. -/
theorem totalVariation_mixture_cond_le
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (κ η : Kernel X Ω) [IsMarkovKernel κ] [IsMarkovKernel η]
    (G : X → Set Ω) (b : X → ℝ≥0∞) (hb : Measurable b)
    (h : ∀ᵐ x ∂ν, MeasurableSet (G x) ∧ κ x (G x) ≠ 0 ∧
      η x = (κ x)[|G x] ∧ κ x (G x)ᶜ ≤ b x) :
    (((η ∘ₘ ν).toSignedMeasure - (κ ∘ₘ ν).toSignedMeasure).totalVariation univ) / 2 ≤
      ∫⁻ x, b x ∂ν := by
  -- The infinite case is immediate.
  by_cases htop : ∫⁻ x, b x ∂ν = ∞
  · simp only [htop, le_top]
  let P : ProbabilityMeasure Ω := ⟨η ∘ₘ ν, inferInstance⟩
  let Q : ProbabilityMeasure Ω := ⟨κ ∘ₘ ν, inferInstance⟩
  -- Reduce the variation bound to differences on measurable events.
  apply totalVariation_sub_div_two_le_of_apply_bound P Q
  intro A hA
  -- Each conditional event difference is controlled by the bad mass.
  have hpoint : ∀ᵐ x ∂ν, η x A ≤ κ x A + b x ∧ κ x A ≤ η x A + b x := by
    filter_upwards [h] with x hx
    obtain ⟨hG, hpos, heq, hbad⟩ := hx
    have hd := cond_event_bound (κ x) hG hpos (A := A)
    rw [← heq] at hd
    have h1 := (abs_le.mp hd).2
    have h2 := (abs_le.mp hd).1
    by_cases hbtop : b x = ∞
    · simp [hbtop]
    · have hf : ((κ x) (G x)ᶜ).toReal ≤ (b x).toReal :=
        ENNReal.toReal_mono hbtop hbad
      constructor
      · apply ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top
        _ _, hbtop⟩) |>.mp
        rw [ENNReal.toReal_add (measure_ne_top _ _) hbtop]
        linarith
      · apply ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top
        _ _, hbtop⟩) |>.mp
        rw [ENNReal.toReal_add (measure_ne_top _ _) hbtop]
        linarith
  -- Integrate the two inequalities using measurable kernel evaluations.
  have hleft : (η ∘ₘ ν) A ≤ (κ ∘ₘ ν) A + ∫⁻ x, b x ∂ν := by
    rw [Measure.bind_apply hA η.aemeasurable, Measure.bind_apply hA κ.aemeasurable,
      ← lintegral_add_right _ hb]
    exact lintegral_mono_ae (hpoint.mono fun _ hx => hx.1)
  have hright : (κ ∘ₘ ν) A ≤ (η ∘ₘ ν) A + ∫⁻ x, b x ∂ν := by
    rw [Measure.bind_apply hA η.aemeasurable, Measure.bind_apply hA κ.aemeasurable,
      ← lintegral_add_right _ hb]
    exact lintegral_mono_ae (hpoint.mono fun _ hx => hx.2)
  -- Convert the finite integrated inequalities back to the real event difference.
  have hl := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htop⟩)).mpr hleft
  have hr := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htop⟩)).mpr hright
  rw [ENNReal.toReal_add (measure_ne_top _ _) htop] at hl hr
  apply (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal htop)
  change |((η ∘ₘ ν) A).toReal - ((κ ∘ₘ ν) A).toReal| ≤ _
  apply abs_le.mpr
  constructor <;> linarith

end PathLaws
