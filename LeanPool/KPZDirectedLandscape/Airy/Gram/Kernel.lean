/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import LeanPool.KPZDirectedLandscape.Airy.Decay.FixedLine
import LeanPool.KPZDirectedLandscape.Airy.Derivatives.Differentiate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
The Airy kernel in its Gram representation (Tracy–Widom, §IV.B, (4.5)).
The fixed-line Airy bound gives joint continuity and a global exponential envelope.
-/

public section

namespace KPZDirectedLandscape.Airy

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem norm_airyAi_mul_shift_le {C : ℝ} (hC : 0 < C)
    (hAi : ∀ z : ℝ, |airyAi z| ≤ C * Real.exp (-z)) (x y u : ℝ) :
    ‖airyAi (x + u) * airyAi (y + u)‖ ≤
      (C ^ 2 * Real.exp (-x) * Real.exp (-y)) * Real.exp (-2 * u) := by
  calc
    ‖airyAi (x + u) * airyAi (y + u)‖ ≤
        (C * Real.exp (-(x + u))) * (C * Real.exp (-(y + u))) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hAi _) (hAi _) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [neg_add, neg_add, Real.exp_add, Real.exp_add,
        show -2 * u = -u + -u by ring, Real.exp_add]
      ring

private theorem integrableOn_airyGram_majorant (A : ℝ) :
    IntegrableOn (fun u : ℝ => A * Real.exp (-2 * u)) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul A

private theorem continuous_airyAi_mul_shift (x y : ℝ) :
    Continuous (fun u => airyAi (x + u) * airyAi (y + u)) :=
  (contDiff_airyAi.continuous.comp (continuous_const.add continuous_id)).mul
    (contDiff_airyAi.continuous.comp (continuous_const.add continuous_id))

theorem integrableOn_airyAi_mul (x y : ℝ) :
    IntegrableOn (fun u => airyAi (x + u) * airyAi (y + u)) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, hAi⟩ := abs_airyAi_le_exp
  exact (integrableOn_airyGram_majorant (C ^ 2 * Real.exp (-x) * Real.exp (-y))).mono'
    (continuous_airyAi_mul_shift x y).aestronglyMeasurable
    (Eventually.of_forall (norm_airyAi_mul_shift_le hC hAi x y))

/-- The Airy kernel in its Gram integral representation. -/
@[expose] noncomputable def airyGramKernel (x y : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), airyAi (x + u) * airyAi (y + u)

theorem continuous_airyGramKernel : Continuous (Function.uncurry airyGramKernel) := by
  obtain ⟨C, hC, hAi⟩ := abs_airyAi_le_exp
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q u => airyAi (q.1 + u) * airyAi (q.2 + u)
  have hfst : ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.1 - 1 < q.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (sub_lt_self _ one_pos))
  have hsnd : ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.2 - 1 < q.2 :=
    continuous_snd.continuousAt (Ioi_mem_nhds (sub_lt_self _ one_pos))
  refine continuousAt_of_dominated (F := F)
    (Eventually.of_forall fun q => (continuous_airyAi_mul_shift q.1 q.2).aestronglyMeasurable)
    ?_ (integrableOn_airyGram_majorant
      (C ^ 2 * Real.exp (-(p.1 - 1)) * Real.exp (-(p.2 - 1)))) ?_
  · filter_upwards [hfst, hsnd] with q hq₁ hq₂
    exact Eventually.of_forall fun u => (norm_airyAi_mul_shift_le hC hAi q.1 q.2 u).trans
      (by gcongr)
  · refine Eventually.of_forall fun u => Continuous.continuousAt ?_
    exact (contDiff_airyAi.continuous.comp (continuous_fst.add continuous_const)).mul
      (contDiff_airyAi.continuous.comp (continuous_snd.add continuous_const))

theorem airyGramKernel_comm (x y : ℝ) : airyGramKernel x y = airyGramKernel y x := by
  unfold airyGramKernel
  exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ (airyAi (y + u)))

theorem norm_airyGramKernel_le_exp : ∃ C : ℝ, 0 < C ∧
    ∀ x y : ℝ, ‖airyGramKernel x y‖ ≤ C * Real.exp (-x) * Real.exp (-y) := by
  obtain ⟨C, hC, hAi⟩ := abs_airyAi_le_exp
  refine ⟨C ^ 2 / 2, by positivity, fun x y => ?_⟩
  calc
    ‖airyGramKernel x y‖ ≤
        ∫ u in Ioi (0 : ℝ), (C ^ 2 * Real.exp (-x) * Real.exp (-y)) * Real.exp (-2 * u) :=
      norm_integral_le_of_norm_le (integrableOn_airyGram_majorant _)
        (Eventually.of_forall (norm_airyAi_mul_shift_le hC hAi x y))
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
      simp only [mul_zero, Real.exp_zero]
      ring

end KPZDirectedLandscape.Airy
