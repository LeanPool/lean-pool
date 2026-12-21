/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.L2TimeIntegral

/-! # Representatives of Bochner integrals with a pointwise integrable majorant -/

@[expose] public section

open MeasureTheory Set Filter
namespace LiYau.FormData
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SFinite ν]

theorem dominated_L2_ae {f : Y → Lp ℝ 2 μ} {g : Y → X → ℝ} {M : Y → ℝ}
    (i : Integrable f ν) (m : Measurable (Function.uncurry g))
    (j : Integrable M ν) (b : ∀ y x, |g y x| ≤ M y)
    (e : ∀ y, ⇑(f y) =ᵐ[μ] g y) :
    ⇑(∫ y, f y ∂ν) =ᵐ[μ] fun x => ∫ y, g y x ∂ν := by
  have P {A : Set X} (k : μ A < ⊤) :
      Integrable (Function.uncurry g) (ν.prod (μ.restrict A)) := by
    let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using k⟩
    exact (j.comp_fst _).mono' m.aestronglyMeasurable (Eventually.of_forall fun q => b q.1 q.2)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ k => finite_L2_set _ k)
    (fun _ _ k => (P k).integral_prod_right) ?_
  intro A h k
  rw [← finite_L2_pair _ h k,← integral_inner i,← integral_integral_swap (P k)]
  apply integral_congr_ae
  filter_upwards with y
  rw [finite_L2_pair _ h k]
  exact integral_congr_ae (ae_restrict_of_ae (e y))

end LiYau.FormData
