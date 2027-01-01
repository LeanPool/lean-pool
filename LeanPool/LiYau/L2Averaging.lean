/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.L2TimeIntegral

/-! # Pointwise representatives of bounded families of L² functions -/

@[expose] public section

open MeasureTheory Set Filter
namespace LiYau.FormData
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [IsFiniteMeasure ν]
    {v : Y → Lp ℝ 2 μ} {g : Y → X → ℝ} {M : ℝ}

theorem bounded_L2_prod (m : Measurable (Function.uncurry g))
    (e : ∀ t, ⇑(v t) =ᵐ[μ] g t) (b : ∀ t, ‖v t‖ ≤ M) {A : Set X} (k : μ A < ⊤) :
    Integrable (Function.uncurry g) (ν.prod (μ.restrict A)) := by
  let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using k⟩
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    exact (finite_L2_set (v t) k).congr (ae_restrict_of_ae (e t))
  have j : Integrable (fun _ => μ.real A + M^2) ν := integrable_const _
  apply j.mono' m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with t
  obtain ⟨i,r⟩ := sq_L2 (v t) (e t)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have y : IntegrableOn (fun _ : X => (1:ℝ)) A μ := integrable_const _
  apply (integral_mono ((finite_L2_set (v t) k).norm.congr
    (ae_restrict_of_ae ((e t).mono fun _ hx => congrArg norm hx))) (y.add i.integrableOn)
    (show ∀ x, ‖g t x‖ ≤ 1 + (g t x)^2 from fun x => by
      rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|g t x| - 1),sq_abs (g t x)])).trans
  erw [integral_add y i.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
  exact add_le_add le_rfl ((setIntegral_le_integral i (ae_of_all _ fun _ => sq_nonneg _)).trans_eq r
    |>.trans
    (pow_le_pow_left₀ (norm_nonneg _) (b t) 2))

theorem bounded_L2_ae (i : Integrable v ν) (m : Measurable (Function.uncurry g))
    (e : ∀ t, ⇑(v t) =ᵐ[μ] g t) (b : ∀ t, ‖v t‖ ≤ M) :
    ⇑(∫ y, v y ∂ν) =ᵐ[μ] fun x => ∫ y, g y x ∂ν := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ k => finite_L2_set _ k)
    (fun _ _ k => (bounded_L2_prod m e b k).integral_prod_right) ?_
  intro A s k
  rw [← finite_L2_pair _ s k,← integral_inner i,← integral_integral_swap (bounded_L2_prod m e b k)]
  apply integral_congr_ae
  filter_upwards with y
  rw [finite_L2_pair _ s k]
  exact integral_congr_ae (ae_restrict_of_ae (e y))

end LiYau.FormData
