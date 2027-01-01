/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Product

/-! # Time integration of jointly measurable representatives of continuous L² paths -/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a b : ℝ} {v : ℝ → Lp ℝ 2 μ} {g : ℝ → X → ℝ}

theorem finite_L2_set (u : Lp ℝ 2 μ) {A : Set X} (k : μ A < ⊤) : IntegrableOn u A μ := by
  let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using k⟩
  exact ((Lp.memLp u).restrict A).integrable (by norm_num)

theorem finite_L2_pair (u : Lp ℝ 2 μ) {A : Set X} (i : MeasurableSet A) (k : μ A < ⊤) :
    inner ℝ (indicatorConstLp 2 i k.ne (1:ℝ)) u = ∫ x in A, u x ∂μ := by
  rw [L2.inner_def,← integral_indicator i]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := i) (hμs := k.ne) (c := (1:ℝ))] with x hx
  rw [hx]
  by_cases h : x ∈ A <;> simp [h,RCLike.inner_apply]

theorem finite_L2_prod (c : Continuous v) (m : Measurable (Function.uncurry g))
    (e : ∀ t ∈ Ioc a b, ⇑(v t) =ᵐ[μ] g t) {A : Set X} (k : μ A < ⊤) :
    Integrable (Function.uncurry g) ((volume.restrict (Ioc a b)).prod (μ.restrict A)) := by
  let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using k⟩
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (finite_L2_set (v t) k).congr (ae_restrict_of_ae (e t ht))
  have j : IntegrableOn (fun t => μ.real A + ‖v t‖^2) (Ioc a b) volume :=
    ((continuous_const.add (c.norm.pow 2)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  apply j.mono' m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨i,r⟩ := sq_L2 (v t) (e t ht)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have y : IntegrableOn (fun _ : X => (1:ℝ)) A μ := integrable_const _
  apply (integral_mono ((finite_L2_set (v t) k).norm.congr
    (ae_restrict_of_ae ((e t ht).mono fun _ hx => congrArg norm hx))) (y.add i.integrableOn)
    (show ∀ x, ‖g t x‖ ≤ 1 + (g t x)^2 from fun x => by
      rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|g t x| - 1),sq_abs (g t x)])).trans
  erw [integral_add y i.integrableOn,setIntegral_const,smul_eq_mul,mul_one,← r]
  exact add_le_add le_rfl (setIntegral_le_integral i (ae_of_all _ fun _ => sq_nonneg _))

theorem time_L2_ae [SigmaFinite μ] (c : Continuous v) (m : Measurable (Function.uncurry g))
    (p : a ≤ b) (e : ∀ t ∈ Ioc a b, ⇑(v t) =ᵐ[μ] g t) :
    ⇑(∫ t in a..b, v t) =ᵐ[μ] fun x => ∫ t in a..b, g t x := by
  simp_rw [intervalIntegral.integral_of_le p]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ k => finite_L2_set _ k)
    (fun _ _ k => (finite_L2_prod c m e k).integral_prod_right) ?_
  intro A i k
  have j : IntegrableOn v (Ioc a b) volume :=
    (c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← finite_L2_pair _ i k,← integral_inner j,← integral_integral_swap (finite_L2_prod c m e k)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [finite_L2_pair _ i k]
  exact integral_congr_ae (ae_restrict_of_ae (e t ht))

end
end LiYau.FormData
