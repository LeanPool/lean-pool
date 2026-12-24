/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaCore

/-! # The continuous form core detects pointwise order of densities -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

variable {f g : X → ℝ}

/-- Pair the integrable function f with continuous core tests. -/
def testFunctional (hf : Integrable f μ) : D.coreSpace →ₗ[ℝ] ℝ where
  toFun k := ∫ x, f x * k.val x ∂μ
  map_add' k j := by
    change (∫ x, f x * (k.val x + j.val x) ∂μ) = _
    simp only [mul_add]
    exact integral_add (test_integrable hf k) (test_integrable hf j)
  map_smul' r k := by
    change (∫ x, f x * (r * k.val x) ∂μ) = r * ∫ x, f x * k.val x ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

omit [MetricSpace X] in
theorem density_set_integral (hf : Integrable f μ) (pf : ∀ x, 0 ≤ f x)
    {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, f x ∂μ) = (μ.withDensity fun x => ENNReal.ofReal (f x)).real s := by
  have t := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hf.aemeasurable.ennreal_ofReal.restrict (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun _ => (1:ℝ)) hs
  simpa [ENNReal.toReal_ofReal (pf _)] using t.symm

include h in
theorem core_order (hf : Integrable f μ) (hg : Integrable g μ)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (e : ∀ k : D.coreSpace, 0 ≤ k.val →
      (∫ x, f x * k.val x ∂μ) ≤ ∫ x, g x * k.val x ∂μ) : f ≤ᵐ[μ] g := by
  obtain ⟨ν,r,t⟩ := h.core_measure (testFunctional hg - testFunctional hf)
    (fun k hk => sub_nonneg.mpr (e k hk))
  have := density_finite hf
  have := density_finite hg
  have q : μ.withDensity (fun x => ENNReal.ofReal (f x)) + ν =
      μ.withDensity (fun x => ENNReal.ofReal (g x)) := by
    have : IsLocallyFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x)) + ν) := by
      constructor
      intro x
      obtain ⟨K,k,i⟩ := exists_compact_mem_nhds x
      refine ⟨K, i, ?_⟩
      rw [add_apply]
      exact ENNReal.add_lt_top.mpr ⟨k.measure_lt_top, k.measure_lt_top⟩
    apply h.core_ext
    intro k
    rw [integral_add_measure (f :=
      ⇑k.val) (k.val.continuous.integrable_of_hasCompactSupport k.val.hasCompactSupport)
      (k.val.continuous.integrable_of_hasCompactSupport k.val.hasCompactSupport),
      integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),t]
    simp only [ENNReal.toReal_ofReal (pf _),ENNReal.toReal_ofReal (pg _),smul_eq_mul]
    change (∫ x, f x * k.val x ∂μ) +
      ((∫ x, g x * k.val x ∂μ) - ∫ x, f x * k.val x ∂μ) = _
    ring
  apply ae_le_of_forall_setIntegral_le hf hg
  intro s hs _
  rw [density_set_integral hf pf hs,density_set_integral hg pg hs]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← q,add_apply]
  exact le_add_right le_rfl

end
end LiYau.FormData.IsDirichlet
