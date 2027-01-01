/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Mollify

/-! # Integrating the local slice equation on an arbitrary compact time window -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LiYau.FormData
variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  {J : Set ℝ} {U : Set X} {f g : ℝ → F} {v : ℝ → X → ℝ}

theorem patch_of_slice (hj : IsCompact J)
    (e : ∀ᵐ t ∂volume, t ∈ J → ∀ᵐ x ∂μ, x ∈ U → D.j (f t) x = v t x)
    (d : ∀ t ∈ J, HasDerivAt f (g t) t) (cg : ContinuousOn g J)
    (q : ∀ t ∈ J, ∀ φ, D.Test U φ → D.mass φ (g t) + D.energy (f t) φ = 0) :
    ∃ w, D.Lift v J U w ∧ D.Equation J U w := by
  classical
  have cf : ContinuousOn f J := fun t ht => (d t ht).continuousAt.continuousWithinAt
  refine ⟨J.indicator f,⟨?_,?_⟩,?_⟩
  · rw [memLp_indicator_iff_restrict hj.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simpa using hj.measure_lt_top⟩
    obtain ⟨C,hC⟩ := hj.exists_bound_of_continuousOn cf
    exact MemLp.of_bound (cf.aestronglyMeasurable hj.measurableSet) C
      ((ae_restrict_mem hj.measurableSet).mono hC)
  · filter_upwards [e] with t he ht
    rw [indicator_of_mem ht]
    exact he ht
  intro ζ hζ hz φ hφ
  let V := fun t => D.mass φ (J.indicator f t)
  let W := fun t => D.mass φ (J.indicator g t)
  have I (u : ℝ → F) (c : ContinuousOn u J) (a : ℝ → ℝ) (b : Continuous a) :
      Integrable (a * fun t => D.mass φ (J.indicator u t)) := by
    have H := (b.continuousOn.mul ((D.mass φ).continuous.comp_continuousOn c)
      |>.integrableOn_compact (μ := volume) hj)
    apply ((integrable_indicator_iff hj.measurableSet).mpr H).congr
    filter_upwards with t
    by_cases h : t ∈ J <;> simp [h]
  have E : ∀ t ∈ tsupport ζ, HasDerivAt V (W t) t := by
    intro t ht
    have i := hz ht
    have H : J.indicator f =ᶠ[𝓝 t] f := by
      filter_upwards [mem_interior_iff_mem_nhds.mp i] with y hy using indicator_of_mem hy f
    unfold W
    rw [indicator_of_mem (interior_subset i)]
    exact (D.mass φ).hasFDerivAt.comp_hasDerivAt _
      ((d t (interior_subset i)).congr_of_eventuallyEq H)
  have HH := integral_mul_deriv_eq_deriv_mul_of_integrable (u := ζ) (u' := deriv ζ)
    (fun t _ => ((hζ.differentiable (by simp)) t).hasDerivAt) E
    (I g cg _ hζ.continuous) (I f cf _ (hζ.continuous_deriv (by simp))) (I f cf _ hζ.continuous)
  have H : (∫ s, deriv ζ s * V s) = -(∫ s, ζ s * W s) := by linarith
  refine H.trans ?_
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  by_cases n : ζ t = 0
  · simp [n]
  have i := interior_subset (hz (subset_closure n))
  unfold W
  rw [indicator_of_mem i,indicator_of_mem i,← mul_neg,neg_eq_of_add_eq_zero_right (q t i φ hφ)]

end LiYau.FormData
