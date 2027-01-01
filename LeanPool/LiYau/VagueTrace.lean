/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import LeanPool.LiYau.VagueBound

/-! # Vague convergence and uniqueness for a possibly infinite initial measure -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped CompactlySupported
namespace LiYau.GradientKernel
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] (G : GradientKernel X) {A Λ δ t : ℝ}

variable [SecondCountableTopology X] [GeodesicSpace X] [SFinite G.μ]
  {c : ℝ} {ν ρ : Measure X} [SFinite ν]

theorem vague_trace (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : G.LY A Λ δ)
    (hc : 0 < c) (o : X) (i : Integrable (G.p c o) ν) (f : C_c(X, ℝ)) :
    Tendsto (fun t => ∫ x, f x * (∫ z, G.p t x z ∂ν) ∂G.μ)
      (𝓝[>] 0) (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨B,hB⟩ := G.test_bound hA hΛ hδ L hc o f
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (c/2) := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (half_pos hc)).filter_mono
      nhdsWithin_le_nhds] with s hs hst using ⟨hs,hst⟩
  let g := fun t (q : X × X) => G.p t q.1 q.2 * f q.2
  have j (t : ℝ) (ht : t ∈ Ioo 0 (c/2)) : Integrable (g t) (ν.prod G.μ) := by
    have e : Continuous (fun q : X × X => G.p t q.1 q.2) := G.cont.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht.1,mem_univ _⟩)
    have m : StronglyMeasurable (g t) :=
      (e.mul (f.continuous.comp continuous_snd)).stronglyMeasurable
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (G.test_integrable f ht.1),?_⟩
    apply (i.const_mul B).mono'
      (StronglyMeasurable.integral_prod_right (f :=
        fun z x => ‖g t (z,x)‖) m.norm).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hB t ht z
  have l : Tendsto (fun t => ∫ z, ∫ x, g t (z,x) ∂G.μ ∂ν)
      (𝓝[>] 0) (𝓝 (∫ z, f z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => B * G.p c o z)
      (a.mono fun t ht => (j t ht).integral_prod_left.aestronglyMeasurable) ?_
      (i.const_mul B) (Eventually.of_forall (G.test_tendsto hA hΛ hδ L f))
    filter_upwards [a] with t ht
    filter_upwards with z
    exact (norm_integral_le_integral_norm _).trans (hB t ht z)
  apply l.congr'
  filter_upwards [a] with t ht
  rw [integral_integral_swap (j t ht)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [g]
  rw [G.symm t z x,mul_comm]

theorem initial_unique [ν.Regular] [ρ.Regular] (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : G.LY A Λ δ) (hc : 0 < c) (o : X) (i : Integrable (G.p c o) ν)
    (j : Integrable (G.p c o) ρ)
    (e : ∃ᶠ t in 𝓝[>] (0 : ℝ), (fun x => ∫ z, G.p t x z ∂ν) =ᵐ[G.μ]
      fun x => ∫ z, G.p t x z ∂ρ) : ν = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply tendsto_nhds_unique_of_frequently_eq (G.vague_trace hA hΛ hδ L hc o i f)
    (G.vague_trace hA hΛ hδ L hc o j f)
  apply e.mono
  intro t ht
  exact integral_congr_ae (ht.mono fun x hx => congrArg (f x * ·) hx)

end
end LiYau.GradientKernel
