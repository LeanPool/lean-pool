/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.EigenGradient

/-! # Every all-time gradient rate is bounded by the positive spectrum -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet

variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
include B K

theorem smooth_bound_after {s C : ℝ} (m : 0 ≤ C)
    (h : ∀ᶠ t in atTop, ∀ f : X → ℝ, CMDiff ∞ f →
      ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        C * exp (-(s*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ) (b : r ∈ smoothSpectrum V A) :
    s ≤ r := by
  obtain ⟨l,f,c,n,j⟩ := b
  obtain ⟨y,d⟩ := eigen_nonflat l n j
  have t := horizontalNorm_continuous V c
  obtain ⟨x,_,u⟩ := isCompact_univ.exists_isMaxOn (Set.nonempty_of_mem (mem_univ y)) t.continuousOn
  have z : 0 < horizontalNorm V f x := d.trans_le (u (mem_univ y))
  have k := c.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  have e := (smooth_eigen B c k.coeFn_toLp).mpr j
  obtain ⟨g,i,v,w⟩ := K.continuous_eigen _ e
  have G := Measure.eq_of_ae_eq (v.symm.trans k.coeFn_toLp) i c.continuous
  subst g
  apply compare_eventual (C := C)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t' h' ht
  have q := h' f c x
  rw [funext (w t' ht),scaled_norm c (exp_pos _).le] at q
  apply le_of_mul_le_mul_right _ z
  refine q.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a₁ : Integrable (p t' x) μ := (K.mem ht x).integrable (by norm_num)
  calc
    _ ≤ ∫ y, p t' x y * horizontalNorm V f x ∂μ := by
      refine integral_mono ((K.mem ht x).integrable_mul
        (t.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)))
        (a₁.mul_const _) ?_
      exact fun y => mul_le_mul_of_nonneg_left (u (mem_univ y)) (K.pos _ ht x y).le
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_of_le_one_left z.le (K.mass_le_one ht x)


theorem smooth_bound {s : ℝ} (a : s ∈ smoothRates V μ p) (b : r ∈ smoothSpectrum V A) :
    s ≤ r := by
  obtain ⟨C,m,h⟩ := a
  exact smooth_bound_after B K m ((eventually_gt_atTop (0:ℝ)).mono h) b

theorem WeakRegular.gap [I.Boundaryless] [Nontrivial X] (q : WeakRegular μ V)
  (w : SubunitDistance V) :
    (form μ V).positiveSpectrum = smoothSpectrum V A ∧
    smoothRates V μ p = (dirichlet μ V (adjointsOf B)).formRates (dominant (adjointsOf B)) p ∧
    ∃ r, IsLeast (smoothSpectrum V A) r ∧ r ∈ upperBounds (smoothRates V μ p) ∧
      let G := (K.intrinsicGradient _ _ (w.intrinsic (adjointsOf B))).borel
      letI := G.finite_compact
      ∀ t, ∀ ht : 0 ≤ t, ‖G.centeredOp t ht‖ = exp (-(r*t)) := by
  have b := q.spectrum B
  have h := smooth_rates_of_pair B K (fun t ht f c =>
    q.pair B K ht (c.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  obtain ⟨r,i,j⟩ := K.compact_gap _ _ (w.intrinsic (adjointsOf B))
  rw [b] at i
  exact ⟨b,h,r,i,fun _ a => smooth_bound B K a i.1,j⟩

end
end LiYau.VectorForm
