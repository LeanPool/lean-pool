/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertRankOneResourceTrace
public import LeanPool.HalflineCapacityBounds.ScaledGaussianPhysicalFeasibility
public import Mathlib.MeasureTheory.Function.Holder

/-! Literal multiplication-energy cutoffs on the source half-line Hilbert
space. These bounded operators are constructed, and their monotone trace limit
is proved equal to the actual extended u² moment, including infinite values. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal Topology
namespace CXS6105f.DirichletCore
open C112.Hilbert

/-- Square root of min(u²,n²), an actual bounded spectral approximation. -/
def momentumCutoffMultiplier (n : ℕ) (x : ℝ) : ℂ := ((min |x| (n : ℝ) : ℝ) : ℂ)

lemma momentumCutoffMultiplier_continuous (n : ℕ) : Continuous (momentumCutoffMultiplier n) := by
  exact Complex.continuous_ofReal.comp (continuous_abs.min continuous_const)

lemma momentumCutoffMultiplier_norm (n : ℕ) (x : ℝ) :
    ‖momentumCutoffMultiplier n x‖ = min |x| (n : ℝ) := by
  simp only [momentumCutoffMultiplier, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (le_min (abs_nonneg x) (Nat.cast_nonneg n))

lemma momentumCutoffMultiplier_memLp (n : ℕ) :
    MemLp (momentumCutoffMultiplier n) ∞ HalflineGround.halfline := by
  apply memLp_top_of_bound (momentumCutoffMultiplier_continuous n).aestronglyMeasurable (n : ℝ)
  exact ae_of_all _ (fun x => by rw [momentumCutoffMultiplier_norm]; exact min_le_right _ _)

/-- The bounded momentum cutoff multiplier represented as a half-line L∞ class. -/
def momentumMultiplierLp (n : ℕ) : Lp ℂ ∞ HalflineGround.halfline :=
  (momentumCutoffMultiplier_memLp n).toLp (momentumCutoffMultiplier n)

/-- The genuine continuous linear multiplication operator, built with Hölder
L∞×L²→L²; no boundedness or realization premise is assumed. -/
def momentumCutoff (n : ℕ) : HL2 →L[ℂ] HL2 :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL HalflineGround.halfline ∞ 2 2) (momentumMultiplierLp n)

lemma momentumCutoff_ae (n : ℕ) (F : HL2) :
    ∀ᵐ x ∂HalflineGround.halfline,
      momentumCutoff n F x = momentumCutoffMultiplier n x * F x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (momentumMultiplierLp n) F
  have hm := MemLp.coeFn_toLp (momentumCutoffMultiplier_memLp n)
  filter_upwards [h, hm] with x hx hmx
  simpa only [momentumCutoff, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply', momentumMultiplierLp, hmx] using hx

lemma momentumCutoff_norm_squared (n : ℕ) (F : HL2) :
    ‖momentumCutoff n F‖ ^ 2 =
      ∫ x, (min |x| (n : ℝ)) ^ 2 * ‖F x‖ ^ 2 ∂HalflineGround.halfline := by
  rw [l2_norm_squared]
  apply integral_congr_ae
  filter_upwards [momentumCutoff_ae n F] with x hx
  rw [hx, norm_mul, mul_pow, momentumCutoffMultiplier_norm]

lemma momentumCutoff_integrable (n : ℕ) (F : HL2) :
    Integrable (fun x => (min |x| (n : ℝ)) ^ 2 * ‖F x‖ ^ 2) HalflineGround.halfline := by
  apply (l2_integrable_squared_norm (momentumCutoff n F)).congr
  filter_upwards [momentumCutoff_ae n F] with x hx
  rw [hx, norm_mul, mul_pow, momentumCutoffMultiplier_norm]

lemma momentumCutoff_pointwise_mono (F : HL2) (x : ℝ) :
    Monotone (fun n : ℕ => (min |x| (n : ℝ)) ^ 2 * ‖F x‖ ^ 2) := by
  intro m n hmn
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (sq_le_sq₀ (le_min (abs_nonneg x) (Nat.cast_nonneg m))
    (le_min (abs_nonneg x) (Nat.cast_nonneg n))).mpr
  exact min_le_min_left _ (Nat.cast_le.mpr hmn)

lemma momentumCutoff_monotone_norm (F : HL2) :
    Monotone (fun n => ‖momentumCutoff n F‖ ^ 2) := by
  intro m n hmn
  change ‖momentumCutoff m F‖ ^ 2 ≤ ‖momentumCutoff n F‖ ^ 2
  rw [momentumCutoff_norm_squared, momentumCutoff_norm_squared]
  apply integral_mono_ae (momentumCutoff_integrable m F) (momentumCutoff_integrable n F)
  exact ae_of_all _ (fun x => momentumCutoff_pointwise_mono F x hmn)

/-- Momentum multiplication cutoffs with nondecreasing squared norms. -/
def momentumResourceCutoffs : ResourceCutoffs (H := HL2) where
  cutoff := momentumCutoff
  monotone_norm := momentumCutoff_monotone_norm

lemma momentumCutoff_pointwise_tendsto (F : HL2) (x : ℝ) :
    Tendsto (fun n : ℕ => (min |x| (n : ℝ)) ^ 2 * ‖F x‖ ^ 2) atTop
      (𝓝 (x ^ 2 * ‖F x‖ ^ 2)) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, |x| ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop |x|)
  apply tendsto_const_nhds.congr'
  filter_upwards [hlarge] with n hn
  rw [min_eq_left hn, sq_abs]

/-- This equality identifies the operator cutoff trace with the literal source
E moment for every actual L² state, including an infinite E moment. -/
theorem momentumResourceTrace_rankOne (b : HilbertBasis ι ℂ HL2) (F : HL2) :
    positiveResourceTrace b momentumResourceCutoffs (rankOne ℂ F F) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2 * ‖F x‖ ^ 2) ∂HalflineGround.halfline := by
  rw [positiveResourceTrace_rankOne]
  apply iSup_eq_of_tendsto
  · intro m n hmn
    exact ENNReal.ofReal_le_ofReal (momentumCutoff_monotone_norm F hmn)
  · have hi : Tendsto (fun n : ℕ => ∫⁻ x,
        ENNReal.ofReal ((min |x| (n : ℝ)) ^ 2 * ‖F x‖ ^ 2) ∂HalflineGround.halfline) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ 2 * ‖F x‖ ^ 2) ∂HalflineGround.halfline)) := by
      apply lintegral_tendsto_of_tendsto_of_monotone
      · intro n
        exact (momentumCutoff_integrable n F).aemeasurable.ennreal_ofReal
      · exact ae_of_all _ (fun x m n hmn =>
          ENNReal.ofReal_le_ofReal (momentumCutoff_pointwise_mono F x hmn))
      · exact ae_of_all _ (fun x => (ENNReal.continuous_ofReal.tendsto _).comp
          (momentumCutoff_pointwise_tendsto F x))
    convert hi using 1
    ext n
    change ENNReal.ofReal (‖momentumCutoff n F‖ ^ 2) = _
    rw [momentumCutoff_norm_squared]
    exact ofReal_integral_eq_lintegral_ofReal (momentumCutoff_integrable n F)
      (ae_of_all _ (fun x => by positivity))

/-- On the unchanged Dirichlet graph, actual operator E trace equals the
proved finite physical momentum energy. No maximal-domain equality is needed. -/
theorem momentumResourceTrace_rankOne_graph (b : HilbertBasis ι ℂ HL2)
    {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    positiveResourceTrace b momentumResourceCutoffs (rankOne ℂ g.1 g.1) =
      ENNReal.ofReal (graphPhysicalE g) := by
  rw [momentumResourceTrace_rankOne]
  exact (ofReal_integral_eq_lintegral_ofReal (graph_resource_integrable hg).2.1
    (ae_of_all _ (fun x => by positivity))).symm

/-- Every source Gaussian's actual rank-one density has the source E trace. -/
theorem scaledGaussian_momentumResourceTrace (b : HilbertBasis ι ℂ HL2)
    {a : ℝ} (ha : 0 < a) :
    positiveResourceTrace b momentumResourceCutoffs
      (rankOne ℂ (gaussianGraphPointA a ha).1 (gaussianGraphPointA a ha).1) =
      ENNReal.ofReal (3 / (2 * a)) := by
  rw [momentumResourceTrace_rankOne_graph b (gaussianA_mem_dirichletGraph ha),
    gaussianGraphPointA_physicalE ha]

end CXS6105f.DirichletCore
