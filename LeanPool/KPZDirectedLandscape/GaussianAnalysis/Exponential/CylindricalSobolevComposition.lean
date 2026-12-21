/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.CylindricalSobolevCore
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.BoundedGradientTest
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Cylindrical sobolev composition -/

@[expose] public section

/-!
# Gaussian Sobolev composition

Finite-dimensional smooth approximation and the bounded-gradient chain rule;
pinned ZH-E6 §7.5, the derivative of the test preceding (17).
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff Convolution

namespace GaussianAnalysis.GaussianSobolev

/-- Smooth bounded-gradient composition in the cylindrical graph closure;
Z, pinned ZH-E6 §7.5, the smooth stage of the chain rule before (17). -/
theorem smooth_chain {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) {m : ℕ} (f : Fin m → Ω → ℝ) (D : Fin m → Ω → H)
    (hf : ∀ j, has_malliavin_derivative P W (f j) (D j))
    (g : (Fin m → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (B : ℝ≥0)
    (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) :
    has_malliavin_derivative P W (fun s => g (fun j => f j s))
      (fun s => ∑ j, (fderiv ℝ g (fun i => f i s) (Pi.single j 1)) • D j s) := by
  classical
  have := hW.2.1.isProbabilityMeasure
  have hLip : LipschitzWith B g := lipschitzWith_of_nnNorm_fderiv_le
    (hg.differentiable (by simp)) (fun x => by exact_mod_cast hB x)
  have hcoef (x : Fin m → ℝ) (j : Fin m) : ‖fderiv ℝ g x (Pi.single j 1)‖ ≤ B := by
    calc
      ‖fderiv ℝ g x (Pi.single j 1)‖ ≤ ‖fderiv ℝ g x‖ * ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by simpa only [Pi.norm_single, norm_one, mul_one] using hB x
  have hval {u : Ω → Fin m → ℝ} (hu : MemLp u 2 P) : MemLp (fun s => g (u s)) 2 P := by
    -- Smooth tests satisfy the same bounded-gradient moment estimate.
    exact bounded_gradient_test_memLp_two P u hu ⟨g, hg.of_le (by simp), B, hB⟩
  have hcm {u : Ω → Fin m → ℝ} (hu : MemLp u 2 P) (j : Fin m) :
      MemLp (fun s => fderiv ℝ g (u s) (Pi.single j 1)) ∞ P :=
    memLp_top_of_bound
      (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).comp_aestronglyMeasurable
        hu.aestronglyMeasurable)
      B (Eventually.of_forall fun s => hcoef (u s) j)
  have hder {u : Ω → Fin m → ℝ} (hu : MemLp u 2 P) {V : Fin m → Ω → H}
      (hV : ∀ j, MemLp (V j) 2 P) :
      MemLp (fun s => ∑ j, (fderiv ℝ g (u s) (Pi.single j 1)) • V j s) 2 P := by
    apply memLp_finsetSum Finset.univ
    intro j _
    exact (hcm hu j).smul (r := 2) (hV j)
  choose C hC hv hd using fun j => (hf j).2.2
  let F (s : Ω) := fun j => f j s
  let Fn (n : ℕ) (s : Ω) := fun j => (C j n).value W s
  have hF : MemLp F 2 P := MemLp.of_eval fun j => (hf j).1
  have hFn (n : ℕ) : MemLp (Fn n) 2 P := MemLp.of_eval fun j => (hC j n).1
  have hvv : Tendsto (fun n => eLpNorm (fun s => Fn n s - F s) 2 P) atTop (𝓝 0) :=
    tendsto_eLpNorm_two_pi (fun j n s => (C j n).value W s - f j s)
      (fun j n => (hC j n).1.aestronglyMeasurable.sub (hf j).1.aestronglyMeasurable) hv
  obtain ⟨ns, hns, hAE⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    hvv).exists_seq_tendsto_ae
  let Dn (n : ℕ) (s : Ω) := ∑ j,
    (fderiv ℝ g (Fn n s) (Pi.single j 1)) • (C j n).gradient W s
  let Dg (s : Ω) := ∑ j, (fderiv ℝ g (F s) (Pi.single j 1)) • D j s
  have hDn (n : ℕ) : MemLp (Dn n) 2 P := hder (hFn n) (fun j => (hC j n).2)
  have hDg : MemLp Dg 2 P := hder hF (fun j => (hf j).2.1)
  -- The smooth finite-coordinate chain rule applies to every core approximant.
  have hcore (n : ℕ) : has_malliavin_derivative P W (fun s => g (Fn n s)) (Dn n) :=
    has_derivative_smooth_cylinders P W hW.1 (fun j => C j n) g hg (hval (hFn n)) (hDn n)
  have hvc : Tendsto (fun n => eLpNorm (fun s => g (Fn (ns n) s) - g (F s)) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_le_mul _ _ B
      (fun n => (hval (hFn (ns n))).aestronglyMeasurable.sub (hval hF).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun s => hLip.norm_sub_le _ _)
      (hvv.comp hns.tendsto_atTop)
  -- Separate the varying coefficient from the varying derivative, then use dominated convergence.
  have hdcj (j : Fin m) : Tendsto (fun n => eLpNorm (fun s =>
      (fderiv ℝ g (Fn (ns n) s) (Pi.single j 1)) • (C j (ns n)).gradient W s -
        (fderiv ℝ g (F s) (Pi.single j 1)) • D j s) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_smul _ _ _ _ B
      (fun n => (hcm (hFn (ns n)) j).aestronglyMeasurable) (hcm hF j).aestronglyMeasurable
      (fun n => (hC j (ns n)).2) (hf j).2.1
      (fun n => Eventually.of_forall fun s => ⟨hcoef _ j, hcoef _ j⟩)
      _ ((hd j).comp hns.tendsto_atTop)
    filter_upwards [hAE] with s hs
    exact (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).tendsto (F s)).comp hs
  have hdc : Tendsto (fun n => eLpNorm (fun s => Dn (ns n) s - Dg s) 2 P) atTop (𝓝 0) := by
    simpa only [Dn, Dg, ← Finset.sum_sub_distrib] using tendsto_eLpNorm_two_sum _ hdcj
  exact closed_graph_provider P W hW (fun n s => g (Fn (ns n) s)) (fun n => Dn (ns n))
    (fun n => hcore (ns n)) (fun s => g (F s)) Dg (hval hF) hDg hvc hdc

/-- Smooth approximation of a bounded-gradient C¹ test, including convergence of its differential;
Z, pinned ZH-E6 §7.5, chain rule before (17). -/
theorem bounded_gradient_smoothing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℝ) (hg : ContDiff ℝ 1 g) (B : ℝ≥0) (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) :
    ∃ q : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (q n) ∧ ∀ x, ‖fderiv ℝ (q n) x‖ ≤ B) ∧
      (∀ n x, ‖q n x - g x‖ ≤ B * ((n : ℝ) + 1)⁻¹) ∧
      ∀ x, Tendsto (fun n => fderiv ℝ (q n) x) atTop (𝓝 (fderiv ℝ g x)) := by
  let μ : Measure E := Measure.addHaar
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let φ (n : ℕ) : ContDiffBump (0 : E) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let q (n : ℕ) := (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hφ (n : ℕ) : ContDiff ℝ ∞ ((φ n).normed μ) := (φ n).contDiff_normed
  have hq (n : ℕ) : ContDiff ℝ ∞ (q n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hφ n) hg.continuous.locallyIntegrable
  have hdiff (n : ℕ) (x : E) : fderiv ℝ (q n) x =
      ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ g) x := by
    have hF (x : E) : Integrable (fun t => (φ n).normed μ t * g (x - t)) μ := by
      have hc : Continuous (fun t => (φ n).normed μ t * g (x - t)) :=
        (φ n).continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id))
      exact hc.integrable_of_hasCompactSupport (φ n).hasCompactSupport_normed.mul_right
    have hFm (x : E) : AEStronglyMeasurable
        (fun t => (φ n).normed μ t • fderiv ℝ g (x - t)) μ := by
      have hc : Continuous (fun t => (φ n).normed μ t • fderiv ℝ g (x - t)) :=
        (φ n).continuous_normed.smul ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub
          continuous_id))
      exact hc.stronglyMeasurable.aestronglyMeasurable
    have hbound (t x : E) : ‖(φ n).normed μ t • fderiv ℝ g (x - t)‖ ≤ (φ n).normed μ t * B := by
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed (μ := μ) t)]
      exact mul_le_mul_of_nonneg_left (hB _) ((φ n).nonneg_normed (μ := μ) t)
    have hβ : Integrable (fun t => (φ n).normed μ t * B) μ :=
      (φ n).integrable_normed.mul_const B
    have ht := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := μ) (s := Set.univ)
      (F := fun x t => (φ n).normed μ t * g (x - t))
      (F' := fun x t => (φ n).normed μ t • fderiv ℝ g (x - t))
      (bound := fun t => (φ n).normed μ t * B)
      (by simp : Set.univ ∈ 𝓝 x) (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
      (hF x) (hFm x) (Eventually.of_forall fun t x _ => hbound t x) hβ
      (Eventually.of_forall fun t x _ => by
        have hx : HasFDerivAt (fun x => g (x - t)) (fderiv ℝ g (x - t)) x := by
          simpa only [id_eq, Function.comp_def, ContinuousLinearMap.comp_id] using
            (hg.differentiable one_ne_zero (x - t)).hasFDerivAt.comp x
              ((hasFDerivAt_id x).sub_const t)
        exact hx.const_mul ((φ n).normed μ t))
    exact ht.fderiv
  have hqn (n : ℕ) (x : E) : ‖fderiv ℝ (q n) x‖ ≤ B := by
    rw [hdiff]
    have hFm : Continuous (fun t => (φ n).normed μ t • fderiv ℝ g (x - t)) :=
      (φ n).continuous_normed.smul ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub
        continuous_id))
    have hi : Integrable (fun t => (φ n).normed μ t • fderiv ℝ g (x - t)) μ :=
      hFm.integrable_of_hasCompactSupport (φ n).hasCompactSupport_normed.smul_right
    have hb : ∀ t, ‖(φ n).normed μ t • fderiv ℝ g (x - t)‖ ≤ (φ n).normed μ t * B := by
      intro t
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed (μ := μ) t)]
      exact mul_le_mul_of_nonneg_left (hB _) ((φ n).nonneg_normed (μ := μ) t)
    change ‖∫ t, (φ n).normed μ t • fderiv ℝ g (x - t) ∂μ‖ ≤ _
    calc
      ‖∫ t, (φ n).normed μ t • fderiv ℝ g (x - t) ∂μ‖ ≤ ∫ t, ‖(φ n).normed μ t • fderiv ℝ g (x - t)‖
        ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t, (φ n).normed μ t * B ∂μ :=
        integral_mono hi.norm ((φ n).integrable_normed.mul_const B) hb
      _ = B := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hLip : LipschitzWith B g := lipschitzWith_of_nnNorm_fderiv_le
    (hg.differentiable one_ne_zero) (fun x => by exact_mod_cast hB x)
  refine ⟨q, fun n => ⟨hq n, hqn n⟩, ?_, ?_⟩
  · intro n x
    have ht := (φ n).dist_normed_convolution_le (μ := μ) hg.continuous.aestronglyMeasurable
      (fun y hy => (hLip.dist_le_mul y x).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le B.2))
    exact ht
  · intro x
    have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
      simpa only [φ, r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [hdiff] using (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := μ) ht (hg.continuous_fderiv one_ne_zero) x)

/-- Bounded-gradient C¹ composition, including tests with linear growth; pinned ZH-E6 §7.5,
derivative of T_L before (17). -/
theorem chain_provider {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) {m : ℕ} (f : Fin m → Ω → ℝ) (D : Fin m → Ω → H)
    (hf : ∀ j, has_malliavin_derivative P W (f j) (D j)) (test : BoundedGradientTest m) :
    has_malliavin_derivative P W (fun sample => test.val (fun j => f j sample))
      (fun sample => ∑ j, testPartial test j (fun i => f i sample) • D j sample) := by
  classical
  have := hW.2.1.isProbabilityMeasure
  obtain ⟨M, hM⟩ := test.property.2
  let B : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hB (x : Fin m → ℝ) : ‖fderiv ℝ test.val x‖ ≤ B := (hM x).trans (le_max_left _ _)
  obtain ⟨q, hq, hval, hqd⟩ := bounded_gradient_smoothing test.val test.property.1 B hB
  let F (s : Ω) := fun j => f j s
  let Dg (s : Ω) := ∑ j, fderiv ℝ test.val (F s) (Pi.single j 1) • D j s
  let Dn (n : ℕ) (s : Ω) := ∑ j, fderiv ℝ (q n) (F s) (Pi.single j 1) • D j s
  have hF : MemLp F 2 P := MemLp.of_eval fun j => (hf j).1
  have hc (k : (Fin m → ℝ) → ℝ) (hk : ∀ x, ‖fderiv ℝ k x‖ ≤ B)
      (x : Fin m → ℝ) (j : Fin m) : ‖fderiv ℝ k x (Pi.single j 1)‖ ≤ B := by
    calc
      ‖fderiv ℝ k x (Pi.single j 1)‖ ≤ ‖fderiv ℝ k x‖ * ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by simpa only [Pi.norm_single, norm_one, mul_one] using hk x
  have hcm (k : (Fin m → ℝ) → ℝ) (hk : ContDiff ℝ 1 k)
      (hkb : ∀ x, ‖fderiv ℝ k x‖ ≤ B) (j : Fin m) :
      MemLp (fun s => fderiv ℝ k (F s) (Pi.single j 1)) ∞ P :=
    memLp_top_of_bound (((hk.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp_aestronglyMeasurable hF.aestronglyMeasurable) B
      (Eventually.of_forall fun s => hc k hkb (F s) j)
  have hDg : MemLp Dg 2 P := by
    apply memLp_finsetSum Finset.univ
    intro j _
    exact (hcm test.val test.property.1 hB j).smul (r := 2) (hf j).2.1
  have hn (n : ℕ) : has_malliavin_derivative P W (fun s => q n (F s)) (Dn n) :=
    smooth_chain P W hW f D hf (q n) (hq n).1 B (hq n).2
  have htarget : MemLp (fun s => test.val (F s)) 2 P :=
    bounded_gradient_test_memLp_two P F hF test
  have hr (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hv : Tendsto (fun n => eLpNorm (fun s => q n (F s) - test.val (F s)) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun _ => (B : ℝ))
      (fun n => (hn n).1.aestronglyMeasurable.sub htarget.aestronglyMeasurable) (memLp_const _)
    · intro n
      exact Eventually.of_forall fun s => (hval n (F s)).trans
        ((mul_le_of_le_one_right B.2 (hr n)).trans_eq (Real.norm_of_nonneg B.2).symm)
    · apply Eventually.of_forall
      intro s
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hval n (F s))
      simpa only [mul_zero, one_div] using
        (tendsto_const_nhds (x := (B : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdj (j : Fin m) : Tendsto (fun n => eLpNorm (fun s =>
      (fderiv ℝ (q n) (F s) (Pi.single j 1) - fderiv ℝ test.val (F s) (Pi.single j 1)) • D j s) 2 P)
        atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => (2 * (B : ℝ)) * ‖D j s‖)
      (fun n => ((hcm (q n) ((hq n).1.of_le (by simp)) (hq n).2 j).aestronglyMeasurable.sub
        (hcm test.val test.property.1 hB j).aestronglyMeasurable).smul (hf
          j).2.1.aestronglyMeasurable)
      ((hf j).2.1.norm.const_mul _)
    · intro n
      apply Eventually.of_forall
      intro s
      change ‖(fderiv ℝ (q n) (F s) (Pi.single j 1) - fderiv ℝ test.val (F s) (Pi.single j 1)) • D j
        s‖ ≤ _
      rw [norm_smul]
      calc
        ‖fderiv ℝ (q n) (F s) (Pi.single j 1) - fderiv ℝ test.val (F s) (Pi.single j 1)‖ * ‖D j s‖ ≤
            (‖fderiv ℝ (q n) (F s) (Pi.single j 1)‖ + ‖fderiv ℝ test.val (F s) (Pi.single j 1)‖) *
              ‖D j s‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (2 * (B : ℝ)) * ‖D j s‖ := by
          gcongr
          linarith only [hc (q n) (hq n).2 (F s) j, hc test.val hB (F s) j]
        _ ≤ ‖(2 * (B : ℝ)) * ‖D j s‖‖ := le_abs_self _
    · apply Eventually.of_forall
      intro s
      have ht : Tendsto (fun n => fderiv ℝ (q n) (F s) (Pi.single j 1)) atTop
          (𝓝 (fderiv ℝ test.val (F s) (Pi.single j 1))) := by
        simpa only [id_eq, Function.comp_def] using
          ((continuous_id.clm_apply (continuous_const : Continuous
            (fun _ : (Fin m → ℝ) →L[ℝ] ℝ => (Pi.single j (1 : ℝ) : Fin m → ℝ)))).tendsto
              (fderiv ℝ test.val (F s))).comp (hqd (F s))
      change Tendsto (fun n => (fderiv ℝ (q n) (F s) (Pi.single j 1) -
        fderiv ℝ test.val (F s) (Pi.single j 1)) • D j s) atTop (𝓝 0)
      simpa only [sub_self, zero_smul] using
        (ht.sub (tendsto_const_nhds (x := fderiv ℝ test.val (F s) (Pi.single j 1)))).smul_const (D j
          s)
  have hd : Tendsto (fun n => eLpNorm (fun s => Dn n s - Dg s) 2 P) atTop (𝓝 0) := by
    simpa only [Dn, Dg, ← Finset.sum_sub_distrib, sub_smul] using tendsto_eLpNorm_two_sum _ hdj
  exact closed_graph_provider P W hW (fun n s => q n (F s)) Dn hn (fun s => test.val (F s)) Dg
    htarget hDg hv hd
/-- Scalar form of the bounded-gradient chain rule; Z, pinned ZH-E6 §7.5. -/
theorem scalar_chain {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f : Ω → ℝ) (D : Ω → H)
    (hf : has_malliavin_derivative P W f D) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hb : ∃ B : ℝ, ∀ x, ‖deriv g x‖ ≤ B) :
    has_malliavin_derivative P W (fun s => g (f s)) (fun s => deriv g (f s) • D s) := by
  let q (x : Fin 1 → ℝ) := g (x 0)
  have hq : ContDiff ℝ 1 q := hg.comp (contDiff_pi.mp contDiff_id 0)
  have hd (x : Fin 1 → ℝ) : fderiv ℝ q x =
      deriv g (x 0) • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) :=
    ((hg.differentiable one_ne_zero (x 0)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt).fderiv
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hqb : ∀ x, ‖fderiv ℝ q x‖ ≤ B := by
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ hB0
    intro v
    rw [hd]
    change ‖deriv g (x 0) * v 0‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hB _) (norm_le_pi_norm v 0) (norm_nonneg _) hB0
  let test : BoundedGradientTest 1 := ⟨q, hq, B, hqb⟩
  have ht := chain_provider P W hW (fun _ : Fin 1 => f) (fun _ => D) (fun _ => hf) test
  simpa only [test, q, testPartial, Fin.sum_univ_one, hd, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using ht


end GaussianAnalysis.GaussianSobolev
