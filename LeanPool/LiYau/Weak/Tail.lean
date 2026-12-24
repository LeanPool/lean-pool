/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Barrier

/-! # Removing the spatial cutoff in the comparison argument -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : LinkKernel X)
  {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)

omit [SecondCountableTopology X] [GeodesicSpace X] in
include hA hΛ hδ hLY in
lemma tail {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (o : X) :
    1 - (∫ y, G.p t o y * cutoff o R R y ∂G.μ) ≤
    Real.exp (5*A/δ*(Real.log (2*t)-Real.log t)+Λ*(2*t-t)/δ - R^2/(16*δ*t)) := by
  let D := 5*A/δ*(Real.log (2*t)-Real.log t)+Λ*(2*t-t)/δ
  let E := Real.exp (D - R^2/(16*δ*t))
  have ht' : 0 < 2*t := by positivity
  have hi := G.test_int (cutoff_continuous (o := o) hR) (hasCompactSupport_cutoff hR hR) ht o
  have hh := integral_mono ((G.integrable _ ht o).sub hi)
    ((G.integrable _ ht' o).mul_const E) (fun y => by
      dsimp only [Pi.sub_apply]
      by_cases hy : y ∈ ball o R
      · rw [cutoff_one hy,mul_one,sub_self]
        exact mul_nonneg (G.pos _ ht' o y).le (Real.exp_pos _).le
      have hd : R ≤ dist o y := by simpa [mem_ball,dist_comm] using hy
      refine (sub_le_self _ (mul_nonneg (G.pos _ ht o y).le (cutoff_mem hR y).1)).trans ?_
      refine (G.toEntropyKernel.time_gauss hA hΛ hδ hLY ht (show t ≤ 2*t by linarith) o y).trans ?_
      apply mul_le_mul_of_nonneg_left _ (G.pos _ ht' o y).le
      apply Real.exp_le_exp.mpr
      rw [show dist o y ^ 2 / (8*δ) * (1/t - 1/(2*t)) = dist o y ^ 2/(16*δ*t) by field_simp; ring]
      unfold D
      gcongr)
  rw [integral_sub' (G.integrable _ ht o) hi,integral_mul_const,
    (G.toGradientKernel.moment hA hΛ hδ hLY ht o).1,
    (G.toGradientKernel.moment hA hΛ hδ hLY ht' o).1,one_mul] at hh
  exact hh

omit [SecondCountableTopology X] [GeodesicSpace X] in
lemma cutoff_limit {f : X → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    {t : ℝ} (ht : 0 < t) (o : X) {R : ℕ → ℝ} (hr : ∀ n, 0 < R n)
    (hl : Tendsto R atTop atTop) {b : ℝ}
    (hb : Tendsto (fun n => ∫ y, G.p t o y * (cutoff o (R n) (R n) y * f y) ∂G.μ)
       atTop (𝓝 b)) :
    (∫⁻ y, ENNReal.ofReal (G.p t o y) * ENNReal.ofReal (f y) ∂G.μ) = ENNReal.ofReal b := by
  let g := fun n y => ENNReal.ofReal (G.p t o y * (cutoff o (R n) (R n) y * f y))
  have hg : Tendsto (fun n => ∫⁻ y, g n y ∂G.μ) atTop (𝓝 (ENNReal.ofReal b)) := by
    refine (ENNReal.tendsto_ofReal hb).congr' (Eventually.of_forall fun n => ?_)
    exact ofReal_integral_eq_lintegral_ofReal
      (G.test_int ((cutoff_continuous (hr n)).mul hf)
        (hasCompactSupport_cutoff (hr n) (hr n)).mul_right ht o)
      (Eventually.of_forall fun y => mul_nonneg (G.pos _ ht o y).le
        (mul_nonneg (cutoff_mem (hr n) y).1 (hn y)))
  apply le_antisymm
  · rw [← hg.liminf_eq]
    refine le_trans (lintegral_mono fun y => ?_) (lintegral_liminf_le (f := g) (fun n =>
      ENNReal.measurable_ofReal.comp ((G.p_cont ht o).mul
        ((cutoff_continuous (hr n)).mul hf)).measurable))
    apply le_of_eq
    symm
    apply Tendsto.liminf_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop (dist y o))] with n hn'
    simp [g,cutoff_one (mem_ball.mpr hn'),ENNReal.ofReal_mul (G.pos _ ht o y).le]
  · refine le_of_tendsto' hg fun n => lintegral_mono fun y => ?_
    unfold g
    rw [ENNReal.ofReal_mul (G.pos _ ht o y).le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (hn y) (cutoff_mem (hr n) y).2)) _

variable {W : SolClass.WeakSolData G.S} {u : ℝ → X → ℝ} {T r0 C : ℝ}

omit [GeodesicSpace X] in
include hA hΛ hδ hLY in
lemma trunc_error_of_approx (hu : SolClass.WeakSolData.Approx G.S T u) (hphi : G.S.PHI r0 C)
  (hr0 : 0 < r0)
    {t R M : ℝ} (ht : 0 < t) (htT : t < T) (o : X) (hR : 0 < R) (hM : 0 < M)
    (hbig : 2 * (Real.sqrt Λ * t + 2 * Real.sqrt (A * t)) ≤ R)
    (hw : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Icc 0 t ×ˢ univ))
    (hb : ∀ s ∈ Icc 0 t, ∀ z ∈ closedBall o (4*R), |u s z| ≤ M/2) :
    |(∫ y, G.p t o y * (cutoff o R R y * u 0 y) ∂G.μ) - u t o| ≤
    M * Real.exp (5*A/δ*(Real.log (2*t)-Real.log t)+Λ*(2*t-t)/δ - R^2/(16*δ*t)) := by
  let χ := cutoff o R R
  have hc : Continuous (u 0) := hw.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨le_rfl,ht.le⟩,mem_univ z⟩)
  have hc' : Continuous χ := cutoff_continuous hR
  have hs : HasCompactSupport χ := hasCompactSupport_cutoff hR hR
  have hh (a : ℝ) (ha : |a| = 1) :
      M * (∫ y, G.p t o y * χ y ∂G.μ) +
      a * (∫ y, G.p t o y * (χ y * u 0 y) ∂G.μ) ≤ M+a*u t o := by
    have h := G.barrier_of_approx hA hΛ hδ hLY hu hphi hr0 ht htT o hR hM hbig a
      (continuousOn_const.add (continuousOn_const.mul hw))
      (fun s h z hz => by rw [abs_mul,ha,one_mul]; exact hb s h z hz)
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((G.test_int hc' hs ht o).const_mul M)
      ((G.test_int (f := fun y => χ y * u 0 y) (hc'.mul hc) hs.mul_right ht o).const_mul a)]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))) h
    unfold χ
    ring
  have h := mul_le_mul_of_nonneg_left (G.tail hA hΛ hδ hLY ht hR o) hM.le
  unfold χ at hh
  rw [abs_le]
  constructor <;> linarith [hh 1 (by simp),hh (-1) (by simp)]

omit [GeodesicSpace X] in
include hA hΛ hδ hLY in
lemma trunc_error (hu : W.LocalVersion T u) (hphi : G.S.PHI r0 C) (hr0 : 0 < r0)
    {t R M : ℝ} (ht : 0 < t) (htT : t < T) (o : X) (hR : 0 < R) (hM : 0 < M)
    (hbig : 2 * (Real.sqrt Λ * t + 2 * Real.sqrt (A * t)) ≤ R)
    (hw : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Icc 0 t ×ˢ univ))
    (hb : ∀ s ∈ Icc 0 t, ∀ z ∈ closedBall o (4*R), |u s z| ≤ M/2) :
    |(∫ y, G.p t o y * (cutoff o R R y * u 0 y) ∂G.μ) - u t o| ≤
    M * Real.exp (5*A/δ*(Real.log (2*t)-Real.log t)+Λ*(2*t-t)/δ - R^2/(16*δ*t)) := by
  exact G.trunc_error_of_approx hA hΛ hδ hLY hu.approx hphi hr0 ht htT o hR hM hbig hw hb

end LinkKernel

end LiYau
