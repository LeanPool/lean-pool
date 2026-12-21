/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.RevCut
public import LeanPool.LiYau.ThmC

/-! # Large spatial cutoffs under Li–Yau with bounds independent of radius

Use the time interval [1,2] at every large radius. The first moment controls
the uniform error while smoothing bounds the gradient of the average.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal Interval

namespace LiYau.CutKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CutKernel X)
  {A Λ δ : ℝ}

omit [SecondCountableTopology X] [GeodesicSpace X] in
theorem lip_error (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x : X) {ψ : X → ℝ} {k : NNReal} (hψ : LipschitzWith k ψ)
    {M : ℝ} (b : ∀ y, |ψ y| ≤ M) :
    |(∫ y, G.p t x y * ψ y ∂G.μ) - ψ x| ≤ k * (Real.sqrt Λ * t + 2 * Real.sqrt (A*t)) := by
  obtain ⟨c,i,m⟩ := G.toGradientKernel.moment hA hΛ hδ L ht x
  have I := G.integrable t ht x
  have J : Integrable (fun y => G.p t x y * ψ y) G.μ :=
    I.mul_bdd hψ.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact b y)
  have E : ψ x = ∫ y, G.p t x y * ψ x ∂G.μ := by rw [integral_mul_const,c,one_mul]
  rw [E,← integral_sub J (I.mul_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left m k.coe_nonneg)
  rw [← integral_const_mul]
  refine integral_mono (J.sub (I.mul_const _)).norm (i.const_mul _) ?_
  intro y
  simp only [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos (G.pos t ht x y)]
  have l := hψ.dist_le_mul y x
  rw [Real.dist_eq,dist_comm y x] at l
  exact (mul_le_mul_of_nonneg_left l (G.pos t ht x y).le).trans_eq (by ring)

omit [GeodesicSpace X] in
theorem large_cut (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : G.LY A Λ δ)
    (z : X) {r : ℝ} (hr : 0 < r)
    (b : 16 * (Real.sqrt Λ * 2 + 2 * Real.sqrt (A * 2)) ≤ r) :
    ∃ χ : X → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ ball z (r/2), χ x = 1) ∧ HasCompactSupport χ ∧
      G.Lb χ (G.aΘ * (2 * 1 / 1) + G.bΘ * (Λ + A)) ∧
      ∀ᵐ x ∂G.μ, G.Γ χ x ≤ G.aΘ ^ 2 * (Λ + A) := by
  set ψ := plateau z r with hψ
  have hψc : Continuous ψ := plateau_continuous hr
  have hψm : Measurable ψ := hψc.measurable
  have hψcs : HasCompactSupport ψ := plateau_hasCompactSupport hr
  have hψb : ∀ y, |ψ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (plateau_range hr y).1]; exact (plateau_range hr y).2
  let s : ℝ := 1
  have hs0 : 0 < s := one_pos
  -- the averaged function
  set χf : X → ℝ := fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p v x y * ψ y ∂G.μ with hχf
  have hcl := G.toTKernel.P_clamp_continuous hs0 hψm hψb hψcs
  have hEq : ∀ x, χf x = 1 / s * ∫ v in s..(2 * s), ∫ y, G.p (max s v) x y * ψ y ∂G.μ := by
    intro x
    rw [hχf]; simp only
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    simp only [max_eq_right hv.1]
  have hχc : Continuous χf := by
    have : χf = fun x => 1 / s * ∫ v in s..(2 * s), ∫ y, G.p (max s v) x y * ψ y ∂G.μ :=
      funext hEq
    rw [this]
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcl s (2 * s))
  -- `‖χ₀ - ψ‖_∞ ≤ 1/4`
  have hclose : ∀ x, |χf x - ψ x| ≤ 1 / 4 := by
    intro x
    have hvc : Continuous fun v => ∫ y, G.p (max s v) x y * ψ y ∂G.μ :=
      hcl.comp (continuous_const.prodMk continuous_id)
    have e1 : χf x - ψ x =
        1 / s * ∫ v in s..(2 * s), (∫ y, G.p (max s v) x y * ψ y ∂G.μ - ψ x) := by
      rw [hEq, intervalIntegral.integral_sub (hvc.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    have hpt : ∀ v ∈ Ι s (2 * s), ‖∫ y, G.p (max s v) x y * ψ y ∂G.μ - ψ x‖ ≤ 1 / 4 := by
      intro v hv
      rw [uIoc_of_le (by linarith)] at hv
      have hv0 : 0 < v := hs0.trans hv.1
      rw [max_eq_right hv.1.le, Real.norm_eq_abs]
      have H := G.lip_error hA hΛ hδ L hv0 x (plateau_lipschitz (z := z) hr) hψb
      rw [Real.coe_toNNReal _ (by positivity)] at H
      have hv2 : v ≤ 2 := by simpa [s] using hv.2
      refine H.trans (le_trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hv2 (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv2 hA.le))
            (by norm_num))) (by positivity : 0 ≤ 4 / r)) ?_)
      rw [div_mul_eq_mul_div,div_le_iff₀ hr]
      linarith
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * s - s)] at hb
    calc 1 / s * |∫ v in s..(2 * s), (∫ y, G.p (max s v) x y * ψ y ∂G.μ - ψ x)|
        ≤ 1 / s * (1 / 4 * (2 * s - s)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 / 4 := by field_simp; ring
  -- the cutoff
  set χ : X → ℝ := fun x => G.Θ (χf x) with hχ
  have hzero : ∀ x, 3 * r / 4 ≤ dist x z → χ x = 0 := fun x hx => by
    have h1 := (abs_le.1 (hclose x)).2
    have h0 : ψ x = 0 := plateau_zero hr hx
    rw [h0] at h1
    exact G.Θ_zero _ (by linarith)
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall z (3 * r / 4)) fun x hx => by
      rw [mem_closedBall, not_le] at hx; exact hzero x hx.le
  have hone : ∀ x ∈ ball z (r / 2), χ x = 1 := fun x hx => by
    have h1 := (abs_le.1 (hclose x)).1
    have h0 : ψ x = 1 := plateau_one hr hx
    rw [h0] at h1
    exact G.Θ_one _ (by linarith)
  -- the Laplacian bound
  have hL1 := G.lap_avg ψ hψc hψcs 1 hψb s hs0
  have hΓv : ∀ v ∈ Icc s (2*s), ∀ᵐ x ∂G.μ,
      G.Γ (fun x => ∫ y, G.p v x y * ψ y ∂G.μ) x ≤ Λ + A := by
    intro v hv
    have hv0 := hs0.trans_le hv.1
    filter_upwards [G.toTKernel.smoothing hA hΛ hδ L hv0 hψm hψb hψcs] with x hx
    rw [mul_one] at hx
    have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rw [Real.sq_sqrt (G.Γ_nonneg _ _),Real.sq_sqrt (by positivity)] at e
    exact e.trans (add_le_add le_rfl (div_le_self hA.le hv.1))
  have g := G.grad_avg ψ hψc hψcs 1 hψb s hs0 _ hΓv
  exact ⟨χ,G.Θ_cont.comp hχc,fun x => G.Θ_range _,hone,hcs,
    G.lap_comp χf _ _ hL1 g hcs,G.Γ_comp χf _ _ hL1 g⟩

end LiYau.CutKernel
