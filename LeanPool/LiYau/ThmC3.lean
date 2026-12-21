/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ThmC
public import LeanPool.LiYau.RevVol

/-!
# Theorem C: (iv) ⇒ (iii), the weak Bakry–Émery part

From a Gaussian gradient bound on the kernel,
`√Γ_z(p_t(·,y))(z) ≤ C/(√t V(y,√t)) e^{-d(z,y)²/(Ct)}` for `0 < t ≤ R₀²`,
and local doubling `V(x,2r) ≤ C_D V(x,r)` (`r ≤ R₀`), one gets
`‖√Γ(P_t g)‖_∞ ≤ K ‖g‖_∞/√t`, by Lemma `kernel-gradient`(c) and summation over annuli
(`gauss_vol`), as in [CJKS20, Proposition 4.2].

The gradient bound is assumed for the jointly measurable version `G_t(z,y)` in the order
`a.e. z, a.e. y` (the order needed by `grad_rep`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

omit [GeodesicSpace X] in
/-- **(iv) ⇒ (iii), weak Bakry–Émery**, with `K` depending only on `c` and `C_G`.
For `0 < t ≤ R₀²`, the estimate is `√Γ(P_t g) ≤ K/√t · ‖g‖_∞` almost everywhere. -/
theorem iv_to_wBE_cost
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {c CG : ℝ} (hc : 1 ≤ c) (hCG : 0 < CG) :
    ∀ R0 : ℝ, 0 < R0 →
    (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
    (∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ,
      G.Gk t z y ≤ CG / (Real.sqrt t * G.V y (Real.sqrt t)) *
        Real.exp (-(dist z y ^ 2 / (CG * t)))) →
    ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g →
      ∀ M : ℝ, (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        CG * (annulusCost c CG).toReal / Real.sqrt t * M := by
  let K0 := annulusCost c CG
  obtain ⟨hK0, hgv0⟩ := gauss_vol_cost G.μ hgeo hc hCG
  intro R0 hR0 hD hGLY
  have hgv := hgv0 R0 hD
  intro t ht htR g hgm M hM hgc
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  have hG := hGLY t ht htR
  have hnn := G.Gk_nonneg ht
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have hsR : s ≤ R0 := by
    rw [hsdef, ← Real.sqrt_sq hR0.le]; exact Real.sqrt_le_sqrt htR
  -- a lower bound for `V(y,s)` on the support of `g`
  have hmin : ∃ m > 0, ∀ y ∈ tsupport g, m ≤ G.V y s := by
    obtain ⟨T, hT⟩ := hgc.elim_finite_subcover (fun y0 : X => ball y0 (s / 2))
      (fun _ => isOpen_ball) (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (half_pos hs)⟩)
    by_cases hTe : T.Nonempty
    · obtain ⟨y1, -, hy1⟩ := T.exists_min_image (fun y0 => G.V y0 (s / 2)) hTe
      refine ⟨G.V y1 (s / 2), G.V_pos y1 (half_pos hs), fun y hy => ?_⟩
      obtain ⟨y0, hy0T, hyy0⟩ := mem_iUnion₂.1 (hT hy)
      refine (hy1 y0 hy0T).trans ?_
      refine ENNReal.toReal_mono (G.measure_ball_lt_top y s).ne (measure_mono ?_)
      intro w hw
      rw [mem_ball] at hw hyy0 ⊢
      calc dist w y ≤ dist w y0 + dist y0 y := dist_triangle _ _ _
        _ < s / 2 + s / 2 := by rw [dist_comm y0 y]; linarith
        _ = s := by ring
    · refine ⟨1, one_pos, fun y hy => ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      have := hT hy
      simp [hTe] at this
  obtain ⟨m, hm, hmV⟩ := hmin
  have hexp : ∀ z y : X, -(dist z y ^ 2 / (CG * t)) = -((dist z y / s) ^ 2 / CG) := by
    intro z y
    rw [div_pow, hs2]
    ring
  refine SolClass.ae_of_balls G.μ one_pos fun o => ?_
  set F : X → ℝ := fun y => M * (CG / (s * m)) * (tsupport g).indicator (fun _ => (1 : ℝ)) y
    with hF
  have hFi : Integrable F G.μ :=
    ((integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr
      (integrableOn_const hgc.measure_lt_top.ne)).const_mul _
  have hdom : ∀ᵐ z ∂G.μ.restrict (ball o 1), ∀ᵐ y ∂G.μ, |g y| * G.Gk t z y ≤ F y := by
    filter_upwards [ae_restrict_of_ae hG] with z hz
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
    filter_upwards [hz] with y hy
    change |g y| * G.Gk t z y ≤ M * (CG / (s * m)) * (tsupport g).indicator (fun _ => (1 : ℝ)) y
    by_cases hyK : y ∈ tsupport g
    · rw [Set.indicator_of_mem hyK, mul_one]
      have hVy : 0 < G.V y s := G.V_pos y hs
      have hB0 : 0 ≤ CG / (s * G.V y s) * Real.exp (-(dist z y ^ 2 / (CG * t))) := by positivity
      have hB1 : CG / (s * G.V y s) * Real.exp (-(dist z y ^ 2 / (CG * t))) ≤ CG / (s * m) := by
        have e1 : Real.exp (-(dist z y ^ 2 / (CG * t))) ≤ 1 := by
          rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
          have : 0 ≤ dist z y ^ 2 / (CG * t) := by positivity
          linarith
        have e2 : CG / (s * G.V y s) ≤ CG / (s * m) :=
          div_le_div_of_nonneg_left hCG.le (by positivity)
            (mul_le_mul_of_nonneg_left (hmV y hyK) hs.le)
        calc CG / (s * G.V y s) * Real.exp (-(dist z y ^ 2 / (CG * t)))
            ≤ CG / (s * G.V y s) * 1 :=
              mul_le_mul_of_nonneg_left e1 (by positivity)
          _ ≤ CG / (s * m) := by rw [mul_one]; exact e2
      calc |g y| * G.Gk t z y
          ≤ |g y| * (CG / (s * G.V y s) * Real.exp (-(dist z y ^ 2 / (CG * t)))) :=
            mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ ≤ M * (CG / (s * m)) := mul_le_mul (hM y) hB1 hB0 hM0
    · rw [image_eq_zero_of_notMem_tsupport hyK, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hM0 (by positivity))
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hrep := (G.grad_rep t ht g hgm ⟨M, hM⟩ (ball o 1) isOpen_ball isBounded_ball F hFi
    hdom).2
  filter_upwards [hrep, ae_restrict_of_ae hG, ae_restrict_of_ae hnn] with z hz hzG hzn
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  have hGm : Measurable fun y => G.Gk t z y :=
    (G.Gk_meas t ht).comp (measurable_const.prodMk measurable_id)
  have hBz0 : G.μ (ball z s) ≠ 0 := (measure_ball_pos G.μ z hs).ne'
  have hBzt : G.μ (ball z s) ≠ ⊤ := (G.measure_ball_lt_top z s).ne
  -- pointwise bound in `ℝ≥0∞`
  have hpt : ∀ᵐ y ∂G.μ, ENNReal.ofReal (|g y| * G.Gk t z y) ≤
      ENNReal.ofReal (M * CG / s) *
        (ENNReal.ofReal (Real.exp (-((dist z y / s) ^ 2 / CG))) *
          (G.μ (ball z s) / G.μ (ball y s))) * (G.μ (ball z s))⁻¹ := by
    filter_upwards [hzG, hzn] with y h1 h2
    have hBy0 : G.μ (ball y s) ≠ 0 := (measure_ball_pos G.μ y hs).ne'
    have hByt : G.μ (ball y s) ≠ ⊤ := (G.measure_ball_lt_top y s).ne
    have hVy : 0 < G.V y s := G.V_pos y hs
    have hreal : |g y| * G.Gk t z y ≤
        M * CG / s * Real.exp (-((dist z y / s) ^ 2 / CG)) * (1 / G.V y s) := by
      rw [← hexp z y]
      calc |g y| * G.Gk t z y
          ≤ M * (CG / (s * G.V y s) * Real.exp (-(dist z y ^ 2 / (CG * t)))) :=
            mul_le_mul (hM y) h1 h2 hM0
        _ = M * CG / s * Real.exp (-(dist z y ^ 2 / (CG * t))) * (1 / G.V y s) := by
            field_simp
    have hinv : ENNReal.ofReal (1 / G.V y s) = (G.μ (ball y s))⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hVy]
      unfold HeatKernelSpace.V
      rw [ENNReal.ofReal_toReal hByt]
    have hrw : (G.μ (ball z s) / G.μ (ball y s)) * (G.μ (ball z s))⁻¹ = (G.μ (ball y s))⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (G.μ (ball z s)), mul_assoc,
        ENNReal.mul_inv_cancel hBz0 hBzt, mul_one]
    calc ENNReal.ofReal (|g y| * G.Gk t z y)
        ≤ ENNReal.ofReal (M * CG / s * Real.exp (-((dist z y / s) ^ 2 / CG)) *
            (1 / G.V y s)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (M * CG / s) * ENNReal.ofReal (Real.exp (-((dist z y / s) ^ 2 / CG))) *
            (G.μ (ball y s))⁻¹ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hinv]
      _ = _ := by rw [← hrw]; ring
  have hlin : ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ ≤
      ENNReal.ofReal (M * CG / s) * K0 := by
    calc ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ
        ≤ ∫⁻ y, ENNReal.ofReal (M * CG / s) *
            (ENNReal.ofReal (Real.exp (-((dist z y / s) ^ 2 / CG))) *
              (G.μ (ball z s) / G.μ (ball y s))) * (G.μ (ball z s))⁻¹ ∂G.μ :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (M * CG / s) *
            (∫⁻ y, ENNReal.ofReal (Real.exp (-((dist z y / s) ^ 2 / CG))) *
              (G.μ (ball z s) / G.μ (ball y s)) ∂G.μ) * (G.μ (ball z s))⁻¹ := by
          rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hBz0),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (M * CG / s) * (K0 * G.μ (ball z s)) * (G.μ (ball z s))⁻¹ := by
          gcongr
          exact hgv z s hs hsR
      _ = ENNReal.ofReal (M * CG / s) * K0 := by
          rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hBz0 hBzt, mul_one]
  have hfm : AEStronglyMeasurable (fun y => |g y| * G.Gk t z y) G.μ :=
    (hgm.abs.mul hGm).aestronglyMeasurable
  have hf0 : 0 ≤ᵐ[G.μ] fun y => |g y| * G.Gk t z y := by
    filter_upwards [hzn] with y hy
    exact mul_nonneg (abs_nonneg _) hy
  calc Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z)
      ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ := hz
    _ = (∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae hf0 hfm
    _ ≤ (ENNReal.ofReal (M * CG / s) * K0).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK0) hlin
    _ = M * CG / s * K0.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ = CG * K0.toReal / s * M := by ring

omit [GeodesicSpace X] in
/-- **(iv) ⇒ (iii), weak Bakry–Émery**, with `K` depending only on `c` and `C_G`.
For `0 < t ≤ R₀²`, the estimate is `√Γ(P_t g) ≤ K/√t · ‖g‖_∞` almost everywhere. -/
theorem iv_to_wBE_unif
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {c CG : ℝ} (hc : 1 ≤ c) (hCG : 0 < CG) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R0 : ℝ, 0 < R0 →
    (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
    (∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ,
      G.Gk t z y ≤ CG / (Real.sqrt t * G.V y (Real.sqrt t)) *
        Real.exp (-(dist z y ^ 2 / (CG * t)))) →
    ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g →
      ∀ M : ℝ, (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        K / Real.sqrt t * M :=
  ⟨CG * (annulusCost c CG).toReal, by positivity, G.iv_to_wBE_cost hgeo hc hCG⟩

omit [GeodesicSpace X] in
/-- **(iv) ⇒ (iii), weak Bakry–Émery**: `√Γ(P_t g) ≤ K/√t · ‖g‖_∞` a.e. for `0 < t ≤ R₀²`. -/
theorem iv_to_wBE
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c CG : ℝ} (hR0 : 0 < R0) (hc : 1 ≤ c) (hCG : 0 < CG)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hGLY : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ,
      G.Gk t z y ≤ CG / (Real.sqrt t * G.V y (Real.sqrt t)) *
        Real.exp (-(dist z y ^ 2 / (CG * t)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g →
      ∀ M : ℝ, (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        K / Real.sqrt t * M := by
  obtain ⟨K, hK, h⟩ := G.iv_to_wBE_unif hgeo hc hCG
  exact ⟨K, hK, h R0 hR0 hD hGLY⟩

end TKernel

end LiYau
