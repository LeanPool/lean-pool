/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoissonLocal
public import LeanPool.LiYau.Hub

/-!
# Linking the kernel and the solution class; the vanishing of `P_εF` (paper, Section 6.4,
  `sec:rev-iii`)

`LinkKernel` extends `PEKernel` by a `SolClass` `S` on the same `μ`, `Γ`, with:
* `Poisson_*`: weak solutions of `Lf = g` on `U` are Borel, restrict to open subsets, satisfy
  the product rule with cutoffs (Step 1 of Proposition `smoothing-poisson`), and lie in
  `𝓕_loc(U)` (finite energy on compact subsets);
* `LDom_P`: `P_ε` commutes with `L`; `approx`: `√Γ(P_εg) → √Γ(g)` a.e. along a sequence
  (`P_εg → g` in `𝓕` for `g ∈ Dom(L)`);
* `heat_sol`: `(s,y) ↦ P_s|F|(y)` is a regular solution for `F ∈ L²`;
* `dg_L2`: the Davies–Gaffney estimate in `L²` form [Sturm95, Theorem 1.8];
* `local_PHI`: (VD) and (P) up to `R₀` give (PHI) up to `c'R₀`
  [HSC01, Theorem 2.7], [Sturm96, Theorem 3.5] (Lemma `local-PHI`(a)).

Proved here: `F_vanish`, the claim (F-vanishes) in Step 3 of Proposition `smoothing-poisson`:
if `F ∈ L²` vanishes on `B(o,ρ/2)`, then `sup_{B(o,ρ/4)} |P_εF| → 0` as `ε ↓ 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- The `(2,2)`-Poincaré inequality `(P_{R₀})` with constant `C_P`. -/
def PoincR0 {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (Γ : (X → ℝ) → X → ℝ) (Floc : Set X → (X → ℝ) → Prop) (R0 CP : ℝ) : Prop :=
  ∀ (o : X) (r : ℝ), 0 < r → r ≤ R0 → ∀ W : Set X, IsOpen W → closure (ball o r) ⊆ W →
    ∀ f : X → ℝ, Floc W f → Measurable f → IntegrableOn f (ball o r) μ →
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (CP * r ^ 2) *
        ∫⁻ x in ball o r, ENNReal.ofReal (Real.sqrt (Γ f x)) ^ (2 : ℝ) ∂μ

/-- `PEKernel` and `SolClass` on the same space. -/
structure LinkKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends PEKernel X where
  /-- The class of (weak, regular) solutions, on the same measure and energy density. -/
  S : SolClass X
  S_μ : S.μ = μ
  S_Γ : S.Γ = Γ
  Poisson_meas : ∀ U f g, S.Poisson U f g → Measurable f ∧ Measurable g
  Poisson_mono : ∀ U V f g, S.Poisson U f g → IsOpen V → V ⊆ U → S.Poisson V f g
  Poisson_product : ∀ U f g, S.Poisson U f g → IsOpen U → ∀ χ h : X → ℝ, LDom χ h →
    Continuous χ → HasCompactSupport χ → tsupport χ ⊆ U →
    LDom (fun x => χ x * f x) (fun x => χ x * g x + f x * h x + 2 * Γb χ f x)
  Poisson_energy : ∀ U f g, S.Poisson U f g → IsOpen U → ∀ K : Set X, IsCompact K → K ⊆ U →
    ∫⁻ x in K, ENNReal.ofReal (Γ f x) ∂μ < ⊤
  LDom_P : ∀ g k, LDom g k → ∀ ε > 0,
    LDom (fun x => ∫ y, p ε x y * g y ∂μ) (fun x => ∫ y, p ε x y * k y ∂μ)
  approx : ∀ g k, LDom g k → ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᵐ x ∂μ, Tendsto (fun n => Γ (fun x => ∫ y, p (ε n) x y * g y ∂μ) x) atTop (𝓝 (Γ g x))
  heat_sol : ∀ F : X → ℝ, Measurable F → ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ < ⊤ →
    ∀ K : Set (ℝ × X), (∀ q ∈ K, 0 < q.1) →
    ∃ vt, S.Sol K (fun s y => ∫ z, p s y z * |F z| ∂μ) vt
  dg_L2 : ∀ F : X → ℝ, Measurable F → ∀ A E : Set X, MeasurableSet A →
    (∀ᵐ z ∂μ, z ∉ E → F z = 0) → ∀ D ≥ 0, (∀ x ∈ A, ∀ z ∈ E, D ≤ dist x z) → ∀ t > 0,
    ∫⁻ x in A, ENNReal.ofReal ((∫ z, p t x z * |F z| ∂μ) ^ 2) ∂μ ≤
      ENNReal.ofReal (Real.exp (-D ^ 2 / (2 * t))) * ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ
  /-- The kernel sections are regular solutions (Lemma `kernel-L2`, Definition
  `regular-solution`). -/
  kernel_sol : ∀ x : X, ∀ K : Set (ℝ × X), (∀ q ∈ K, 0 < q.1) →
    S.Sol K (fun s y => p s x y) (fun s y => p' s x y)
  /-- `log p_t(x,·) ∈ 𝓕_loc(X)` (Lemma `kernel-L2`, chain rule). -/
  logp_Floc : ∀ t > 0, ∀ x : X, Floc univ (fun y => Real.log (p t x y))
  /-- Lemma `local-PHI`(a) [HSC01, Theorem 2.7], [Sturm96, Theorem 3.5]: the constants `c'`,
  `C_PH` depend only on the doubling and Poincaré constants, not on the scale `R₀`. -/
  local_PHI : ∀ c CP : ℝ, 1 ≤ c → ∃ c' CPH : ℝ, 0 < c' ∧ 1 ≤ CPH ∧ ∀ R0 : ℝ, 0 < R0 →
    (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r)) →
    PoincR0 μ Γ Floc R0 CP → S.PHI (c' * R0) CPH

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : LinkKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- The field `local_PHI` at a fixed scale `R₀`. -/
theorem local_PHI_at (R0 c CP : ℝ) (hR0 : 0 < R0) (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hP : PoincR0 G.μ G.Γ G.Floc R0 CP) :
    ∃ c' CPH : ℝ, 0 < c' ∧ 1 ≤ CPH ∧ G.S.PHI (c' * R0) CPH := by
  obtain ⟨c', CPH, hc', hCPH, h⟩ := G.local_PHI c CP hc
  exact ⟨c', CPH, hc', hCPH, h R0 hR0 hD hP⟩

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `p_s(y,·)F` is integrable for `F ∈ L²`. -/
lemma int_pF {s : ℝ} (hs : 0 < s) (y : X) {F : X → ℝ} (hFm : Measurable F)
    (hF2 : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂G.μ < ⊤) :
    Integrable (fun z => G.p s y z * F z) G.μ := by
  have hF2i : Integrable (fun x => F x ^ 2) G.μ := by
    refine ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]; exact hF2
  refine (((G.sq_integrable s hs y).add hF2i).div_const 2).mono'
    ((G.p_cont hs y).measurable.mul hFm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.pos s hs y z)]
  change G.p s y z * |F z| ≤ (G.p s y z ^ 2 + F z ^ 2) / 2
  nlinarith [sq_nonneg (G.p s y z - |F z|), sq_abs (F z)]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- (F-vanishes): under (PHI) up to `r₁` and doubling up to `R₀`, if `F ∈ L²` vanishes a.e. on
`B(o,ρ/2)`, `ρ ≤ R₀`, then for every `δ > 0` there is `ε₀ > 0` with `|P_εF| ≤ δ` on `B(o,ρ/4)`
for `0 < ε < ε₀`. -/
theorem F_vanish {R0 c r1 CPH : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hr1 : 0 < r1) (hCPH : 1 ≤ CPH) (hPHI : G.S.PHI r1 CPH)
    {o : X} {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R0)
    {F : X → ℝ} (hFm : Measurable F) (hF2 : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂G.μ < ⊤)
    (hF0 : ∀ᵐ z ∂G.μ, z ∈ ball o (ρ / 2) → F z = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε0 > 0, ∀ ε ∈ Ioo 0 ε0, ∀ w ∈ ball o (ρ / 4), |∫ y, G.p ε w y * F y ∂G.μ| ≤ δ := by
  have := G.isOpenPosMeasure
  set L2 := (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂G.μ).toReal with hL2
  have hL20 : 0 ≤ L2 := ENNReal.toReal_nonneg
  set ν := Real.logb 2 c with hν
  have hν0 : 0 ≤ ν := Real.logb_nonneg (by norm_num) hc
  set V0 := (G.μ (ball o (ρ / 2))).toReal with hV0
  have hV0p : 0 < V0 := ENNReal.toReal_pos (measure_ball_pos G.μ o (by positivity)).ne'
    (G.measure_ball_lt_top o _).ne
  set κ := ρ ^ 2 / 256 with hκ
  have hκ0 : 0 < κ := by positivity
  set K := CPH ^ 2 * L2 * c * (3 * ρ ^ 2) ^ (ν / 2) / V0 with hK
  have hK0 : 0 ≤ K := by positivity
  -- the decay of `Φ(ε) = K (1/ε)^{ν/2} e^{-κ/ε}`
  have hlim : Tendsto (fun ε : ℝ => K * ((ε⁻¹) ^ (ν / 2) * Real.exp (-κ * ε⁻¹))) (𝓝[>] 0)
      (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν / 2) κ hκ0).comp
      tendsto_inv_nhdsGT_zero).const_mul K
    simpa using h
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ((ε⁻¹) ^ (ν / 2) * Real.exp (-κ * ε⁻¹)) < δ ^ 2 :=
    hlim (gt_mem_nhds (pow_pos hδ 2))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.sqrt (ε / 3) < min (ρ / 8) r1 ∧ ε ≤ 3 * ρ ^ 2 := by
    have h1 : Tendsto (fun ε : ℝ => Real.sqrt (ε / 3)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => Real.sqrt (ε / 3)) (𝓝 0) (𝓝 (Real.sqrt (0 / 3))) :=
        (Real.continuous_sqrt.comp (continuous_id.div_const 3)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 3 * ρ ^ 2 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by positivity))
    have hm : (0 : ℝ) < min (ρ / 8) r1 := lt_min (by positivity) hr1
    filter_upwards [h1 (gt_mem_nhds hm), h2] with ε h h'
    exact ⟨h, h'⟩
  obtain ⟨ε0, hε0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and hsmall)
  refine ⟨ε0, hε0, fun ε hε w hw => ?_⟩
  obtain ⟨hΦ, ha, hε3⟩ := hsub hε
  have hε : 0 < ε := hε.1
  set a := Real.sqrt (ε / 3) with ha_def
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = ε / 3 := Real.sq_sqrt (by positivity)
  have haρ : a < ρ / 8 := ha.trans_le (min_le_left _ _)
  have har1 : a ≤ r1 := (ha.trans_le (min_le_right _ _)).le
  -- `v(s,y) = P_s|F|(y)` and (PHI)
  set v : ℝ → X → ℝ := fun s y => ∫ z, G.p s y z * |F z| ∂G.μ with hv
  set Kc := Icc (2 * ε - 4 * a ^ 2) (2 * ε) ×ˢ closedBall w (2 * a) with hKc
  have hKpos : ∀ q ∈ Kc, 0 < q.1 := fun q hq => by
    have := hq.1.1; rw [ha2] at this; linarith
  obtain ⟨vt, hsol⟩ := G.heat_sol F hFm hF2 Kc hKpos
  have hv0 : ∀ q ∈ Kc, 0 ≤ v q.1 q.2 := fun q hq =>
    integral_nonneg fun z => mul_nonneg (G.pos _ (hKpos q hq) _ _).le (abs_nonneg _)
  have hH : ∀ y ∈ ball w a, v ε w ≤ CPH * v (2 * ε) y := fun y hy =>
    hPHI (2 * ε) w a ha0 har1 v vt hsol hv0 (ε, w)
      ⟨⟨by rw [ha2]; linarith, by rw [ha2]; linarith⟩, mem_ball_self ha0⟩ (2 * ε, y)
      ⟨⟨by rw [ha2]; linarith, le_rfl⟩, hy⟩
  have hvε : |∫ y, G.p ε w y * F y ∂G.μ| ≤ v ε w := by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext z; rw [abs_mul, abs_of_pos (G.pos ε hε w z)]
  have hvε0 : 0 ≤ v ε w := (abs_nonneg _).trans hvε
  -- Davies–Gaffney in `L²` on `B(w,a)`
  have hDist : ∀ x ∈ ball w a, ∀ z ∈ (ball o (ρ / 2))ᶜ, ρ / 8 ≤ dist x z := by
    intro x hx z hz
    rw [mem_compl_iff, mem_ball, not_lt] at hz
    rw [mem_ball] at hx hw
    have h1 := dist_triangle z w o
    have h2 := dist_triangle z x w
    rw [dist_comm z x] at h2
    linarith
  have hDG := G.dg_L2 F hFm (ball w a) (ball o (ρ / 2))ᶜ measurableSet_ball
    (by filter_upwards [hF0] with z hz h; exact hz (not_not.1 h)) (ρ / 8) (by positivity) hDist
    (2 * ε) (by positivity)
  have hexp : Real.exp (-(ρ / 8) ^ 2 / (2 * (2 * ε))) = Real.exp (-κ * ε⁻¹) := by
    congr 1; rw [hκ]; field_simp; ring
  rw [hexp] at hDG
  -- `μ(B(w,a)) v(ε,w)² ≤ CPH² e^{-κ/ε} ‖F‖²`
  have hmeas : G.μ (ball w a) * ENNReal.ofReal (v ε w ^ 2) ≤
      ENNReal.ofReal (CPH ^ 2) * (ENNReal.ofReal (Real.exp (-κ * ε⁻¹)) *
        ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂G.μ) := by
    calc G.μ (ball w a) * ENNReal.ofReal (v ε w ^ 2)
        = ∫⁻ _ in ball w a, ENNReal.ofReal (v ε w ^ 2) ∂G.μ := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ y in ball w a, ENNReal.ofReal (CPH ^ 2) * ENNReal.ofReal (v (2 * ε) y ^ 2) ∂G.μ := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hH y hy
          rw [show CPH ^ 2 * v (2 * ε) y ^ 2 = (CPH * v (2 * ε) y) ^ 2 by ring]
          exact pow_le_pow_left₀ hvε0 this 2
      _ = ENNReal.ofReal (CPH ^ 2) * ∫⁻ y in ball w a, ENNReal.ofReal (v (2 * ε) y ^ 2) ∂G.μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  -- volume lower bound
  have hV1 := rev_vol3 G.μ hc hD w hρ hρR (ε := a / ρ) (by positivity)
    ((div_le_one hρ).2 (by linarith))
  rw [show a / ρ * ρ = a by field_simp] at hV1
  have hsub2 : ball o (ρ / 2) ⊆ ball w ρ := by
    intro y hy; rw [mem_ball] at hy hw ⊢
    have := dist_triangle y o w; rw [dist_comm o w] at this; linarith
  have hVfin := G.measure_ball_lt_top w a
  set Va := (G.μ (ball w a)).toReal with hVa
  have hVap : 0 < Va := ENNReal.toReal_pos (measure_ball_pos G.μ w ha0).ne' hVfin.ne
  have hVlow : V0 ≤ c * (a / ρ) ^ (-ν) * Va := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin.ne)
      ((measure_mono hsub2).trans hV1)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  have hpow : (a / ρ) ^ (-ν) = (3 * ρ ^ 2) ^ (ν / 2) * (ε⁻¹) ^ (ν / 2) := by
    have e1 : a / ρ = (ε / (3 * ρ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ 3 * ρ ^ 2),
        Real.sqrt_mul' _ (sq_nonneg ρ), Real.sqrt_sq hρ.le, ha_def,
        Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3)]
      field_simp
    rw [e1, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * -ν = -(ν / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.2 hε.le)]
  -- conclusion
  have hreal : Va * v ε w ^ 2 ≤ CPH ^ 2 * (Real.exp (-κ * ε⁻¹) * L2) := by
    have h1 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF2.ne)) hmeas
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (sq_nonneg _), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
      (Real.exp_pos _).le, ← hL2] at h1
  have hsq : v ε w ^ 2 < δ ^ 2 := by
    have hVa' : V0 / (c * (a / ρ) ^ (-ν)) ≤ Va := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hpos : 0 < V0 / (c * (a / ρ) ^ (-ν)) := by positivity
    have h2 : V0 / (c * (a / ρ) ^ (-ν)) * v ε w ^ 2 ≤ CPH ^ 2 * (Real.exp (-κ * ε⁻¹) * L2) :=
      (mul_le_mul_of_nonneg_right hVa' (sq_nonneg _)).trans hreal
    have h3 : v ε w ^ 2 ≤ K * ((ε⁻¹) ^ (ν / 2) * Real.exp (-κ * ε⁻¹)) := by
      rw [hK]
      rw [← le_div_iff₀' hpos] at h2
      refine h2.trans (le_of_eq ?_)
      rw [hpow]; field_simp
    exact h3.trans_lt hΦ
  have := abs_lt_of_sq_lt_sq' hsq hδ.le
  linarith [this.2, hvε]

end LinkKernel

end LiYau
