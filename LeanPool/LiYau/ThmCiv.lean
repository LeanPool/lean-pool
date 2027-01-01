/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ThmCv
public import LeanPool.LiYau.ThmC2
public import LeanPool.LiYau.ThmC3

/-!
# Theorem C, (i) ⇔ (iv) (Gaussian gradient bound), with scale-free constants

The constants of Theorem A(c), Theorem B(a), the Gaussian volume sum and (iv) ⇒ (iii) do not
depend on `Λ`, respectively on the scale: see `gaussian_upper_eps_unif`, `gradient_gaussian_unif`,
`i_to_GGB_unif`, `gauss_vol_unif`, `iv_to_wBE_unif` in the files of those results.

* `LinkKernel.dg_avg`: the averaged Davies–Gaffney estimate of `GaussianKernel`, derived from
  the `L²` form `dg_L2`; hence every `LinkKernel` is a `ScoreKernel` (`toScoreKernel`);
* `TKernel.GGB_Gk`: the bound (iv) for `√Γ_x(p_t(x,y))` (every `y`, a.e. `x`) transfers to the
  jointly measurable version `G_t(z,y)` (a.e. `z`, a.e. `y`), by Fubini;
* `LinkKernel.theoremC_i_iff_iv`: (i) ⇔ (iv) at the scale `R₀`;
* `LinkKernel.theoremC_iv_scale_invariant`: `LY(A, 0, δ)` ⇔ global doubling and the Gaussian
  gradient bound at all times.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

omit [ProperSpace X] [GeodesicSpace X] in
/-- The bound (iv) for `√Γ_x(p_t(x,y))` (every `y`, a.e. `x`) gives it for the jointly
measurable version `G_t(z,y)`, a.e. `z`, a.e. `y` (`Gk_version` and Fubini). -/
theorem GGB_Gk {t CG : ℝ} (ht : 0 < t)
    (h : ∀ y : X, ∀ᵐ x ∂G.μ, Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
      CG / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist x y ^ 2 / (CG * t)))) :
    ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ, G.Gk t z y ≤
      CG / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist z y ^ 2 / (CG * t))) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have h1 : ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, G.Gk t z y ≤
      CG / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist z y ^ 2 / (CG * t))) := by
    filter_upwards [G.Gk_version t ht] with y hy
    filter_upwards [hy, h y] with z e1 e2
    rw [e1]; exact e2
  have hV : Measurable fun y => G.V y (Real.sqrt t) :=
    ENNReal.measurable_toReal.comp (measurable_measure_ball' (μ := G.μ) _)
  have hmeas : MeasurableSet {q : X × X | G.Gk t q.2 q.1 ≤
      CG / (Real.sqrt t * G.V q.1 (Real.sqrt t)) * Real.exp (-(dist q.2 q.1 ^ 2 / (CG * t)))} := by
    refine measurableSet_le ((G.Gk_meas t ht).comp measurable_swap) ?_
    refine (measurable_const.div (measurable_const.mul (hV.comp measurable_fst))).mul ?_
    exact Real.measurable_exp.comp
      ((((continuous_snd.dist continuous_fst).pow 2).div_const _).neg.measurable)
  exact (Measure.ae_ae_comm hmeas).mp h1

end TKernel

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X]
  [GeodesicSpace X] [BorelSpace X] in
/-- The Davies–Gaffney estimate in the averaged form of `GaussianKernel`, from the `L²` form
`dg_L2` with `F = 1_F` and the Cauchy–Schwarz inequality: if `c ≤ p_s` on `E × F` and
`D ≤ d(z,w)` there, then `c μ(E) μ(F) ≤ √(μ(E)μ(F)) e^{-D²/(4s)}`. -/
theorem dg_avg (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (_hEf : G.μ E < ⊤) (hFf : G.μ F < ⊤) (s : ℝ) (hs : s > 0) (D : ℝ) (hD : D ≥ 0)
    (hEF : ∀ z ∈ E, ∀ w ∈ F, D ≤ dist z w) (c : ℝ) (hc : ∀ z ∈ E, ∀ w ∈ F, c ≤ G.p s z w) :
    c * (G.μ E).toReal * (G.μ F).toReal ≤
      Real.sqrt ((G.μ E).toReal * (G.μ F).toReal) * Real.exp (-D ^ 2 / (4 * s)) := by
  have hmE : 0 ≤ (G.μ E).toReal := ENNReal.toReal_nonneg
  have hmF : 0 ≤ (G.μ F).toReal := ENNReal.toReal_nonneg
  have hR : 0 ≤ Real.sqrt ((G.μ E).toReal * (G.μ F).toReal) * Real.exp (-D ^ 2 / (4 * s)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  by_cases hc0 : c ≤ 0
  · have : c * (G.μ E).toReal * (G.μ F).toReal ≤ 0 := by
      have := mul_nonneg hmE hmF
      nlinarith
    linarith
  push Not at hc0
  set ind : X → ℝ := F.indicator (fun _ => (1 : ℝ)) with hind
  have hind_m : Measurable ind := measurable_const.indicator hF
  have hsupp : ∀ᵐ z ∂G.μ, z ∉ F → ind z = 0 :=
    ae_of_all _ fun z hz => by rw [hind]; exact Set.indicator_of_notMem hz _
  have hdg := G.dg_L2 ind hind_m E F hE hsupp D hD hEF s hs
  have hpt : ∀ x ∈ E, c * (G.μ F).toReal ≤ ∫ z, G.p s x z * |ind z| ∂G.μ := by
    intro x hx
    have e : (fun z => G.p s x z * |ind z|) = F.indicator (fun z => G.p s x z) := by
      funext z; by_cases hz : z ∈ F <;> simp [hind, hz]
    rw [e, integral_indicator hF]
    calc c * (G.μ F).toReal = ∫ _ in F, c ∂G.μ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ ∫ z in F, G.p s x z ∂G.μ :=
          setIntegral_mono_on (integrableOn_const hFf.ne) (G.integrable s hs x).integrableOn hF
            fun w hw => hc x hx w hw
  have hlow : ENNReal.ofReal ((c * (G.μ F).toReal) ^ 2) * G.μ E ≤
      ∫⁻ x in E, ENNReal.ofReal ((∫ z, G.p s x z * |ind z| ∂G.μ) ^ 2) ∂G.μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hE fun x hx => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg hc0.le hmF) (hpt x hx) 2)
  have hL2 : ∫⁻ x, ENNReal.ofReal (ind x ^ 2) ∂G.μ = G.μ F := by
    have e : (fun x => ENNReal.ofReal (ind x ^ 2)) = F.indicator 1 := by
      funext x; by_cases hx : x ∈ F <;> simp [hind, hx]
    rw [e, lintegral_indicator_one hF]
  rw [hL2] at hdg
  have key := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFf.ne)
    (hlow.trans hdg)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at key
  have hE2 : Real.exp (-D ^ 2 / (2 * s)) = Real.exp (-D ^ 2 / (4 * s)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp; ring
  rw [hE2] at key
  generalize (G.μ E).toReal = mE at key hmE hR ⊢
  generalize (G.μ F).toReal = mF at key hmF hR ⊢
  have hEx : 0 ≤ Real.exp (-D ^ 2 / (4 * s)) := (Real.exp_pos _).le
  generalize Real.exp (-D ^ 2 / (4 * s)) = Ex at key hR hEx ⊢
  have hsq : (c * mE * mF) ^ 2 ≤ (mE * mF) * Ex ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right key hmE]
  calc c * mE * mF = Real.sqrt ((c * mE * mF) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (mul_nonneg hc0.le hmE) hmF)).symm
    _ ≤ Real.sqrt ((mE * mF) * Ex ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (mE * mF) * Ex := by
        rw [Real.sqrt_mul (mul_nonneg hmE hmF), Real.sqrt_sq hEx]

/-- The `ScoreKernel` of a `LinkKernel` (Davies–Gaffney from `dg_L2`, `dg_avg`). -/
def toScoreKernel : ScoreKernel X :=
  { G.toEntropyKernel with davies_gaffney := G.dg_avg }

/-- The Gaussian gradient bound (iv) with constant `C_G`, for `0 < t ≤ T`. -/
def GGB (T CG : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ T → ∀ y : X, ∀ᵐ x ∂G.μ,
    Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
      CG / (Real.sqrt t * G.V y (Real.sqrt t)) * Real.exp (-(dist x y ^ 2 / (CG * t)))

omit [BorelSpace X] in
/-- **Theorem C, (i) ⇒ (iv)**, constants depending only on `A`, `δ`. -/
theorem i_to_iv_unif {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c CG : ℝ, 1 ≤ c ∧ 0 < CG ∧ ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.GGB (R0 ^ 2) CG := by
  set θ := thetaA A with hθ
  obtain ⟨hθ0, hθ4, hθA⟩ := thetaA_spec hA
  obtain ⟨c, Cw, hc, -, h⟩ := G.i_to_iii_unif hA hδ
  obtain ⟨C, hC, hg⟩ := G.toScoreKernel.i_to_GGB_unif hA hδ hθ0 hθ4 hθA
  exact ⟨c, C, hc, hC, fun R0 hR0 hLY => ⟨(h R0 hR0 hLY).1, fun t ht htR y =>
    hg R0 hR0 hLY t ht htR y⟩⟩

/-- **Theorem C, (iv) ⇒ (i)**, constants depending only on `c`, `C_G`. -/
theorem iv_to_i_unif {c CG : ℝ} (hc : 1 ≤ c) (hCG : 0 < CG) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
      G.GGB (R0 ^ 2) CG → G.LY A (A / R0 ^ 2) δ := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  obtain ⟨K, hK, hw⟩ := G.toTKernel.iv_to_wBE_unif hgeo hc hCG
  obtain ⟨A, δ, hA, hδ, h⟩ := G.iii_to_i_unif hc hK
  exact ⟨A, δ, hA, hδ, fun R0 hR0 hD hG => h R0 hR0 hD
    (hw R0 hR0 hD fun t ht htR => G.toTKernel.GGB_Gk ht (hG t ht htR))⟩

/-- **Theorem C, (i) ⇔ (iv)** at the scale `R₀`. -/
theorem theoremC_i_iff_iv {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c CG : ℝ, 1 ≤ c ∧ 0 < CG ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧ G.GGB (R0 ^ 2) CG) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_iv_unif hA hδ
    exact ⟨c, C, hc, hC, h R0 hR0 hLY⟩
  · rintro ⟨c, C, hc, hC, hD, hG⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.iv_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, h R0 hR0 hD hG⟩

/-- **Theorem C, (i) ⇔ (iv), scale-invariant form**: `LY(A, 0, δ)` iff global volume doubling
and the Gaussian gradient bound at all times. -/
theorem theoremC_iv_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c CG : ℝ, 1 ≤ c ∧ 0 < CG ∧
      (∀ (x : X) (r : ℝ), 0 < r → G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      ∀ T : ℝ, 0 < T → G.GGB T CG) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, C, hc, hC, h⟩ := G.i_to_iv_unif hA hδ
    have hLYR : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ := fun R0 hR0 =>
      G.LY_mono hLY le_rfl (by positivity)
    refine ⟨c, C, hc, hC, fun x r hr => (h r hr (hLYR r hr)).1 x r hr le_rfl, fun T hT => ?_⟩
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have := (h _ hs (hLYR _ hs)).2
    rwa [Real.sq_sqrt hT.le] at this
  · rintro ⟨c, C, hc, hC, hD, hG⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.iv_to_i_unif hc hC
    exact ⟨A, δ, hA, hδ, G.LY_of_forall_scales' hA.le fun R0 hR0 =>
      h R0 hR0 (fun x r hr _ => hD x r hr) (hG _ (by positivity))⟩

end LinkKernel

end LiYau
