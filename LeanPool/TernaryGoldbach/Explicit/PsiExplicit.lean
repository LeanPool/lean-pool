/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Explicit.ZetaZeroSums
public import LeanPool.TernaryGoldbach.Explicit.PsiSandwich
public import LeanPool.TernaryGoldbach.Explicit.ExplicitBoundGen

/-!
# The explicit-formula bound for the Gaussian-smoothed prime sum

`|Σ Λ(n) φ(n/x) − M(1) x| ≤ √x·LineB2H + x·TailBH + x^{−1/2} V/(2π)` for `φ = gsm a b δ`, given RH
  up
to a height `H` (`RHBelow H`; `SsumG_gsm_errH`, `tsum_gsm_leH`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory Finset
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

theorem norm_logDeriv_zeta_left (y : ℝ) :
    ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ (2 / Real.log 2 + 4.8) * (3 + 37 + 2.6 *
      |y|) := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
  have hleft : -1 < s.re := by rw [hsre]; norm_num
  have hright : s.re < 0 := by rw [hsre]; norm_num
  have hz : riemannZeta s ≠ 0 := zeta_ne_zero_of_zetaF hs1 (zetaF_ne_zero_strip hleft hright)
  have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
    rw [logDeriv_zetaF_eq hs1 hz]; ring
  have hL := norm_logDeriv_leftD ldatum_zeta y
  have hLB := log_Bz_le y
  have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * |y|) := by
    refine hL.trans ?_
    have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
        c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
  have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hsre] at this
    norm_num at this ⊢; linarith
  have hc₁1 : 2 / 3 ≤ c₁ := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    rw [hc₁]; linarith
  rw [hld]; refine (norm_sub_le _ _).trans ?_; nlinarith

/-- `V = c₁ · 82.6 · e^{δ²/8} (e^{−a/2} + e^{−b/2}) √(2π)/δ`. -/
noncomputable def Vg (a b δ : ℝ) : ℝ :=
  (2 / Real.log 2 + 4.8) * 82.6 * Real.exp (δ ^ 2 / 8) * (Real.exp (-(a / 2)) + Real.exp (-(b / 2)))
    *
    (√(2 * π) / δ)

theorem norm_integral_hZeta_gsm {a b δ : ℝ} (hδ : 0 < δ) (hab : b ≤ a) {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hZeta (fun u => (gsm a b δ u : ℂ)) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      x ^ (-(1 / 2) : ℝ) * Vg a b δ := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hc₁0 : 0 ≤ c₁ := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  set A := c₁ * 82.6 * Real.exp (δ ^ 2 / 8) * (Real.exp (-(a / 2)) + Real.exp (-(b / 2))) with hA
  have hA0 : 0 ≤ A := by positivity
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * A * Real.exp (-(δ ^ 2 / 2) * y ^ 2) with hg
  have hgi : Integrable g := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta (fun u => (gsm a b δ u : ℂ)) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y :=
    by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; norm_num at hsre
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x hx, hsre, mellin_gsm hδ hab, Mg, norm_mul,
      norm_cexp_gauss]
    have hζ := norm_logDeriv_zeta_left y
    have hI := norm_intExp_le' (a := a) (b := b) hs0
    rw [hsre] at hI
    have hsn1 : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hsre] at this; norm_num at this; linarith
    have hsn2 : |y| ≤ ‖s‖ := by have := Complex.abs_im_le_norm s; rwa [hsim] at this
    have hspos : 0 < ‖s‖ := by linarith
    have hratio : (3 + 37 + 2.6 * |y|) / ‖s‖ ≤ 82.6 := by
      rw [div_le_iff₀ hspos]; nlinarith [abs_nonneg y]
    have hgauss : Real.exp (δ ^ 2 * (s.re ^ 2 - s.im ^ 2) / 2) = Real.exp (δ ^ 2 / 8) * Real.exp
      (-(δ ^ 2 / 2) * y ^ 2) := by
      rw [hsre, hsim, ← Real.exp_add]; congr 1; ring
    rw [hgauss]
    have e1 : Real.exp (a * (-1 / 2)) = Real.exp (-(a / 2)) := by congr 1; ring
    have e2 : Real.exp (b * (-1 / 2)) = Real.exp (-(b / 2)) := by congr 1; ring
    rw [e1, e2] at hI
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e3 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) *
          ‖∫ w in b..a, cexp (s * w)‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (3 + 37 + 2.6 * |y|)) * (Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) *
          ((Real.exp (-(a / 2)) + Real.exp (-(b / 2))) / ‖s‖) * x ^ (-1 / 2 : ℝ)) := by
          gcongr
      _ = x ^ (-1 / 2 : ℝ) * (c₁ * ((3 + 37 + 2.6 * |y|) / ‖s‖) * Real.exp (δ ^ 2 / 8) *
          (Real.exp (-(a / 2)) + Real.exp (-(b / 2)))) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) := by
          field_simp
      _ ≤ x ^ (-1 / 2 : ℝ) * A * Real.exp (-(δ ^ 2 / 2) * y ^ 2) := by
          rw [hA]; gcongr
      _ = g y := by rw [hg, e3]
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_gaussian]
  unfold Vg
  rw [← hc₁, ← hA]
  have : √(π / (δ ^ 2 / 2)) = √(2 * π) / δ := by
    rw [show π / (δ ^ 2 / 2) = (2 * π) / δ ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hδ.le]
  rw [this]; ring

/-- The line-zero constant. -/
noncomputable def LineB (a δ : ℝ) : ℝ :=
  ZLg BPz2 3e10 * (2 * Real.exp (δ ^ 2 / 2 + |a|)) * (4 * (1 + (1 + Real.log (Jl 3e10)) / 3.48))

/-- The line-zero constant for the zeros `|γ| ≤ H` (`line_sum_leH` with windows of height `6`,
  radius
`3.36`). -/
noncomputable def LineB2H (a b δ H : ℝ) : ℝ :=
  (Real.exp (δ ^ 2 / 2) * (Real.exp (a / 2) + Real.exp (b / 2))) *
    (2 * ∑ m ∈ Finset.range (JlH 6 H), Real.log (BPz2 (((m : ℝ) + 1 / 2) * 6) / 0.355) /
      Real.log (10 / 3.36) * (1 / max (1 / 2 : ℝ) (6 * (m : ℝ))))

/-- The tail constant for the zeros above `H`. -/
noncomputable def TailBH (a δ H : ℝ) : ℝ :=
  EBg a δ H * (2 * Z3g BPz2 H / (1 - rhoG δ H) + 2 * c3g 10 H / (1 - rhoG δ H) ^ 2)

/-- **The explicit-formula bound for the smoothed sum**, with RH up to a height `H`. -/
theorem SsumG_gsm_errH {a b δ x H : ℝ} (hH : 0 < H) (hRH : RHBelow H) (hδ : 0 < δ) (hab : b ≤ a)
    (hb : b ≤ 0) (hx : 1 ≤ x) :
    ‖SsumG (1 : DirichletCharacter ℂ 1) (fun u => (gsm a b δ u : ℂ)) x - Mg a b δ 1 * x‖ ≤
      √x * LineB2H a b δ H + x * TailBH a δ H + x ^ (-(1 / 2) : ℝ) * Vg a b δ / (2 * π) := by
  have hx0 : 0 < x := by linarith
  set φ : ℝ → ℂ := fun u => (gsm a b δ u : ℂ) with hφ
  have hgood := goodSmoothing_gsm hδ hab
  have hM : mellin φ = Mg a b δ := funext (mellin_gsm hδ hab)
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_zeta hgood hx0
  set I0 := ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hbound : ∀ T : ℝ, ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) * (mellin φ u * (x :
    ℂ) ^ u)‖ ≤
      √x * LineB2H a b δ H + x * TailBH a δ H := by
    intro T
    set Z := zerosRectD zetaF T with hZ
    set m : ℂ → ℝ := fun u => (multRectD zetaF T u : ℝ) with hm
    have h1 : ‖∑ u ∈ Z, (multRectD zetaF T u : ℂ) * (mellin φ u * (x : ℂ) ^ u)‖ ≤
        ∑ u ∈ Z, m u * (‖Mg a b δ u‖ * x ^ u.re) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_x hx0, hM]
    refine h1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun u => |u.im| ≤ H)]
    refine add_le_add ?_ ?_
    · -- the line zeros
      set S := Z.filter (fun u => |u.im| ≤ H) with hS
      have hSZ : S ⊆ Z := Finset.filter_subset _ _
      have hre : ∀ u ∈ S, u.re = 1 / 2 := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
        obtain ⟨hz, hr1, hr2, -⟩ := zerosRectD_zetaF_strip hu1
        exact hRH u hz hr1 hr2 hu2
      have him : ∀ u ∈ S, |u.im| ≤ H := fun u hu => (Finset.mem_filter.1 hu).2
      have heq : ∀ u ∈ S, m u * (‖Mg a b δ u‖ * x ^ u.re) = √x * (m u * ‖Mg a b δ u‖) := by
        intro u hu
        rw [hre u hu, ← Real.sqrt_eq_rpow]; ring
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      refine line_sum_leH (by norm_num) (by norm_num) (by norm_num) (by norm_num) S hSZ hre
        him
        (fun u => ‖Mg a b δ u‖) (by positivity) (fun u hu => ?_)
      have hu' : u = ((1 / 2 : ℝ) : ℂ) + (u.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre u hu]
      rw [hu']
      have := norm_Mg_line_le' a b δ u.im
      simpa using this
    · -- zeros above `3·10¹⁰`
      set S := Z.filter (fun u => ¬ |u.im| ≤ H) with hS
      have hSZ : S ⊆ Z := Finset.filter_subset _ _
      have him : ∀ u ∈ S, H < |u.im| := fun u hu => not_le.1 (Finset.mem_filter.1 hu).2
      exact tail_sum_gauss hH hδ hb hx S hSZ him
  have h1 : ‖mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0‖ ≤
      √x * LineB2H a b δ H + x * TailBH a δ H :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hbound (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * Vg a b δ / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hZeta_gsm hδ hab hx0) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) φ x - Mg a b δ 1 * x =
      -((mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0) +
        (1 / (2 * π) : ℂ) * I0) := by rw [hM]; ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ## Two-sided bounds for `ψ(x)` -/

theorem summable_gsm {a b δ x : ℝ} (hδ : 0 < δ) (hab : b ≤ a) (hx : 0 < x) :
    Summable fun n : ℕ => Λ n * gsm a b δ (n / x) := by
  have h := summable_SsumG (1 : DirichletCharacter ℂ 1) (goodSmoothing_gsm hδ hab) hx
  have h2 := Complex.reCLM.summable h
  refine h2.congr fun n => ?_
  simp only [Complex.reCLM_apply]
  rw [MulChar.one_apply (isUnit_of_subsingleton _)]
  simp

/-- The total explicit-formula error at RH height `H`. -/
noncomputable def ErrGH (a b δ H x : ℝ) : ℝ :=
  √x * LineB2H a b δ H + x * TailBH a δ H + x ^ (-(1 / 2) : ℝ) * Vg a b δ / (2 * π)

theorem tsum_gsm_leH {a b δ x H : ℝ} (hH : 0 < H) (hRH : RHBelow H) (hδ : 0 < δ) (hab : b ≤ a)
    (hb : b ≤ 0) (hx : 1 ≤ x) :
    |∑' n : ℕ, Λ n * gsm a b δ (n / x) - Real.exp (δ ^ 2 / 2) * (Real.exp a - Real.exp b) * x| ≤
      ErrGH a b δ H x := by
  have h := SsumG_gsm_errH hH hRH hδ hab hb hx
  rw [SsumG_one_ofReal, Mg_one] at h
  rw [show ((∑' n : ℕ, Λ n * gsm a b δ (n / x) : ℝ) : ℂ) -
      ((Real.exp (δ ^ 2 / 2) * (Real.exp a - Real.exp b) : ℝ) : ℂ) * (x : ℂ) =
      ((∑' n : ℕ, Λ n * gsm a b δ (n / x) - Real.exp (δ ^ 2 / 2) * (Real.exp a - Real.exp b) * x :
        ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end TernaryGoldbach.Explicit
