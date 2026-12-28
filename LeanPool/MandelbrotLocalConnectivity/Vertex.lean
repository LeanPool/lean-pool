/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.Linearize

/-! # Section 5 of [Jas26b]: the vertices and their multiplier

| paper | here |
|---|---|
| (5.1) | `blaschke_beta` |
| (5.2) | `Basin.crit` |
| 5.1(c), only "the vertices repel" | `SatData.V_rep`, from `attracting_period` (Fatou, proved) |
| 5.3 | `lemma_5_3`; for `MLC.Chart.Attached`: `attached_fields` |

The steps of the proof of Lemma 5.3, each with its own hypotheses:

| step | here |
|---|---|
| `Z` near `1`, and everywhere for large `k` | `near` |
| area bound from Lemma 3.6 | `area_bound` |
| `|μ₋ - 1| ≥ 1/(C l)` | `away_of_area`, `lb_le` |
| `|u| ≥ ε_V` near the circle | `mult_lower` |
| `|u - 1|² |u'| ≤ C` | `speed`, `speed_paper` |
| continuation across the circle | `continuation`, `stay_away`, `SatData.cont` |
| gluing the continuation | `glue`, `extension` |
| `Re Z ≥ c_V (1 - Re μ)` | `re_lower`, `satFun_const` |

Hypotheses: `Near.Schottky` and `BasinFact` (ACCEPTED), and the fields of `SatData` and `AreaMap`
(labelled there).
Parts (a), (b) of Lemma 5.1 beyond (5.1), (5.2), and Lemma 5.2, are not proved here.

Differences from the proof in the paper: Ahlfors' lemma is used through the maximum principle at a
maximum point instead of
Laplacians; the lower bound for `Re Z` is proved directly, without compactness. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Vertex

/-! ## 1. The lower bound for `Re Z` -/

/-- One step of the Taylor expansion with a bound for the quotient. -/
lemma taylor_step {Φ : ℂ → ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ Φ (ball 0 ρ))
    (hC : ∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t‖ ≤ C) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 ρ) ∧
        (∀ t ∈ ball (0 : ℂ) ρ, ‖g t‖ ≤ 2 * C / ρ) ∧ ∀ t, Φ t = Φ 0 + t * g t :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  refine
    ⟨dslope Φ 0, (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd,
      fun t ht => ?_, fun t => ?_⟩
  · refine norm_dslope_le_div_of_mapsTo_ball hd (fun w hw => ?_) ht
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (Φ w) (Φ 0), hC w hw, hC 0 h0]
  · have := sub_smul_dslope Φ 0 t
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring

/--
Taylor expansions of orders one and two with constants that depend only on the radius and the bound.
-/
lemma taylor {ρ C : ℝ} (hρ : 0 < ρ) (hC0 : 0 ≤ C) :
    ∃ K : ℝ,
      1 ≤ K ∧
        ∀ Φ : ℂ → ℂ,
          DifferentiableOn ℂ Φ (ball 0 ρ) →
            (∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t‖ ≤ C) →
              ∃ b : ℂ,
                ‖deriv Φ 0‖ ≤ K ∧
                  ‖b‖ ≤ K ∧
                    (∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t - (Φ 0 + deriv Φ 0 * t)‖ ≤ K * ‖t‖ ^ 2) ∧
                      ∀ t ∈ ball (0 : ℂ) ρ,
                        ‖Φ t - (Φ 0 + deriv Φ 0 * t + b * t ^ 2)‖ ≤ K * ‖t‖ ^ 3 :=
  by
  set C₁ := 2 * C / ρ
  set C₂ := 2 * C₁ / ρ
  set C₃ := 2 * C₂ / ρ
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  have hC3 : 0 ≤ C₃ := by positivity
  refine ⟨1 + C₁ + C₂ + C₃, by linarith, fun Φ hd hb => ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨g, hg, hgb, eg⟩ := taylor_step hρ hd hb
  obtain ⟨h, hh, hhb, eh⟩ := taylor_step hρ hg hgb
  obtain ⟨l, -, hlb, el⟩ := taylor_step hρ hh hhb
  have hder : deriv Φ 0 = g 0 :=
    by
    have hg' := (hg.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h1 := ((hasDerivAt_id' (0 : ℂ)).fun_mul hg').const_add (Φ 0)
    have h2 : (fun t => Φ 0 + t * g t) = Φ := funext fun t => (eg t).symm
    rw [h2] at h1
    simpa using h1.deriv
  rw [hder]
  refine
    ⟨h 0, by linarith [hgb 0 h0], by linarith [hhb 0 h0], fun t ht => ?_, fun t ht => ?_⟩
  · have : Φ t - (Φ 0 + g 0 * t) = t ^ 2 * h t := by linear_combination eg t + t * eh t
    rw [this, norm_mul, norm_pow, mul_comm]
    gcongr; linarith [hhb t ht]
  · have : Φ t - (Φ 0 + g 0 * t + h 0 * t ^ 2) = t ^ 3 * l t := by
      linear_combination eg t + t * eh t + t ^ 2 * el t
    rw [this, norm_mul, norm_pow, mul_comm]
    gcongr; linarith [hlb t ht]

/-- Harnack's inequality (2.6) for the real part, both sides. -/
lemma harnack {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (h z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) * (h 0).re ≤ (1 + ‖z‖) * (h z).re ∧
      (1 - ‖z‖) * (h z).re ≤ (1 + ‖z‖) * (h 0).re :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hp0 := hp 0 h0
  have hre : ∀ w ∈ ball (0 : ℂ) 1, 0 < (h w + starRingEnd ℂ (h 0)).re := fun w hw => by
    simp only [add_re, conj_re]; linarith [hp w hw]
  have hne : ∀ w ∈ ball (0 : ℂ) 1, h w + starRingEnd ℂ (h 0) ≠ 0 := fun w hw h' => by
    have := hre w hw; rw [h'] at this; simp at this
  have key : ∀ w ∈ ball (0 : ℂ) 1, ‖(h w - h 0) / (h w + starRingEnd ℂ (h 0))‖ ≤ 1 :=
    fun w hw =>
    by
    rw [norm_div, div_le_one (norm_pos_iff.2 (hne w hw)), ←
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [sub_re, add_re, conj_re, sub_im, add_im, conj_im]
    nlinarith [hp w hw]
  have hS :=
    dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) (f := fun w =>
      (h w - h 0) / (h w + starRingEnd ℂ (h 0))) ((hd.sub_const _).div (hd.add_const _) hne)
      (fun w hw => by simpa using key w hw) hz'
  simp only [sub_self, zero_div, dist_zero_right, div_one, one_mul] at hS
  have hpz := hp z hz'
  set t := ‖z‖
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hz')), ←
    sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm (h z - h 0),
    Complex.sq_norm (h z + _), normSq_apply, normSq_apply] at hS
  simp only [sub_re, add_re, conj_re, sub_im, add_im, conj_im] at hS
  have ht : 0 ≤ t := norm_nonneg z
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have h1 : ((h z).re - (h 0).re) ^ 2 ≤ (t * ((h z).re + (h 0).re)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht2) (sq_nonneg ((h z).im - (h 0).im))]
  have h2 := abs_le_of_sq_le_sq' h1 (by positivity)
  constructor <;> nlinarith [h2.1, h2.2]

/-- The point `e^{iθ}` near a root of unity of bounded order (Dirichlet). -/
lemma dirichlet {ζ : ℂ} (hζ : ‖ζ‖ = 1) {N : ℕ} (hN : 0 < N) :
    ∃ (r : ℕ) (η : ℂ) (τ : ℝ),
      1 ≤ r ∧ r ≤ N ∧ IsPrimitiveRoot η r ∧ η = ζ * exp (τ * I) ∧ |τ| ≤ 7 / (N * r) :=
  by
  set ξ : ℝ := arg ζ / (2 * π)
  obtain ⟨q, hq, hqN⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hN
  have hpi := Real.pi_pos
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨q.den, exp (2 * π * I * q), 2 * π * (q - ξ), q.den_pos, hqN, ?_, ?_, ?_⟩
  · have h := Complex.isPrimitiveRoot_exp_rat q
    convert h using 2
  · have h1 : ζ = exp (2 * π * ξ * I) :=
      by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, ofReal_one, one_mul] at this
      rw [← this]; congr 2
      simp only [ξ]; push_cast; field_simp
    rw [h1, ← exp_add]; congr 1; push_cast; ring
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_sub_comm]
    calc
      2 * π * |ξ - q| ≤ 2 * π * (1 / ((N + 1) * q.den)) := by gcongr
      _ ≤ 7 * (1 / (N * q.den)) := by
        gcongr
        · linarith [Real.pi_lt_d2]
        · linarith
      _ = _ := by ring

/-- What the last part of the proof of Lemma 5.3(a) uses about `Z`: it is bounded on `D(0, 1 +
c)`, `Z(1) = 0`,
`Z'(1) = -1`, `Re Z > 0` in the disk, and `Re Z ≥ 0` at the parameters with multiplier `1 - x` in
the component
attached at the root of unity `η`. In the paper this point is `η (1 + (x + O(x²)) / r²)`; it is
`η exp (Z' (1 - x) / r²)` with the function `Z'` of the attached component, and that is the form
used here. -/
structure SatFun (c C A x₀ : ℝ) (Z : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Z (ball 0 (1 + c))
  bdd : ∀ μ ∈ ball (0 : ℂ) (1 + c), ‖Z μ‖ ≤ C
  one : Z 1 = 0
  der : deriv Z 1 = -1
  pos : ∀ μ ∈ ball (0 : ℂ) 1, 0 < (Z μ).re
  sat : ∀ (r : ℕ) (η : ℂ), 2 ≤ r → IsPrimitiveRoot η r → ∀ x : ℝ, 0 < x → x ≤ x₀ →
    ∃ δ : ℂ, ‖δ‖ ≤ A * x ^ 2 ∧ 0 ≤ (Z (η * exp ((x + δ) / r ^ 2))).re

/--
Taylor expansions of `Z` in the coordinate `t`, `μ = ζ e^t`, about the points of the circle.
-/
lemma SatFun.expand {c C A x₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ ρ K : ℝ,
      0 < ρ ∧
        ρ ≤ 1 ∧
          1 ≤ K ∧
            ∀ Z,
              SatFun c C A x₀ Z →
                ∀ ζ : ℂ,
                  ‖ζ‖ = 1 →
                    ∃ D b : ℂ,
                      ‖D‖ ≤ K ∧
                        ‖b‖ ≤ K ∧
                          (ζ = 1 → D = -1) ∧
                            (∀ t : ℂ,
                                ‖t‖ < ρ → ‖Z (ζ * exp t) - (Z ζ + D * t)‖ ≤ K * ‖t‖ ^ 2) ∧
                              ∀ t : ℂ,
                                ‖t‖ < ρ →
                                  ‖Z (ζ * exp t) - (Z ζ + D * t + b * t ^ 2)‖ ≤
                                    K * ‖t‖ ^ 3 :=
  by
  have hl : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  set ρ := min (Real.log (1 + c)) 1
  have hρ : 0 < ρ := lt_min hl one_pos
  obtain ⟨K, hK, hT⟩ := taylor hρ hC
  refine ⟨ρ, K, hρ, min_le_right _ _, hK, fun Z hZ ζ hζ => ?_⟩
  have hm : ∀ t ∈ ball (0 : ℂ) ρ, ζ * exp t ∈ ball (0 : ℂ) (1 + c) := fun t ht =>
    by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, hζ, one_mul, Complex.norm_exp, ← Real.lt_log_iff_exp_lt (by linarith)]
    exact (re_le_norm t).trans_lt (ht.trans_le (min_le_left _ _))
  obtain ⟨b, h1, h2, h3, h4⟩ :=
    hT (fun t => Z (ζ * exp t)) (hZ.diff.comp (by fun_prop) hm)
      (fun t ht => hZ.bdd _ (hm t ht))
  simp only [exp_zero, mul_one] at h3 h4
  refine
    ⟨_, b, h1, h2, ?_, fun t ht => h3 t (by simpa using ht), fun t ht =>
      h4 t (by simpa using ht)⟩
  rintro rfl
  have hd : HasDerivAt Z (-1) (1 * exp 0) :=
    by
    rw [exp_zero, mul_one, ← hZ.der]
    exact (hZ.diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using hc))).hasDerivAt
  have := (hd.comp (0 : ℂ) ((hasDerivAt_exp 0).const_mul 1)).deriv
  simpa [Function.comp_def] using this

lemma half_le_one_sub_exp {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : v / 2 ≤ 1 - Real.exp (-v) := by
  have h2 := Real.add_one_le_exp v
  have h3 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-v)
  nlinarith

/-- A lower bound at the center, and with it at the points `ζ e^{-v}` (Harnack). -/
lemma SatFun.inner {c C A x₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ p₀ : ℝ,
      0 < p₀ ∧
        ∀ Z,
          SatFun c C A x₀ Z →
            p₀ ≤ (Z 0).re ∧
              ∀ ζ : ℂ,
                ‖ζ‖ = 1 → ∀ v : ℝ, 0 < v → v ≤ 1 → p₀ * v / 4 ≤ (Z (ζ * exp (-v : ℝ))).re :=
  by
  obtain ⟨ρ, K, hρ, hρ1, hK, H⟩ := SatFun.expand (A := A) (x₀ := x₀) hc hC
  set v := ρ / (2 * K)
  have hK0 : 0 < K := by linarith
  have hv : 0 < v := by positivity
  have hvρ : v < ρ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hvK : K * v = ρ / 2 := by simp only [v]; field_simp
  have hZd : ∀ Z, SatFun c C A x₀ Z → DifferentiableOn ℂ Z (ball 0 1) := fun Z hZ =>
    hZ.diff.mono (ball_subset_ball (by linarith))
  have hn : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w : ℝ, ‖ζ * exp (-w : ℝ)‖ = Real.exp (-w) := fun ζ hζ w =>
    by rw [norm_mul, hζ, one_mul, Complex.norm_exp, ofReal_re]
  have key : ∀ Z, SatFun c C A x₀ Z → v ^ 2 / 8 ≤ (Z 0).re := fun Z hZ =>
    by
    obtain ⟨D, b, -, -, hD, h, -⟩ := H Z hZ 1 (by simp)
    have h1 :=
      h (-v : ℝ) (by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hv.le]; exact hvρ)
    rw [hD rfl, hZ.one, Complex.norm_real, norm_neg, Real.norm_of_nonneg hv.le] at h1
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
    simp only [sub_re, zero_add, neg_mul, one_mul, neg_re, ofReal_re] at h2
    have h3 : v / 2 ≤ (Z (exp (-v : ℝ))).re :=
      by
      have e : K * v ^ 2 = ρ / 2 * v := by rw [← hvK]; ring
      nlinarith
    have h4 :=
      (harnack (hZd Z hZ) hZ.pos (z := exp (-v : ℝ))
          (by
            have := hn 1 (by simp) v; rw [one_mul] at this
            rw [this]; exact Real.exp_lt_one_iff.2 (by linarith))).2
    have h5 := hn 1 (by simp) v
    rw [one_mul] at h5
    rw [h5] at h4
    have h6 := half_le_one_sub_exp hv.le (hvρ.le.trans hρ1)
    have h7 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h8 := hZ.pos 0 (by simp)
    nlinarith
  refine ⟨v ^ 2 / 8, by positivity, fun Z hZ => ⟨key Z hZ, fun ζ hζ w hw hw1 => ?_⟩⟩
  have h7 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h4 :=
    (harnack (hZd Z hZ) hZ.pos (z := ζ * exp (-w : ℝ)) (by rw [hn ζ hζ]; exact h7)).1
  have h8 := hZ.pos (ζ * exp (-w : ℝ)) (by rw [mem_ball_zero_iff, hn ζ hζ]; exact h7)
  rw [hn ζ hζ] at h4
  have h6 := half_le_one_sub_exp hw.le hw1
  have := key Z hZ
  have hp : 0 < v ^ 2 / 8 := by positivity
  nlinarith

/-- The points of the components attached to `H`, with `x` fixed. -/
lemma SatFun.sat' {c C A x₀ x : ℝ} {Z : ℂ → ℂ} (hZ : SatFun c C A x₀ Z) (hx : 0 < x) (hx0 : x ≤ x₀)
    (hA : A * x ≤ 1 / 2) {r : ℕ} {η : ℂ} (hr : 2 ≤ r) (hη : IsPrimitiveRoot η r) :
    ∃ s : ℂ, x / (2 * r ^ 2) ≤ s.re ∧ ‖s‖ ≤ 2 * x / r ^ 2 ∧ 0 ≤ (Z (η * exp s)).re := by
  obtain ⟨δ, h1, h2⟩ := hZ.sat r η hr hη x hx hx0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h3 : ‖δ‖ ≤ x / 2 := by nlinarith
  have e : ((x : ℂ) + δ) / (r : ℂ) ^ 2 = ((1 / (r : ℝ) ^ 2 : ℝ) : ℂ) * (x + δ) := by push_cast; ring
  refine ⟨_, ?_, ?_, h2⟩
  · rw [e, re_ofReal_mul, add_re, ofReal_re]
    have := (abs_le.1 (abs_re_le_norm δ)).1
    calc x / (2 * r ^ 2) = 1 / (r : ℝ) ^ 2 * (x / 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖(x : ℂ) + δ‖ ≤ 2 * x := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith
    calc _ ≤ 1 / (r : ℝ) ^ 2 * (2 * x) := by gcongr
      _ = _ := by ring
/-- **Near `ζ = 1`**: the coefficient of `τ²` in `Re Z(e^{iτ})` is at least `x / 160`, by the
satellite at
`e(1/N)`; so `Re Z(e^{iτ}) ≥ (x / 320) τ²` for `|τ| ≤ 7 / N`. -/
lemma SatFun.near_one {c C A x₀ x ρ K : ℝ} {Z : ℂ → ℂ} (hZ : SatFun c C A x₀ Z) (hx : 0 < x)
    (hx0 : x ≤ x₀)
    (hA : A * x ≤ 1 / 2) (hx1 : x ≤ 1) (hK : 1 ≤ K) {b : ℂ} (hb : ‖b‖ ≤ K)
    (h3 : ∀ t : ℂ, ‖t‖ < ρ → ‖Z (exp t) - (-t + b * t ^ 2)‖ ≤ K * ‖t‖ ^ 3)
    {N : ℕ} (hN2 : 2 ≤ N) (hN : 4000 * K / x ≤ N) (hNρ : 9 / N < ρ) {τ : ℝ} (hτ : |τ| ≤ 7 / N) :
    x / 320 * τ ^ 2 ≤ (Z (exp (τ * I))).re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hK0 : 0 < K := by linarith
  have hpi := Real.pi_pos
  have hNx : 4000 * K ≤ N * x := by rwa [div_le_iff₀ hx] at hN
  have hbre := abs_le.1 (abs_re_le_norm b)
  have ha : x / 160 ≤ -b.re := by
    obtain ⟨s, s1, s2, s3⟩ := hZ.sat' hx hx0 hA hN2 (Complex.isPrimitiveRoot_exp N (by omega))
    set T : ℝ := 2 * π / N
    have hT0 : 0 < T := by positivity
    have hT7 : T ≤ 7 / N := by simp only [T]; gcongr; linarith [Real.pi_lt_d2]
    have hNN : (N : ℝ) ≤ N ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    have hs' : ‖s‖ ≤ 2 / N := s2.trans (by
      rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith)
    set t : ℂ := T * I + s
    have ht : ‖t‖ ≤ 9 / N := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      calc _ ≤ 7 / (N : ℝ) + 2 / N := add_le_add hT7 hs'
        _ = _ := by ring
    have e : exp (2 * π * I / N) * exp s = exp t := by
      rw [← exp_add]; congr 1; simp only [t, T]; push_cast; ring
    rw [e] at s3
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h3 t (ht.trans_lt hNρ)))).2
    have et : b * t ^ 2 = -((T ^ 2 : ℝ) : ℂ) * b + b * (2 * T * I * s + s ^ 2) := by
      simp only [t]; push_cast; ring_nf; rw [I_sq]; ring
    have h5 : ‖b * (2 * T * I * s + s ^ 2)‖ ≤ K * (2 * T * ‖s‖ + ‖s‖ ^ 2) := by
      rw [norm_mul]; gcongr
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp [abs_of_pos hT0]
    have h6 := (abs_le.1 ((abs_re_le_norm _).trans h5)).2
    have h7 : t.re = s.re := by simp [t]
    rw [et] at h4
    simp only [sub_re, add_re, neg_re, h7, ← ofReal_neg, re_ofReal_mul] at h4
    -- multiply by `N²`
    have m1 : N ^ 2 * (K * (2 * T * ‖s‖ + ‖s‖ ^ 2)) ≤ K * (32 / N) := by
      calc _ ≤ (N : ℝ) ^ 2 * (K * (2 * (7 / N) * (2 * x / N ^ 2) + 2 / N * (2 * x / N ^ 2))) := by
            rw [sq ‖s‖]; gcongr
        _ = K * (32 / N) * x := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hx1
    have m2 : N ^ 2 * (K * ‖t‖ ^ 3) ≤ K * (729 / N) := by
      calc _ ≤ (N : ℝ) ^ 2 * (K * (9 / N) ^ 3) := by gcongr
        _ = _ := by field_simp; ring
    have m3 : (N : ℝ) ^ 2 * T ^ 2 = 4 * π ^ 2 := by simp only [T]; field_simp; ring
    have m4 : x / 2 ≤ (N : ℝ) ^ 2 * s.re := by
      calc x / 2 = (N : ℝ) ^ 2 * (x / (2 * N ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    have m5 : K * (761 / N) ≤ x / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
    have m5' : K * (32 / N) + K * (729 / N) = K * (761 / N) := by ring
    have m6 : (0 : ℝ) ≤ N ^ 2 * (-s.re + (-T ^ 2 * b.re + K * (2 * T * ‖s‖ + ‖s‖ ^ 2))
        + K * ‖t‖ ^ 3) := by
      apply mul_nonneg (by positivity); linarith
    have m7 : x / 4 ≤ 4 * π ^ 2 * (-b.re) := by rw [← m3]; linarith
    have hb0 : 0 < -b.re := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * π ^ 2) hc
      linarith
    have hpi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have m8 : 4 * π ^ 2 * (-b.re) ≤ 40 * (-b.re) := by gcongr; linarith
    linarith
  have ht : ‖(τ : ℂ) * I‖ = |τ| := by simp
  have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h3 (τ * I) (by
    rw [ht]; refine (hτ.trans ?_).trans_lt hNρ; gcongr; norm_num)))).1
  have et : b * (τ * I) ^ 2 = ((-τ ^ 2 : ℝ) : ℂ) * b := by
    rw [mul_pow, I_sq]; push_cast; ring
  rw [ht, et] at h4
  simp only [sub_re, add_re, neg_re, re_ofReal_mul, I_re, mul_zero, neg_zero, zero_add] at h4
  have h5 : K * |τ| ≤ x / 320 := by
    calc K * |τ| ≤ K * (7 / N) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have h6 : K * |τ| ^ 3 ≤ x / 320 * τ ^ 2 := by
    rw [← sq_abs τ]
    calc _ = K * |τ| * |τ| ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg τ)]
private lemma satellite_far_contradiction {p p₀ x K r N τ s : ℝ}
    (hp : 0 ≤ p) (hp₀ : 0 < p₀) (hx : 0 < x) (hx1 : x ≤ 1) (hK : 1 ≤ K)
    (hr1 : 1 ≤ r) (hrN' : r ≤ N) (hs : 0 ≤ s)
    (hxp : 512 * K * x ≤ p₀) (hN : 6400 * K / (p₀ * x) ≤ N)
    (q2 : N ^ 2 * p ≤ p₀ * x / 128) (hτ : |τ| ≤ 7 / (N * r)) (s2 : s ≤ 2 * x / r ^ 2)
    (hp_upper : 0 ≤ p + -(p₀ / 8) * (x / (2 * r ^ 2)) + p₀ * x / 1152 * (|τ| + s)
      + K * (2 * |τ| ^ 2 + 2 * s ^ 2)) : False := by
  have hN0 : 0 < N := zero_lt_one.trans_le (hr1.trans hrN')
  have hN1 := hr1.trans hrN'
  -- multiply by `r²`
  have m1 : r ^ 2 * p ≤ p₀ * x / 128 := le_trans (by gcongr) q2
  have m2 : r ^ 2 * (p₀ * x / 1152 * (|τ| + s)) ≤ p₀ * x / 128 := by
    calc _ ≤ r ^ 2 * (p₀ * x / 1152 * (7 / (N * r) + 2 * x / r ^ 2)) := by gcongr
      _ = p₀ * x / 1152 * (7 * (r / N) + 2 * x) := by field_simp
      _ ≤ p₀ * x / 1152 * (7 * 1 + 2 * 1) := by gcongr; exact (div_le_one hN0).2 hrN'
      _ = _ := by ring
  have m3 : r ^ 2 * (-(p₀ / 8) * (x / (2 * r ^ 2))) = -(p₀ * x / 16) := by field_simp; ring
  have m4 : r ^ 2 * (K * (2 * |τ| ^ 2 + 2 * s ^ 2)) ≤ K * (98 / N) + 8 * K * x ^ 2 := by
    calc _ ≤ r ^ 2 * (K * (2 * (7 / (N * r)) ^ 2 + 2 * (2 * x / r ^ 2) ^ 2)) := by gcongr
      _ = K * (98 / N ^ 2) + 8 * K * x ^ 2 * (1 / r ^ 2) := by field_simp; ring
      _ ≤ K * (98 / N) + 8 * K * x ^ 2 * 1 := by
          gcongr
          · nlinarith
          · exact (div_le_one (by positivity)).2 (one_le_pow₀ hr1)
      _ = _ := by ring
  have m5 : K * (98 / N) ≤ p₀ * x / 64 := by
    rw [div_le_iff₀ (by positivity)] at hN
    rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have m6 := mul_nonneg (show 0 ≤ r ^ 2 by positivity) hp_upper
  have hpx : 0 < p₀ * x := by positivity
  have m7 : 8 * K * x ^ 2 ≤ p₀ * x / 64 := by
    calc 8 * K * x ^ 2 = 512 * K * x * x / 64 := by ring
      _ ≤ _ := by gcongr
  have m8 : r ^ 2 * (p + -(p₀ / 8) * (x / (2 * r ^ 2)) + p₀ * x / 1152 * (|τ| + s)
      + K * (2 * |τ| ^ 2 + 2 * s ^ 2)) = r ^ 2 * p + r ^ 2 * (-(p₀ / 8) * (x / (2 * r ^ 2)))
      + r ^ 2 * (p₀ * x / 1152 * (|τ| + s)) + r ^ 2 * (K * (2 * |τ| ^ 2 + 2 * s ^ 2)) := by ring
  rw [m8] at m6
  linarith only [m1, m2, m3, m4, m5, m6, m7, hpx]

/-- **Away from `1`**: the contradiction of the paper, with Hopf's lemma and the tangential
derivative made explicit. -/
lemma SatFun.far {c C A x₀ x ρ K p₀ : ℝ} {Z : ℂ → ℂ} (hZ : SatFun c C A x₀ Z) (hx : 0 < x)
    (hx0 : x ≤ x₀)
    (hA : A * x ≤ 1 / 2) (hx1 : x ≤ 1) (hK : 1 ≤ K) (hp₀ : 0 < p₀) (hxρ : x ≤ ρ / 4)
    (hxp : 512 * K * x ≤ p₀) {ζ D : ℂ}
    (hin : ∀ v : ℝ, 0 < v → v ≤ 1 → p₀ * v / 4 ≤ (Z (ζ * exp (-v : ℝ))).re)
    (h2 : ∀ t : ℂ, ‖t‖ < ρ → ‖Z (ζ * exp t) - (Z ζ + D * t)‖ ≤ K * ‖t‖ ^ 2)
    (hcirc : ∀ τ : ℝ, 0 ≤ (Z (ζ * exp (τ * I))).re)
    {N : ℕ} (hN : 6400 * K / (p₀ * x) ≤ N) (hNρ : 28 / N < ρ)
    {v τ' : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hvρ : v < ρ) (hvK : K * v ≤ p₀ / 16) (hτ' : 0 < τ')
        (hτρ : τ' < ρ)
    (hτK : K * τ' ≤ p₀ * x / 2304)
    (q1 : (Z ζ).re ≤ p₀ * v / 16) (q2 : N ^ 2 * (Z ζ).re ≤ p₀ * x / 128) (q3 : (Z ζ).re ≤ τ' * (p₀
        * x / 2304))
    {r : ℕ} {η : ℂ} {τ : ℝ} (hr : 2 ≤ r) (hrN : r ≤ N) (hη : IsPrimitiveRoot η r) (he : η =
        ζ * exp (τ * I))
    (hτ : |τ| ≤ 7 / (N * r)) : False := by
  have hK0 : 0 < K := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hN0 : (0 : ℝ) < N := hr0.trans_le hrN'
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hN1 : (1 : ℝ) ≤ N := hr1.trans hrN'
  set p := (Z ζ).re
  have hp : 0 ≤ p := by simpa using hcirc 0
  -- Hopf
  have hR : D.re ≤ -(p₀ / 8) := by
    have hn : ‖((-v : ℝ) : ℂ)‖ = v := by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hv.le]
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h2 (-v : ℝ) (by rw [hn]; exact hvρ)))).2
    rw [hn, mul_comm D] at h4
    simp only [sub_re, add_re, re_ofReal_mul] at h4
    have h5 := hin v hv hv1
    have hKv := mul_le_mul_of_nonneg_right hvK hv.le
    have h6 : v * D.re ≤ v * -(p₀ / 8) := by nlinarith only [h4, h5, q1, hKv]
    exact le_of_mul_le_mul_left h6 hv
  -- the tangential derivative
  have hT : ∀ σ : ℝ, |σ| < ρ → 0 ≤ p - σ * D.im + K * σ ^ 2 := fun σ hσ => by
    have hn : ‖(σ : ℂ) * I‖ = |σ| := by simp
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h2 (σ * I) (by rw [hn]; exact hσ)))).2
    have e : (D * (σ * I)).re = -(σ * D.im) := by simp [mul_comm]
    rw [hn, sq_abs] at h4
    simp only [sub_re, add_re, e] at h4
    linarith [hcirc σ]
  have hI : |D.im| ≤ p₀ * x / 1152 := by
    have a1 := hT τ' (by rwa [abs_of_pos hτ'])
    have a2 := hT (-τ') (by rwa [abs_neg, abs_of_pos hτ'])
    have a3 : K * τ' ^ 2 ≤ τ' * (p₀ * x / 2304) := by
      calc _ = τ' * (K * τ') := by ring
        _ ≤ _ := by gcongr
    have a4 : (-τ') ^ 2 = τ' ^ 2 := by ring
    rw [a4] at a2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hτ' <;> linarith only [a1, a2, a3, q3]
  obtain ⟨s, s1, s2, s3⟩ := hZ.sat' hx hx0 hA hr hη
  set t : ℂ := τ * I + s
  have ht : ‖t‖ ≤ |τ| + ‖s‖ := (norm_add_le _ _).trans (by simp)
  have hτN : |τ| ≤ 7 / N := hτ.trans (by gcongr; exact le_mul_of_one_le_right hN0.le hr1)
  have hsx : ‖s‖ ≤ 2 * x := s2.trans (div_le_self (by positivity) (one_le_pow₀ hr1))
  have htρ : ‖t‖ < ρ := by
    have : 7 / (N : ℝ) = 28 / N / 4 := by ring
    rw [this] at hτN
    linarith
  rw [he, mul_assoc, ← exp_add] at s3
  have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h2 t htρ))).2
  have et : (D * t).re = D.re * s.re - D.im * (τ + s.im) := by simp [t]
  simp only [sub_re, add_re, et] at h4
  have h5 : |D.im * (τ + s.im)| ≤ p₀ * x / 1152 * (|τ| + ‖s‖) := by
    rw [abs_mul]; gcongr
    exact (abs_add_le _ _).trans (by gcongr; exact abs_im_le_norm s)
  have h6 := (abs_le.1 h5).1
  have hsre : 0 ≤ s.re := le_trans (by positivity) s1
  have h7 : D.re * s.re ≤ -(p₀ / 8) * (x / (2 * r ^ 2)) :=
    (mul_le_mul_of_nonneg_right hR hsre).trans (mul_le_mul_of_nonpos_left s1 (by linarith))
  have h8 : K * ‖t‖ ^ 2 ≤ K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2) := by
    gcongr
    have : ‖t‖ ^ 2 ≤ (|τ| + ‖s‖) ^ 2 := by gcongr
    nlinarith only [this, sq_nonneg (|τ| - ‖s‖)]
  have hp_upper : 0 ≤ p + -(p₀ / 8) * (x / (2 * r ^ 2))
      + p₀ * x / 1152 * (|τ| + ‖s‖) + K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2) := by
    linarith only [s3, h4, h6, h7, h8]
  exact satellite_far_contradiction hp hp₀ hx hx1 hK hr1 hrN' (norm_nonneg s) hxp hN q2 hτ s2
    hp_upper

/-- **The last inequality of (5.3)**: `Re Z ≥ c_V (1 - Re μ)` for `|μ| ≤ 1`, with `c_V` depending
only on the bounds.
The paper argues by compactness; this proof is direct, and `c_V` could be made explicit. -/
theorem re_lower {c C A x₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hx₀ : 0 < x₀) :
    ∃ cV : ℝ, 0 < cV ∧ ∀ Z, SatFun c C A x₀ Z → ∀ μ : ℂ, ‖μ‖ ≤ 1 → cV * (1 - μ.re) ≤ (Z μ).re := by
  obtain ⟨ρ, K, hρ, hρ1, hK, HE⟩ := SatFun.expand (A := A) (x₀ := x₀) hc hC
  obtain ⟨p₀, hp₀, HI⟩ := SatFun.inner (A := A) (x₀ := x₀) hc hC
  have hK0 : 0 < K := by linarith
  -- `x`
  obtain ⟨x, hx, hx0, hxA, hxρ, hxp⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ x₀ ∧ A * x ≤ 1 / 2 ∧ x ≤ ρ / 4 ∧ 512 *
      K * x ≤ p₀ := by
    refine ⟨min (min x₀ (1 / (2 * (1 + A)))) (min (ρ / 4) (p₀ / (512 * K))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · calc _ ≤ A * (1 / (2 * (1 + A))) := by gcongr; exact (min_le_left _ _).trans (min_le_right _
        _)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · calc _ ≤ 512 * K * (p₀ / (512 * K)) := by gcongr; exact (min_le_right _ _).trans (min_le_right
      _ _)
        _ = p₀ := by field_simp
  have hx1 : x ≤ 1 := by linarith
  -- `N`
  obtain ⟨N, hN⟩ := exists_nat_ge (4000 * K / x + 6400 * K / (p₀ * x) + 29 / ρ + 2)
  have b1 : 0 < 4000 * K / x := by positivity
  have b2 : 0 < 6400 * K / (p₀ * x) := by positivity
  have b3 : 0 < 29 / ρ := by positivity
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNρ : 28 / (N : ℝ) < ρ := by
    rw [div_lt_iff₀ hN0]
    have : 29 / ρ ≤ N := by linarith
    rw [div_le_iff₀ hρ] at this; linarith
  have hNρ' : 9 / (N : ℝ) < ρ := lt_of_le_of_lt (by gcongr; norm_num) hNρ
  -- `v` and `τ'`
  set v := p₀ * ρ / (16 * K * (1 + p₀))
  have hv : 0 < v := by positivity
  have hvK : K * v ≤ p₀ / 16 := by
    have : K * v = p₀ / 16 * (ρ / (1 + p₀)) := by simp only [v]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hvρ : v < ρ := by
    simp only [v]; rw [div_lt_iff₀ (by positivity)]
    have : 1 + p₀ ≤ 16 * K * (1 + p₀) := le_mul_of_one_le_left (by positivity) (by linarith)
    nlinarith
  have hpx : 0 < p₀ * x := by positivity
  set τ' := min (ρ / 2) (p₀ * x / (2304 * K))
  have hτ' : 0 < τ' := by positivity
  have hτK : K * τ' ≤ p₀ * x / 2304 := by
    calc _ ≤ K * (p₀ * x / (2304 * K)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set p₁ := min (p₀ * v / 16) (min (p₀ * x / 128 / N ^ 2) (τ' * (p₀ * x / 2304)))
  have hp₁ : 0 < p₁ := by positivity
  refine ⟨min (p₁ / 2) (x / 160), by positivity, fun Z hZ => ?_⟩
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 + c) := closedBall_subset_ball (by linarith)
  have hcirc0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ (Z ζ).re := fun ζ hζ => by
    have h1 : ζ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; simp [hζ]
    have h2 : ContinuousOn Z (closure (ball 0 1)) := by
      rw [closure_ball _ one_ne_zero]; exact hZ.diff.continuousOn.mono hcl
    exact le_on_closure (f := fun _ => (0 : ℝ)) (fun w hw => (hZ.pos w hw).le) continuousOn_const
      (continuous_re.comp_continuousOn h2) h1
  -- the circle
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → min (p₁ / 2) (x / 160) * (1 - ζ.re) ≤ (Z ζ).re := by
    intro ζ hζ
    have hre := abs_le.1 ((abs_re_le_norm ζ).trans hζ.le)
    obtain ⟨r, η, τ, hr1, hrN, hη, he, hτ⟩ := dirichlet hζ (by omega : 0 < N)
    obtain ⟨D, b, -, -, -, h2, -⟩ := HE Z hZ ζ hζ
    by_cases hr : r = 1
    · subst hr
      obtain ⟨D', b', -, hb', hD', -, h3⟩ := HE Z hZ 1 (by simp)
      have hη1 : η = 1 := by simpa using hη
      have hζ' : ζ = exp (((-τ : ℝ) : ℂ) * I) := by
        rw [hη1] at he
        push_cast
        rw [neg_mul, exp_neg]
        exact eq_inv_of_mul_eq_one_left he.symm
      have h4 := hZ.near_one hx hx0 hxA hx1 hK hb' (fun t ht => by
        have := h3 t ht
        rwa [hD' rfl, hZ.one, one_mul, zero_add, neg_one_mul] at this) hN2 (by linarith)
            hNρ' (τ := -τ)
        (by rw [abs_neg]; simpa using hτ)
      rw [← hζ'] at h4
      have h5 : ζ.re = Real.cos τ := by rw [hζ', exp_ofReal_mul_I_re, Real.cos_neg]
      have h6 := Real.one_sub_sq_div_two_le_cos (x := τ)
      calc _ ≤ x / 160 * (1 - ζ.re) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ ≤ x / 160 * (τ ^ 2 / 2) := by gcongr; rw [h5]; linarith
        _ ≤ _ := by rw [neg_sq] at h4; linarith
    · by_contra hlt
      push Not at hlt
      have hp : (Z ζ).re ≤ p₁ := by
        refine hlt.le.trans ?_
        calc _ ≤ p₁ / 2 * 2 := mul_le_mul (min_le_left _ _) (by linarith) (by linarith)
              (by positivity)
          _ = _ := by ring
      refine hZ.far hx hx0 hxA hx1 hK hp₀ hxρ hxp ((HI Z hZ).2 ζ hζ) h2 (fun σ => hcirc0 _ (by
        rw [norm_mul, hζ, one_mul, norm_exp_ofReal_mul_I])) (by linarith) hNρ hv (by linarith)
            hvρ hvK hτ'
        ((min_le_left _ _).trans_lt (by linarith)) hτK (hp.trans (min_le_left _ _)) ?_
        (hp.trans ((min_le_right _ _).trans (min_le_right _ _))) (by omega) hrN hη he hτ
      have := hp.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ (by positivity), mul_comm] at this
  -- harmonic comparison
  intro μ hμ
  set a := min (p₁ / 2) (x / 160)
  have hd : Differentiable ℂ fun w : ℂ => (a : ℂ) * (1 - w) := by fun_prop
  have hdc : DiffContOnCl ℂ (fun w => exp (a * (1 - w) - Z w)) (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ one_ne_zero]
    exact (hd.differentiableOn.sub (hZ.diff.mono hcl)).cexp
  have hre : ∀ w : ℂ, ‖exp (a * (1 - w) - Z w)‖ = Real.exp (a * (1 - w.re) - (Z w).re) :=
      fun w => by
    rw [Complex.norm_exp, sub_re, re_ofReal_mul, sub_re, one_re]
  have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := 1) (fun w hw => by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [hre, Real.exp_le_one_iff]; linarith [hcirc w hw]) (z := μ) (by
      rw [closure_ball _ one_ne_zero]; simpa using hμ)
  rw [hre, Real.exp_le_one_iff] at this
  linarith

/-! ## 2. The speed of the multipliers (Ahlfors) -/

/--
**Ahlfors' lemma at a maximum point.** If `|h| (r² - |μ - a|²) / (1 - |v|²)` has a local maximum
at `μ₀`, where
`h(μ₀) ≠ 0`, then the pullback of the hyperbolic density by `v` is at most the hyperbolic density
of `D(a, r)`
at `μ₀`. This replaces the comparison of Laplacians. -/
lemma ahlfors_local {v h : ℂ → ℂ} {a μ₀ : ℂ} {r : ℝ} (hr : 0 < r) (hμ : μ₀ ∈ ball a r)
    (hv : AnalyticAt ℂ v μ₀) (hh : AnalyticAt ℂ h μ₀) (hv1 : ‖v μ₀‖ < 1) (h0 : h μ₀ ≠ 0)
    (hmax :
      ∀ᶠ μ in 𝓝 μ₀,
        ‖h μ‖ * (r ^ 2 - ‖μ - a‖ ^ 2) / (1 - ‖v μ‖ ^ 2) ≤
          ‖h μ₀‖ * (r ^ 2 - ‖μ₀ - a‖ ^ 2) / (1 - ‖v μ₀‖ ^ 2)) :
    ‖deriv v μ₀‖ * (r ^ 2 - ‖μ₀ - a‖ ^ 2) ≤ r * (1 - ‖v μ₀‖ ^ 2) :=
  by
  set c := starRingEnd ℂ
  set w₀ := μ₀ - a
  set v₀ := v μ₀
  have hw₀ : ‖w₀‖ < r := by rwa [mem_ball_iff_norm] at hμ
  have hR : 0 < r ^ 2 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
  have hS : 0 < 1 - ‖v₀‖ ^ 2 := by nlinarith [norm_nonneg v₀]
  have id1 :
    ∀ w : ℂ,
      (r ^ 2 - ‖w₀‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2) =
        ‖(r : ℂ) ^ 2 - c w₀ * w‖ ^ 2 - r ^ 2 * ‖w - w₀‖ ^ 2 :=
    fun w => by
    simp only [Complex.sq_norm, normSq_apply]
    simp [c, sq]; ring
  have id2 : ∀ w : ℂ, (1 - ‖v₀‖ ^ 2) * (1 - ‖w‖ ^ 2) = ‖1 - c v₀ * w‖ ^ 2 - ‖w - v₀‖ ^ 2 :=
    fun w => by
    simp only [Complex.sq_norm, normSq_apply]
    simp [c]; ring
  have n1 : ‖(r : ℂ) ^ 2 - c w₀ * w₀‖ = r ^ 2 - ‖w₀‖ ^ 2 :=
    by
    have := id1 w₀
    rw [sub_self, norm_zero] at this
    have h2 : ‖(r : ℂ) ^ 2 - c w₀ * w₀‖ ^ 2 = (r ^ 2 - ‖w₀‖ ^ 2) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hR.le).1 h2
  have n2 : ‖1 - c v₀ * v₀‖ = 1 - ‖v₀‖ ^ 2 :=
    by
    have := id2 v₀
    rw [sub_self, norm_zero] at this
    have h2 : ‖1 - c v₀ * v₀‖ ^ 2 = (1 - ‖v₀‖ ^ 2) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hS.le).1 h2
  have hQ0 : 1 - c v₀ * v₀ ≠ 0 := norm_pos_iff.1 (by rw [n2]; exact hS)
  set H : ℂ → ℂ := fun μ => h μ * ((r : ℂ) ^ 2 - c w₀ * (μ - a)) ^ 2 / (1 - c v₀ * v μ) ^ 2
  have hHa : AnalyticAt ℂ H μ₀ :=
    by
    refine (hh.mul ?_).div ?_ (pow_ne_zero 2 hQ0)
    · exact
        (analyticAt_const.sub
              (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).pow
          2
    · exact
        (analyticAt_const.sub (analyticAt_const.mul hv)).pow
          2
            -- the maximum principle for `H`
  have hfreq : ∃ᶠ μ in 𝓝[≠] μ₀, ‖H μ₀‖ ≤ ‖H μ‖ :=
    by
    intro hcon
    have h1 : IsLocalMax (norm ∘ H) μ₀ :=
      by
      have h2 := eventually_nhdsWithin_iff.1 hcon
      filter_upwards [h2] with μ h3
      by_cases h4 : μ = μ₀
      · rw [h4]
      · exact (not_le.1 (h3 h4)).le
    have h2 :=
      Complex.eventually_eq_of_isLocalMax_norm
        (hHa.eventually_analyticAt.mono fun _ h => h.differentiableAt) h1
    obtain ⟨μ, h3, h4⟩ := (hcon.and (h2.filter_mono nhdsWithin_le_nhds)).exists
    exact h3 (show ‖H μ₀‖ ≤ ‖H μ‖ by rw [h4])
  have hvc := hv.continuousAt
  have hball : ∀ᶠ μ in 𝓝 μ₀, μ ∈ ball a r := isOpen_ball.mem_nhds hμ
  have hv1' : ∀ᶠ μ in 𝓝 μ₀, ‖v μ‖ < 1 := hvc.norm.eventually (gt_mem_nhds hv1)
  have hh' : ∀ᶠ μ in 𝓝 μ₀, h μ ≠ 0 := hh.continuousAt.eventually_ne h0
  have hslope :
    ∃ᶠ μ in 𝓝[≠] μ₀,
      ‖(r : ℂ) ^ 2 - c w₀ * (μ - a)‖ * ‖slope v μ₀ μ‖ ≤ r * ‖1 - c v₀ * v μ‖ :=
    by
    have hall :=
      (hmax.and (hball.and (hv1'.and hh'))).filter_mono (nhdsWithin_le_nhds (s := { μ₀ }ᶜ))
    refine (hfreq.and_eventually (hall.and self_mem_nhdsWithin)).mono ?_
    rintro μ ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩
    have hne : 0 < ‖μ - μ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h6)
    set w := μ - a
    have hw : ‖w‖ < r := by rwa [mem_ball_iff_norm] at h3
    have hrw : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hsv : 0 < 1 - ‖v μ‖ ^ 2 := by nlinarith [norm_nonneg (v μ)]
    have hh1 : 0 < ‖h μ‖ := norm_pos_iff.2 h5
    have i1 := id1 w
    have i2 := id2 (v μ)
    have hQ : 0 < ‖1 - c v₀ * v μ‖ ^ 2 := by
      nlinarith [mul_pos hS hsv, sq_nonneg ‖v μ - v₀‖]
    have e1 : ‖H μ‖ = ‖h μ‖ * ‖(r : ℂ) ^ 2 - c w₀ * w‖ ^ 2 / ‖1 - c v₀ * v μ‖ ^ 2 := by
      simp only [H, norm_div, norm_mul, norm_pow]; rfl
    have e2 : ‖H μ₀‖ = ‖h μ₀‖ * (r ^ 2 - ‖w₀‖ ^ 2) ^ 2 / (1 - ‖v₀‖ ^ 2) ^ 2 :=
      by
      have : ‖H μ₀‖ = ‖h μ₀‖ * ‖(r : ℂ) ^ 2 - c w₀ * w₀‖ ^ 2 / ‖1 - c v₀ * v₀‖ ^ 2 := by
        simp only [H, norm_div, norm_mul, norm_pow]; rfl
      rw [this, n1, n2]
    rw [e1, e2] at h1
    set P := ‖(r : ℂ) ^ 2 - c w₀ * w‖
    set Q := ‖1 - c v₀ * v μ‖
    set R := r ^ 2 - ‖w₀‖ ^ 2
    set S :=
      1 -
        ‖v₀‖ ^
          2
            -- combine
    have h7 : ‖h μ‖ * (r ^ 2 - ‖w‖ ^ 2) / (1 - ‖v μ‖ ^ 2) * R / S ≤ ‖h μ‖ * P ^ 2 / Q ^ 2 :=
      by
      refine le_trans ?_ h1
      calc
        _ ≤ ‖h μ₀‖ * R / S * R / S := by gcongr
        _ = _ := by field_simp
    have h8 : (R * (r ^ 2 - ‖w‖ ^ 2)) * Q ^ 2 ≤ P ^ 2 * (S * (1 - ‖v μ‖ ^ 2)) :=
      by
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hQ] at h7
      refine le_of_mul_le_mul_left ?_ hh1
      calc
        _ = ‖h μ‖ * (r ^ 2 - ‖w‖ ^ 2) * R * Q ^ 2 := by ring
        _ ≤ _ := h7
        _ = _ := by ring
    rw [i1, i2] at h8
    have h9 : (P * ‖v μ - v₀‖) ^ 2 ≤ (r * ‖w - w₀‖ * Q) ^ 2 := by nlinarith
    have h10 := (sq_le_sq₀ (by positivity) (by positivity)).1 h9
    have e3 : w - w₀ = μ - μ₀ := by simp only [w, w₀]; ring
    rw [e3] at h10
    rw [slope_def_module, norm_smul, norm_inv]
    refine le_of_mul_le_mul_right ?_ hne
    calc
      _ = P * ‖v μ - v₀‖ := by field_simp; rfl
      _ ≤ _ := h10
      _ = _ := by ring
  have t1 :
    Tendsto (fun μ => ‖(r : ℂ) ^ 2 - c w₀ * (μ - a)‖ * ‖slope v μ₀ μ‖) (𝓝[≠] μ₀)
      (𝓝 (‖(r : ℂ) ^ 2 - c w₀ * (μ₀ - a)‖ * ‖deriv v μ₀‖)) :=
    by
    refine
      Tendsto.mul ?_ (hasDerivAt_iff_tendsto_slope.1 hv.differentiableAt.hasDerivAt).norm
    exact
      ((by fun_prop : Continuous fun μ : ℂ => ‖(r : ℂ) ^ 2 - c w₀ * (μ - a)‖).tendsto
            μ₀).mono_left
        nhdsWithin_le_nhds
  have t2 : Tendsto (fun μ => r * ‖1 - c v₀ * v μ‖) (𝓝[≠] μ₀) (𝓝 (r * ‖1 - c v₀ * v₀‖)) :=
    ((continuousAt_const.sub (continuousAt_const.mul hvc)).norm.const_mul
          r).tendsto.mono_left
      nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto_of_frequently t1 t2 hslope
  have e : μ₀ - a = w₀ := rfl
  rw [e, n1, n2] at this
  linarith

/-! ### The family of periodic points -/

/-- The iterate as a function of the parameter and the point. -/
def J (n : ℕ) (p : ℂ × ℂ) : ℂ := (f p.1)^[n] p.2

/-- The multiplier of `(f c)^[n]` at `z`. -/
noncomputable def m (n : ℕ) (c z : ℂ) : ℂ := deriv (f c)^[n] z

lemma contDiff_J (n : ℕ) : ContDiff ℂ ⊤ (J n) := by
  unfold J
  induction n with
  | zero => simpa using contDiff_snd
  | succ n ih => simp_rw [Function.iterate_succ_apply', f]; exact (ih.pow 2).add contDiff_fst

lemma differentiable_J (n : ℕ) : Differentiable ℂ (J n) := (contDiff_J n).differentiable (by simp)

lemma hasDerivAt_iter (n : ℕ) (c z : ℂ) :
    HasDerivAt (f c)^[n] (fderiv ℂ (J n) (c, z) (0, 1)) z :=
  by
  have h1 : HasDerivAt (fun w : ℂ => (c, w)) ((0 : ℂ), (1 : ℂ)) z :=
    (hasDerivAt_const z c).prodMk (hasDerivAt_id z)
  exact ((differentiable_J n (c, z)).hasFDerivAt).comp_hasDerivAt z h1

lemma m_eq (n : ℕ) (c z : ℂ) : m n c z = fderiv ℂ (J n) (c, z) (0, 1) :=
  (hasDerivAt_iter n c z).deriv

lemma contDiff_m (n : ℕ) : ContDiff ℂ ⊤ fun p : ℂ × ℂ => m n p.1 p.2 := by
  simp_rw [m_eq]
  exact ((contDiff_J n).fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

/-- `(u - 1)² du/dc` on a branch of periodic points, as a polynomial in the parameter and the point:
`(u-1) [(u-1) G_{zc} - G_{zz} G_c]` with `G = f_c^n(z) - z`. -/
noncomputable def g (n : ℕ) (p : ℂ × ℂ) : ℂ := (m n p.1 p.2 - 1) *
  ((m n p.1 p.2 - 1) * fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) p (1, 0) -
    fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) p (0, 1) * fderiv ℂ (J n) p (1, 0))

lemma continuous_g (n : ℕ) : Continuous (g n) := by
  have h1 := (contDiff_m n).continuous
  have h2 : Continuous fun p => fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) p :=
    (contDiff_m n).continuous_fderiv (by simp)
  have h3 : Continuous fun p => fderiv ℂ (J n) p := (contDiff_J n).continuous_fderiv (by simp)
  unfold g
  have h1' := h1.sub (continuous_const (y := (1 : ℂ)))
  exact h1'.mul ((h1'.mul (h2.clm_apply continuous_const)).sub
    ((h2.clm_apply continuous_const).mul (h3.clm_apply continuous_const)))

lemma split_pair (L : ℂ × ℂ →L[ℂ] ℂ) (x y : ℂ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have : ((x, y) : ℂ × ℂ) = x • ((1 : ℂ), (0 : ℂ)) + y • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The displayed formula for `(u-1)² u'` in the proof of Lemma 5.3. -/
lemma branch_deriv {n : ℕ} {ψ φ : ℂ → ℂ} {μ : ℂ} (hψ : DifferentiableAt ℂ ψ μ)
    (hφ : DifferentiableAt ℂ φ μ) (hroot : ∀ᶠ ν in 𝓝 μ, (f (ψ ν))^[n] (φ ν) = φ ν) :
    (m n (ψ μ) (φ μ) - 1) ^ 2 * deriv (fun ν => m n (ψ ν) (φ ν)) μ =
      deriv ψ μ * g n (ψ μ, φ μ) :=
  by
  have hp := hψ.hasDerivAt.prodMk hφ.hasDerivAt
  have h1 := ((differentiable_J n (ψ μ, φ μ)).hasFDerivAt).comp_hasDerivAt μ hp
  have h2 : HasDerivAt φ (fderiv ℂ (J n) (ψ μ, φ μ) (deriv ψ μ, deriv φ μ)) μ :=
    h1.congr_of_eventuallyEq (hroot.mono fun ν h => h.symm)
  have h3 := h2.deriv
  rw [split_pair, ← m_eq] at h3
  have h4 :=
    ((((contDiff_m n).differentiable (by simp)) (ψ μ, φ μ)).hasFDerivAt).comp_hasDerivAt μ
      hp
  have h5 : deriv (fun ν => m n (ψ ν) (φ ν)) μ = _ := h4.deriv
  rw [h5, split_pair]
  unfold g
  simp only
  linear_combination
    -(m n (ψ μ) (φ μ) - 1) * (fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) (ψ μ, φ μ) (0, 1)) *
      h3

/--
The implicit function theorem at a simple periodic point: existence and uniqueness of the branch.
-/
lemma simple_root {n : ℕ} {ψ : ℂ → ℂ} {μ₀ z₀ : ℂ} (hψ : AnalyticAt ℂ ψ μ₀)
    (h0 : (f (ψ μ₀))^[n] z₀ = z₀) (h1 : m n (ψ μ₀) z₀ ≠ 1) :
    ∃ φ : ℂ → ℂ,
      AnalyticAt ℂ φ μ₀ ∧
        φ μ₀ = z₀ ∧
          (∀ᶠ μ in 𝓝 μ₀, (f (ψ μ))^[n] (φ μ) = φ μ) ∧
            ∀ᶠ p in 𝓝 (μ₀, z₀), (f (ψ p.1))^[n] p.2 = p.2 → φ p.1 = p.2 :=
  by
  set H : ℂ × ℂ → ℂ := fun p => J n (ψ p.1, p.2) - p.2
  have hH : ContDiffAt ℂ ⊤ H (μ₀, z₀) :=
    by
    have e1 : ContDiffAt ℂ ⊤ (fun p : ℂ × ℂ => (ψ p.1, p.2)) (μ₀, z₀) :=
      (ContDiffAt.comp (μ₀, z₀) (g := ψ) (f := Prod.fst) hψ.contDiffAt
            contDiffAt_fst).prodMk
        contDiffAt_snd
    exact
      (ContDiffAt.comp (μ₀, z₀) (g := J n) (contDiff_J n).contDiffAt e1).sub contDiffAt_snd
  have hd : HasDerivAt (fun z => H (μ₀, z)) (m n (ψ μ₀) z₀ - 1) z₀ := by
    rw [m_eq]; exact (hasDerivAt_iter n (ψ μ₀) z₀).sub (hasDerivAt_id' _)
  have hd2 : HasFDerivAt (fun z => H (μ₀, z)) (fderiv ℂ H (μ₀, z₀) ∘L .inr ℂ ℂ ℂ) z₀ :=
    (hH.differentiableAt (by simp)).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right μ₀ z₀)
  have hinv : (fderiv ℂ H (μ₀, z₀) ∘L .inr ℂ ℂ ℂ).IsInvertible :=
    by
    rw [hd2.unique hd.hasFDerivAt]
    refine
      ⟨ContinuousLinearEquiv.unitsEquivAut ℂ
          (Units.mk0 (m n (ψ μ₀) z₀ - 1) (sub_ne_zero.2 h1)),
        ?_⟩
    ext; simp
  have e0 : H (μ₀, z₀) = 0 := sub_eq_zero.2 h0
  refine
    ⟨hH.implicitFunction (by simp) hinv,
      (hH.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
      hH.implicitFunction_apply_self (by simp) hinv, ?_, ?_⟩
  · filter_upwards [hH.eventually_apply_implicitFunction (by simp) hinv] with μ h
    rw [e0] at h; exact sub_eq_zero.1 h
  · filter_upwards [hH.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with p h hp
    rw [e0] at h
    exact h.1 (sub_eq_zero.2 hp)

lemma analyticAt_m {n : ℕ} {ψ φ : ℂ → ℂ} {μ : ℂ} (hψ : AnalyticAt ℂ ψ μ) (hφ : AnalyticAt ℂ φ μ) :
    AnalyticAt ℂ (fun ν => m n (ψ ν) (φ ν)) μ :=
  AnalyticAt.comp (g := fun p : ℂ × ℂ => m n p.1 p.2) (f := fun ν => (ψ ν, φ ν))
    ((contDiff_m n).contDiffAt (x := (ψ μ, φ μ))).analyticAt (hψ.prod hφ)

/-- Periodic points are bounded in terms of the parameter. -/
lemma periodic_le {c z : ℂ} {n : ℕ} (hn : 0 < n) (hz : (f c)^[n] z = z) {B : ℝ} (hB : 3 ≤ B)
    (hc : ‖c‖ ≤ B) : ‖z‖ ≤ B := by
  by_contra h
  push Not at h
  have h1 := escape (r := 2) (by norm_num) (hc.trans h.le) (by linarith) n
  rw [hz] at h1
  have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ (by norm_num) hn.ne'
  nlinarith [norm_nonneg z]

/--
**A limit of points of exact period `n` is a point of exact period `n` or a multiple root.**
-/
lemma period_of_closure {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {E : Set (ℂ × ℂ)}
    (hE : ∀ p ∈ E, minimalPeriod (f (ψ p.1)) p.2 = n) {μ₀ z₀ : ℂ}
    (hp : (μ₀, z₀) ∈ closure E) (hψ : AnalyticAt ℂ ψ μ₀) (h0 : (f (ψ μ₀))^[n] z₀ = z₀)
    (h1 : m n (ψ μ₀) z₀ ≠ 1) : minimalPeriod (f (ψ μ₀)) z₀ = n :=
  by
  obtain ⟨φ, -, -, -, hu⟩ := simple_root hψ h0 h1
  set d := minimalPeriod (f (ψ μ₀)) z₀
  have hd : d ∣ n := IsPeriodicPt.minimalPeriod_dvd h0
  by_contra hne
  have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hfix : (f (ψ μ₀))^[d] z₀ = z₀ := iterate_minimalPeriod
  have hcont :
    Tendsto (fun p : ℂ × ℂ => (p.1, (f (ψ p.1))^[d] p.2)) (𝓝 (μ₀, z₀)) (𝓝 (μ₀, z₀)) :=
    by
    have : ContinuousAt (fun p : ℂ × ℂ => (p.1, J d (ψ p.1, p.2))) (μ₀, z₀) :=
      by
      refine continuousAt_fst.prodMk ?_
      refine ContinuousAt.comp (g := J d) (contDiff_J d).continuous.continuousAt ?_
      exact
        (ContinuousAt.comp (g := ψ) (f := Prod.fst) hψ.continuousAt continuousAt_fst).prodMk
          continuousAt_snd
    have h2 := this.tendsto
    simp only [J, hfix] at h2
    exact h2
  obtain ⟨p, hpE, h2, h3⟩ :=
    (mem_closure_iff_frequently.1 hp).and_eventually
        (hu.and (hcont.eventually hu)) |>.exists
  have hpn : (f (ψ p.1))^[n] p.2 = p.2 := by
    have := iterate_minimalPeriod (f := f (ψ p.1)) (x := p.2); rwa [hE p hpE] at this
  have h4 := h2 hpn
  have h5 :=
    h3
      (by
        change (f (ψ p.1))^[n] ((f (ψ p.1))^[d] p.2) = (f (ψ p.1))^[d] p.2
        rw [← iterate_add_apply, add_comm, iterate_add_apply, hpn])
  have h6 : IsPeriodicPt (f (ψ p.1)) d p.2 :=
    by
    change (f (ψ p.1))^[d] p.2 = p.2
    exact h5.symm.trans h4
  have := h6.minimalPeriod_le hd0
  rw [hE p hpE] at this
  omega

/-- `φ` is a holomorphic branch of points of exact period `n` over `U`. -/
structure Branch (ψ : ℂ → ℂ) (n : ℕ) (U : Set ℂ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ U
  per : ∀ μ ∈ U, minimalPeriod (f (ψ μ)) (φ μ) = n

lemma fix_of_period {c z : ℂ} {n : ℕ} (h : minimalPeriod (f c) z = n) : (f c)^[n] z = z := by
  rw [← h]; exact iterate_minimalPeriod

/-- Near a simple point of exact period `n` there is a branch of points of exact period `n`.
-/
lemma exists_branch_near {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {μ₀ z₀ : ℂ}
    (hψ : AnalyticAt ℂ ψ μ₀) (h0 : minimalPeriod (f (ψ μ₀)) z₀ = n)
    (h1 : m n (ψ μ₀) z₀ ≠ 1) :
    ∃ φ : ℂ → ℂ,
      AnalyticAt ℂ φ μ₀ ∧ φ μ₀ = z₀ ∧ ∀ᶠ μ in 𝓝 μ₀, minimalPeriod (f (ψ μ)) (φ μ) = n :=
  by
  obtain ⟨φ, h2, h3, h4, -⟩ := simple_root hψ (fix_of_period h0) h1
  refine ⟨φ, h2, h3, ?_⟩
  have h5 : ∀ᶠ μ in 𝓝 μ₀, ∀ d ∈ Finset.Ico 1 n, (f (ψ μ))^[d] (φ μ) ≠ φ μ :=
    by
    refine (Finset.eventually_all _).2 fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    have hc : ContinuousAt (fun μ => J d (ψ μ, φ μ) - φ μ) μ₀ :=
      (ContinuousAt.comp (g := J d) (contDiff_J d).continuous.continuousAt
            (hψ.continuousAt.prodMk h2.continuousAt)).sub
        h2.continuousAt
    have hne : J d (ψ μ₀, φ μ₀) - φ μ₀ ≠ 0 := fun h =>
      by
      rw [h3] at h
      have h6 : IsPeriodicPt (f (ψ μ₀)) d z₀ := sub_eq_zero.1 h
      have := h6.minimalPeriod_le hd.1
      omega
    exact (hc.eventually_ne hne).mono fun μ h h' => h (sub_eq_zero.2 h')
  filter_upwards [h4, h5] with μ h6 h7
  have hp : IsPeriodicPt (f (ψ μ)) n (φ μ) := h6
  by_contra hne
  have hlt : minimalPeriod (f (ψ μ)) (φ μ) < n :=
    lt_of_le_of_ne (hp.minimalPeriod_le hn) hne
  exact h7 _ (Finset.mem_Ico.2 ⟨hp.minimalPeriod_pos hn, hlt⟩) iterate_minimalPeriod

/--
`T` is the paper's `σ / λ`, up to the bounded factor `|1 - ε² v|²` and constants, as a function of
the pair
(parameter, point). -/
noncomputable def T (n : ℕ) (ψ : ℂ → ℂ) (ε r : ℝ) (a : ℂ) (p : ℂ × ℂ) : ℝ :=
  ‖deriv ψ p.1 * g n (ψ p.1, p.2)‖ * ε ^ 6 / ‖m n (ψ p.1) p.2‖ ^ 4 *
      (r ^ 2 - ‖p.1 - a‖ ^ 2) /
    (1 - ε ^ 4 / ‖m n (ψ p.1) p.2‖ ^ 2)

lemma den_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {x : ℝ} (hx : ε ≤ x) : 0 < 1 - ε ^ 4 / x ^ 2 := by
  have hx0 : 0 < x := hε.trans_le hx
  rw [sub_pos, div_lt_one (by positivity)]
  calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
    _ < 1 * ε ^ 2 := by gcongr; exact pow_lt_one₀ hε.le hε1 two_ne_zero
    _ ≤ x ^ 2 := by rw [one_mul]; gcongr

lemma continuousAt_pair {ψ : ℂ → ℂ} {p : ℂ × ℂ} (hψ : ContinuousAt ψ p.1) :
    ContinuousAt (fun p : ℂ × ℂ => (ψ p.1, p.2)) p :=
  (ContinuousAt.comp (g := ψ) (f := Prod.fst) hψ continuousAt_fst).prodMk continuousAt_snd

lemma continuousAt_m {n : ℕ} {ψ : ℂ → ℂ} {p : ℂ × ℂ} (hψ : ContinuousAt ψ p.1) :
    ContinuousAt (fun p : ℂ × ℂ => m n (ψ p.1) p.2) p := by
  have h : Continuous fun p : ℂ × ℂ => m n p.1 p.2 := (contDiff_m n).continuous
  generalize m n = M at h ⊢
  exact (h.tendsto (ψ p.1, p.2)).comp (continuousAt_pair hψ)

lemma continuousAt_T {n : ℕ} {ψ : ℂ → ℂ} {ε r : ℝ} {a : ℂ} (hε : 0 < ε) (hε1 : ε < 1)
    {p : ℂ × ℂ} (hψ : AnalyticAt ℂ ψ p.1) (h1 : ε ≤ ‖m n (ψ p.1) p.2‖) :
    ContinuousAt (T n ψ ε r a) p :=
  by
  have h2 : ‖m n (ψ p.1) p.2‖ ≠ 0 := (hε.trans_le h1).ne'
  have h3 : ContinuousAt (fun p : ℂ × ℂ => deriv ψ p.1) p :=
    ContinuousAt.comp (g := deriv ψ) (f := Prod.fst) hψ.deriv.continuousAt continuousAt_fst
  have h4 : ContinuousAt (fun p : ℂ × ℂ => g n (ψ p.1, p.2)) p :=
    ContinuousAt.comp (g := g n) (continuous_g n).continuousAt
      (continuousAt_pair hψ.continuousAt)
  have h5 := (continuousAt_m (n := n) hψ.continuousAt).norm
  have h6 : ContinuousAt (fun p : ℂ × ℂ => r ^ 2 - ‖p.1 - a‖ ^ 2) p := by fun_prop
  have h7 : ContinuousAt (fun p : ℂ × ℂ => 1 - ε ^ 4 / ‖m n (ψ p.1) p.2‖ ^ 2) p :=
    continuousAt_const.sub (continuousAt_const.div (h5.pow 2) (pow_ne_zero 2 h2))
  exact
    ((((h3.mul h4).norm.mul continuousAt_const).div (h5.pow 4) (pow_ne_zero 4 h2)).mul
          h6).div
      h7 (den_pos hε hε1 h1).ne'

lemma norm_v {ε : ℝ} (hε : 0 < ε) (u : ℂ) : ‖(ε : ℂ) ^ 2 / u‖ ^ 2 = ε ^ 4 / ‖u‖ ^ 2 := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]; ring

/-- On a branch, with `v = ε² / u`, `T` is `|v'| |v - ε²|² (r² - |μ-a|²) / (1 - |v|²)`. -/
lemma T_branch {n : ℕ} {ψ φ : ℂ → ℂ} {ε : ℝ} {μ : ℂ} (hε : 0 < ε) (h1 : AnalyticAt ℂ ψ μ)
    (h2 : AnalyticAt ℂ φ μ) (h3 : ∀ᶠ ν in 𝓝 μ, minimalPeriod (f (ψ ν)) (φ ν) = n)
    (h5 : m n (ψ μ) (φ μ) ≠ 0) :
    ‖deriv ψ μ * g n (ψ μ, φ μ)‖ * ε ^ 6 / ‖m n (ψ μ) (φ μ)‖ ^ 4 =
      ‖deriv (fun ν => (ε : ℂ) ^ 2 / m n (ψ ν) (φ ν)) μ *
          ((ε : ℂ) ^ 2 / m n (ψ μ) (φ μ) - ε ^ 2) ^ 2‖ :=
  by
  have h4 := analyticAt_m (n := n) h1 h2
  have h6 :=
    branch_deriv h1.differentiableAt h2.differentiableAt
      (h3.mono fun ν h => fix_of_period h)
  have h7 :=
    ((hasDerivAt_const μ ((ε : ℂ) ^ 2)).fun_div h4.differentiableAt.hasDerivAt h5).deriv
  rw [← h6, h7]
  set u := m n (ψ μ) (φ μ)
  set u' := deriv (fun ν => m n (ψ ν) (φ ν)) μ
  have h8 :
    (0 * u - (ε : ℂ) ^ 2 * u') / u ^ 2 * ((ε : ℂ) ^ 2 / u - ε ^ 2) ^ 2 =
      -((ε : ℂ) ^ 6 * ((u - 1) ^ 2 * u') / u ^ 4) :=
    by field_simp; ring
  have h9 : ‖(ε : ℂ) ^ 6‖ = ε ^ 6 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
  rw [h8, norm_neg, norm_div, norm_mul (_ ^ 6), h9, norm_pow u]
  ring

/-- At a maximum over the closure of the set of pairs, `T ≤ 4 r`. -/
lemma T_max {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ψ : ℂ → ℂ} {a : ℂ}
    {r : ℝ} (hr : 0 < r) {μ₀ z₀ : ℂ} (hψ₀ : AnalyticAt ℂ ψ μ₀) (hμc : μ₀ ∈ closedBall a r)
    {E : Set (ℂ × ℂ)} (hE : ∀ p ∈ E, minimalPeriod (f (ψ p.1)) p.2 = n)
    (hE' : ∀ μ ∈ ball a r, ∀ z, minimalPeriod (f (ψ μ)) z = n → (μ, z) ∈ E)
    (hp : (μ₀, z₀) ∈ closure E) (hroot : (f (ψ μ₀))^[n] z₀ = z₀) (hm : ε ≤ ‖m n (ψ μ₀) z₀‖)
    (hmax : ∀ p ∈ E, T n ψ ε r a p ≤ T n ψ ε r a (μ₀, z₀)) : T n ψ ε r a (μ₀, z₀) ≤ 4 * r :=
  by
  by_contra hcon
  push Not at hcon
  have hm0 : 0 < ‖m n (ψ μ₀) z₀‖ := hε.trans_le hm
  have hTpos : 0 < T n ψ ε r a (μ₀, z₀) := by linarith
  have hg0 : deriv ψ μ₀ * g n (ψ μ₀, z₀) ≠ 0 := fun h => by simp [T, h] at hTpos
  have hR : 0 < r ^ 2 - ‖μ₀ - a‖ ^ 2 :=
    by
    have h1 : 0 ≤ r ^ 2 - ‖μ₀ - a‖ ^ 2 := by
      rw [mem_closedBall_iff_norm] at hμc; nlinarith [norm_nonneg (μ₀ - a)]
    refine h1.lt_of_ne fun h => ?_
    simp [T, ← h] at hTpos
  have hμb : μ₀ ∈ ball a r := by
    rw [mem_ball_iff_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
  have hm1 : m n (ψ μ₀) z₀ ≠ 1 := fun h => hg0 (by simp [g, h])
  have hper := period_of_closure hn hE hp hψ₀ hroot hm1
  obtain ⟨φ, hφ, hφ0, hφp⟩ := exists_branch_near hn hψ₀ hper hm1
  have hu : AnalyticAt ℂ (fun μ => m n (ψ μ) (φ μ)) μ₀ := analyticAt_m hψ₀ hφ
  have hune : m n (ψ μ₀) (φ μ₀) ≠ 0 := by rw [hφ0]; exact norm_pos_iff.1 hm0
  set v : ℂ → ℂ := fun μ => (ε : ℂ) ^ 2 / m n (ψ μ) (φ μ) with hvdef
  have hv : AnalyticAt ℂ v μ₀ := analyticAt_const.div hu hune
  have hh : AnalyticAt ℂ (fun μ => deriv v μ * (v μ - ε ^ 2) ^ 2) μ₀ :=
    hv.deriv.mul ((hv.sub analyticAt_const).pow 2)
  have hev :
    ∀ᶠ μ in 𝓝 μ₀,
      T n ψ ε r a (μ, φ μ) =
        ‖deriv v μ * (v μ - ε ^ 2) ^ 2‖ * (r ^ 2 - ‖μ - a‖ ^ 2) / (1 - ‖v μ‖ ^ 2) :=
    by
    filter_upwards [hψ₀.eventually_analyticAt, hφ.eventually_analyticAt,
      hφp.eventually_nhds, hu.continuousAt.eventually_ne hune] with μ h1 h2 h3 h5
    have h6 := T_branch hε h1 h2 h3 h5
    simp only [T, hvdef]
    rw [h6, norm_v hε]
  have hT0 := hev.self_of_nhds
  rw [hφ0] at hT0
  have hmem : ∀ᶠ μ in 𝓝 μ₀, (μ, φ μ) ∈ E :=
    by
    filter_upwards [isOpen_ball.mem_nhds hμb, hφp] with μ h1 h2
    exact hE' μ h1 _ h2
  have hv1 : 0 < 1 - ‖v μ₀‖ ^ 2 := by
    rw [hvdef]; simp only; rw [norm_v hε, hφ0]
    exact den_pos hε hε1 hm
  have hvlt : ‖v μ₀‖ < 1 := by nlinarith [norm_nonneg (v μ₀)]
  have hh0 : deriv v μ₀ * (v μ₀ - ε ^ 2) ^ 2 ≠ 0 := fun h' => by
    rw [hT0, h'] at hTpos
    simp at hTpos
  have hA :=
    ahlfors_local hr hμb hv hh hvlt hh0
      (by
        filter_upwards [hev, hmem] with μ h1 h2
        rw [← h1, ← hT0]; exact hmax _ h2)
  have h9 : ‖v μ₀ - ε ^ 2‖ ≤ 2 :=
    by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1.le
    linarith
  refine absurd hcon (not_lt.2 ?_)
  rw [hT0, div_le_iff₀ hv1, norm_mul, norm_pow]
  calc
    _ = ‖v μ₀ - ε ^ 2‖ ^ 2 * (‖deriv v μ₀‖ * (r ^ 2 - ‖μ₀ - a‖ ^ 2)) := by ring
    _ ≤ 2 ^ 2 * (r * (1 - ‖v μ₀‖ ^ 2)) := by gcongr
    _ = _ := by ring

/--
**The speed of the multipliers**, the bound `σ ≤ λ` of the proof of Lemma 5.3, for ALL points of
exact period
`n` at once, with a constant that does not depend on `n`, on their number, or on `ψ`. -/
theorem speed {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ψ : ℂ → ℂ} {a : ℂ}
    {r r₁ : ℝ} (hr : 0 < r) (hr1 : r < r₁) (hψ : DifferentiableOn ℂ ψ (ball a r₁))
    (hlow : ∀ μ ∈ ball a r₁, ∀ z, minimalPeriod (f (ψ μ)) z = n → ε ≤ ‖m n (ψ μ) z‖) :
    ∀ μ ∈ ball a r,
      ∀ z,
        minimalPeriod (f (ψ μ)) z = n →
          ‖deriv ψ μ * g n (ψ μ, z)‖ * ε ^ 6 / ‖m n (ψ μ) z‖ ^ 4 * (r ^ 2 - ‖μ - a‖ ^ 2) ≤
            4 * r :=
  by
  set E : Set (ℂ × ℂ) := {p | p.1 ∈ closedBall a r ∧ minimalPeriod (f (ψ p.1)) p.2 = n}
  have hsub : closedBall a r ⊆ ball a r₁ := closedBall_subset_ball hr1
  have hψa : ∀ μ ∈ ball a r₁, AnalyticAt ℂ ψ μ := fun μ hμ =>
    hψ.analyticAt (isOpen_ball.mem_nhds hμ)
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall a r).exists_bound_of_continuousOn (hψ.continuousOn.mono hsub)
  have hEsub : E ⊆ closedBall a r ×ˢ closedBall 0 (max 3 B) := fun p hp =>
    ⟨hp.1, by
      simpa using
        periodic_le hn (fix_of_period hp.2) (le_max_left _ _)
          ((hB _ hp.1).trans (le_max_right _ _))⟩
  have hKc : IsCompact (closedBall a r ×ˢ closedBall (0 : ℂ) (max 3 B)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hclsub : closure E ⊆ closedBall a r ×ˢ closedBall 0 (max 3 B) :=
    closure_minimal hEsub hKc.isClosed
  have hEc : IsCompact (closure E) := hKc.of_isClosed_subset isClosed_closure hclsub
  have hcl : ∀ p ∈ closure E, (f (ψ p.1))^[n] p.2 = p.2 ∧ ε ≤ ‖m n (ψ p.1) p.2‖ :=
    fun p hp =>
    by
    have hf : ∃ᶠ q in 𝓝 p, q ∈ E := mem_closure_iff_frequently.1 hp
    have hc := (hψa _ (hsub (hclsub hp).1)).continuousAt
    refine ⟨?_, ?_⟩
    · have hcJ : ContinuousAt (fun p : ℂ × ℂ => J n (ψ p.1, p.2) - p.2) p :=
        (ContinuousAt.comp (g := J n) (contDiff_J n).continuous.continuousAt
              (continuousAt_pair hc)).sub
          continuousAt_snd
      have h2 : ∃ᶠ q in 𝓝 p, J n (ψ q.1, q.2) - q.2 ∈ ({0} : Set ℂ) :=
        hf.mono fun q hq => sub_eq_zero.2 (fix_of_period hq.2)
      exact sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto h2 hcJ.tendsto)
    · exact
        ge_of_tendsto_of_frequently (continuousAt_m hc).norm.tendsto
          (hf.mono fun q hq => hlow _ (hsub hq.1) _ hq.2)
  intro μ hμ z hz
  have hmem : (μ, z) ∈ closure E := subset_closure ⟨ball_subset_closedBall hμ, hz⟩
  have h1 : T n ψ ε r a (μ, z) ≤ 4 * r :=
    by
    obtain ⟨p, hp, hmax⟩ :=
      hEc.exists_isMaxOn ⟨_, hmem⟩ (f := T n ψ ε r a)
        (fun p hp =>
          (continuousAt_T hε hε1 (hψa _ (hsub (hclsub hp).1))
              (hcl p hp).2).continuousWithinAt)
    refine (hmax hmem).trans ?_
    exact
      T_max hn hε hε1 hr (hψa _ (hsub (hclsub hp).1)) (hclsub hp).1
        (fun p (hp : p ∈ E) => hp.2) (fun μ hμ z hz => ⟨ball_subset_closedBall hμ, hz⟩) hp
        (hcl p hp).1 (hcl p hp).2 (fun q hq => hmax (subset_closure hq))
  have h2 := hlow μ (hsub (ball_subset_closedBall hμ)) z hz
  have h3 := den_pos hε hε1 h2
  have h4 : 0 ≤ r ^ 2 - ‖μ - a‖ ^ 2 := by
    rw [mem_ball_iff_norm] at hμ; nlinarith [norm_nonneg (μ - a)]
  refine le_trans ?_ h1
  exact le_div_self (by positivity) h3 (sub_le_self _ (by positivity))

/-! ## 3. Continuation of the periodic points -/

/-- `φ` is a holomorphic branch of fixed points of the `n`-th iterate over `U`. -/
structure Root (ψ : ℂ → ℂ) (n : ℕ) (U : Set ℂ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ U
  fix : ∀ μ ∈ U, (f (ψ μ))^[n] (φ μ) = φ μ

lemma Branch.root {ψ : ℂ → ℂ} {n : ℕ} {U : Set ℂ} {φ : ℂ → ℂ} (h : Branch ψ n U φ) : Root ψ n U φ :=
  ⟨h.diff, fun μ hμ => fix_of_period (h.per μ hμ)⟩

lemma Root.mono {ψ : ℂ → ℂ} {n : ℕ} {U V : Set ℂ} {φ : ℂ → ℂ} (h : Root ψ n U φ)
    (hV : V ⊆ U) : Root ψ n V φ :=
  ⟨h.diff.mono hV, fun μ hμ => h.fix μ (hV hμ)⟩

lemma Branch.mono {ψ : ℂ → ℂ} {n : ℕ} {U V : Set ℂ} {φ : ℂ → ℂ} (h : Branch ψ n U φ) (hV : V ⊆ U) :
    Branch ψ n V φ := ⟨h.diff.mono hV, fun μ hμ => h.per μ (hV hμ)⟩

/-- Two branches that agree at a simple root agree. -/
lemma Root.unique {ψ : ℂ → ℂ} {n : ℕ} {U : Set ℂ} {φ₁ φ₂ : ℂ → ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hψ : DifferentiableOn ℂ ψ U) (h1 : Root ψ n U φ₁)
    (h2 : Root ψ n U φ₂) {μ₀ : ℂ} (hμ : μ₀ ∈ U) (he : φ₁ μ₀ = φ₂ μ₀)
    (hm : m n (ψ μ₀) (φ₁ μ₀) ≠ 1) : EqOn φ₁ φ₂ U :=
  by
  have hn := hU.mem_nhds hμ
  obtain ⟨φ, -, -, -, hu⟩ := simple_root (hψ.analyticAt hn) (h1.fix _ hμ) hm
  have t1 : Tendsto (fun μ => (μ, φ₁ μ)) (𝓝 μ₀) (𝓝 (μ₀, φ₁ μ₀)) :=
    (continuousAt_id.prodMk (h1.diff.analyticAt hn).continuousAt).tendsto
  have t2 : Tendsto (fun μ => (μ, φ₂ μ)) (𝓝 μ₀) (𝓝 (μ₀, φ₁ μ₀)) := by
    rw [he]; exact (continuousAt_id.prodMk (h2.diff.analyticAt hn).continuousAt).tendsto
  refine
    (h1.diff.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (h2.diff.analyticOnNhd hU) hUc hμ ?_
  filter_upwards [t1.eventually hu, t2.eventually hu, hn] with μ e1 e2 h3
  exact (e1 (h1.fix μ h3)).symm.trans (e2 (h2.fix μ h3))

/-- The exact period is constant along a branch of simple roots. -/
lemma Root.period {ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n) {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hψ : DifferentiableOn ℂ ψ U) (h : Root ψ n U φ)
    (hm : ∀ μ ∈ U, m n (ψ μ) (φ μ) ≠ 1) {μ₀ : ℂ} (hμ₀ : μ₀ ∈ U)
    (hp : minimalPeriod (f (ψ μ₀)) (φ μ₀) = n) : Branch ψ n U φ :=
  by
  refine ⟨h.diff, fun μ hμ => ?_⟩
  by_contra hne
  have hpp : IsPeriodicPt (f (ψ μ)) n (φ μ) := h.fix μ hμ
  set d := minimalPeriod (f (ψ μ)) (φ μ)
  have hd : 0 < d := hpp.minimalPeriod_pos hn
  have hlt : d < n := lt_of_le_of_ne (hpp.minimalPeriod_le hn) hne
  have h2 : Root ψ n U fun μ => (f (ψ μ))^[d] (φ μ) :=
    by
    refine ⟨fun ν hν => ?_, fun ν hν => ?_⟩
    · have h3 :=
        (differentiable_J d (ψ ν, φ ν)).comp_differentiableWithinAt (f := fun μ =>
          (ψ μ, φ μ)) (s := U) ν ((hψ ν hν).prodMk (h.diff ν hν))
      exact h3
    · rw [← iterate_add_apply, add_comm, iterate_add_apply, h.fix ν hν]
  have h3 :=
    h.unique hU hUc hψ h2 hμ (by exact (iterate_minimalPeriod (f := f (ψ μ))).symm)
      (hm μ hμ) hμ₀
  have h4 : IsPeriodicPt (f (ψ μ₀)) d (φ μ₀) := h3.symm
  have := h4.minimalPeriod_le hd
  omega

/--
Gluing of functions on disks of the same radius with centers in a convex set `U`, which agree on
`U`: "these
disks glue, since the overlaps contain the midpoints of their centers". -/
lemma glue {U S : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hS : S ⊆ U) {η : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {h : ℂ → ℂ → ℂ}
    (hh : ∀ c ∈ S, DifferentiableOn ℂ (h c) (ball c η))
    (he : ∀ c ∈ S, EqOn (h c) F (ball c η ∩ U)) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (U ∪ ⋃ c ∈ S, ball c η) ∧
        EqOn G F U ∧ ∀ c ∈ S, EqOn G (h c) (ball c η) :=
  by
  classical
  have hcomp : ∀ c ∈ S, ∀ c' ∈ S, EqOn (h c) (h c') (ball c η ∩ ball c' η) :=
    by
    intro c hc c' hc' x hx
    have hηd : dist c c' < 2 * η :=
      by
      have := dist_triangle_left c c' x
      have h1 := mem_ball.1 hx.1; have h2 := mem_ball.1 hx.2; linarith
    set y := midpoint ℝ c c'
    have hy1 : y ∈ ball c η := by
      rw [mem_ball, dist_midpoint_left, Real.norm_of_nonneg (by norm_num)]; linarith
    have hy2 : y ∈ ball c' η := by
      rw [mem_ball, dist_midpoint_right, Real.norm_of_nonneg (by norm_num)]; linarith
    have hyU : y ∈ U := hUc.midpoint_mem (hS hc) (hS hc')
    have ho : IsOpen (ball c η ∩ ball c' η) := isOpen_ball.inter isOpen_ball
    refine
      ((hh c hc).mono inter_subset_left |>.analyticOnNhd
            ho).eqOn_of_preconnected_of_eventuallyEq
        ((hh c' hc').mono inter_subset_right |>.analyticOnNhd ho)
        ((convex_ball c η).inter (convex_ball c' η)).isPreconnected ⟨hy1, hy2⟩ ?_ hx
    filter_upwards [ho.mem_nhds ⟨hy1, hy2⟩, hU.mem_nhds hyU] with w hw hwU
    rw [he c hc ⟨hw.1, hwU⟩, he c' hc' ⟨hw.2, hwU⟩]
  let G : ℂ → ℂ := fun x =>
    if x ∈ U then F x else if hx : ∃ c ∈ S, x ∈ ball c η then h hx.choose x else 0
  have hGU : EqOn G F U := fun x hx => by simp only [G, ite_eq_left hx]
  have hGc : ∀ c ∈ S, EqOn G (h c) (ball c η) := fun c hc x hx =>
    by
    by_cases hxU : x ∈ U
    · rw [hGU hxU, he c hc ⟨hx, hxU⟩]
    · have hex : ∃ c ∈ S, x ∈ ball c η := ⟨c, hc, hx⟩
      simp only [G, ite_eq_right hxU, dite_eq_left hex]
      exact hcomp _ hex.choose_spec.1 c hc ⟨hex.choose_spec.2, hx⟩
  refine ⟨G, ?_, hGU, hGc⟩
  rintro x (hx | hx)
  · refine
      ((hF.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq
          ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hx] with y hy using hGU hy
  · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    refine
      (((hh c hc).differentiableAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq
          ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hGc c hc hy

/-- Branches through roots with `|u - 1| ≥ δ` exist on disks of a uniform radius. -/
lemma uniform_step {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {b : ℂ} {s₁ s₂ δ : ℝ} (hs : s₁ < s₂)
    (hδ : 0 < δ) (hψ : DifferentiableOn ℂ ψ (ball b s₂)) :
    ∃ η : ℝ,
      0 < η ∧
        ∀ μ₀ ∈ closedBall b s₁,
          ∀ z₀,
            (f (ψ μ₀))^[n] z₀ = z₀ →
              δ ≤ ‖m n (ψ μ₀) z₀ - 1‖ →
                ∃ φ,
                  Root ψ n (ball μ₀ η) φ ∧
                    φ μ₀ = z₀ ∧ ∀ μ ∈ ball μ₀ η, m n (ψ μ) (φ μ) ≠ 1 :=
  by
  have hsub : closedBall b s₁ ⊆ ball b s₂ := closedBall_subset_ball hs
  have hψa : ∀ μ ∈ closedBall b s₁, AnalyticAt ℂ ψ μ := fun μ hμ =>
    hψ.analyticAt (isOpen_ball.mem_nhds (hsub hμ))
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall b s₁).exists_bound_of_continuousOn (hψ.continuousOn.mono hsub)
  set A := closedBall b s₁ ×ˢ closedBall (0 : ℂ) (max 3 B)
  have hA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcp : ContinuousOn (fun p : ℂ × ℂ => (ψ p.1, p.2)) A := fun p hp =>
    (continuousAt_pair (hψa _ hp.1).continuousAt).continuousWithinAt
  set K := A ∩ {p | J n (ψ p.1, p.2) - p.2 = 0 ∧ δ ≤ ‖m n (ψ p.1) p.2 - 1‖}
  have hK : IsCompact K :=
    by
    have c1 : ContinuousOn (fun p : ℂ × ℂ => J n (ψ p.1, p.2) - p.2) A :=
      ((contDiff_J n).continuous.comp_continuousOn hcp).sub continuousOn_snd
    have c2 : ContinuousOn (fun p : ℂ × ℂ => ‖m n (ψ p.1) p.2 - 1‖) A := fun p hp =>
      (((continuousAt_m (hψa _ hp.1).continuousAt).sub
            continuousAt_const).norm).continuousWithinAt
    have k1 :=
      c1.preimage_isClosed_of_isClosed hA.isClosed (isClosed_singleton (x := (0 : ℂ)))
    have k2 := c2.preimage_isClosed_of_isClosed hA.isClosed (isClosed_Ici (a := δ))
    refine hA.of_isClosed_subset ?_ inter_subset_left
    have :
      K =
        (A ∩ (fun p : ℂ × ℂ => J n (ψ p.1, p.2) - p.2) ⁻¹' {0}) ∩
          (A ∩ (fun p : ℂ × ℂ => ‖m n (ψ p.1) p.2 - 1‖) ⁻¹' Ici δ) :=
      by
        ext p
        simp only [K, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, mem_Ici]
        tauto
    rw [this]; exact k1.inter k2
  have hloc :
    ∀ p : ℂ × ℂ,
      ∃ ρ : ℝ,
        0 < ρ ∧
          (p ∈ K →
            ∃ φ,
              Root ψ n (ball p.1 ρ) φ ∧
                (∀ μ ∈ ball p.1 ρ, m n (ψ μ) (φ μ) ≠ 1) ∧
                  ∀ q ∈ ball p ρ, (f (ψ q.1))^[n] q.2 = q.2 → φ q.1 = q.2) :=
    by
    intro p
    by_cases hp : p ∈ K
    · have hm1 : m n (ψ p.1) p.2 ≠ 1 := fun h => by
        have := hp.2.2
        rw [h, sub_self, norm_zero] at this
        linarith
      obtain ⟨φ, h1, h2, h3, h4⟩ := simple_root (hψa _ hp.1.1) (sub_eq_zero.1 hp.2.1) hm1
      have h5 :=
        (analyticAt_m (n := n) (hψa _ hp.1.1) h1).continuousAt.eventually_ne (y := 1)
          (by rwa [h2])
      obtain ⟨ρ₁, hρ₁, k1⟩ :=
        Metric.eventually_nhds_iff_ball.1 (h1.eventually_analyticAt.and (h3.and h5))
      obtain ⟨ρ₂, hρ₂, k2⟩ := Metric.eventually_nhds_iff_ball.1 h4
      refine
        ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun _ =>
          ⟨φ, ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩, fun μ hμ => ?_, fun q hq => ?_⟩⟩
      · exact
          (k1 μ
                (ball_subset_ball (min_le_left _ _)
                  hμ)).1.differentiableAt.differentiableWithinAt
      · exact (k1 μ (ball_subset_ball (min_le_left _ _) hμ)).2.1
      · exact (k1 μ (ball_subset_ball (min_le_left _ _) hμ)).2.2
      · exact k2 q (ball_subset_ball (min_le_right _ _) hq)
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose ρ hρ hφ using hloc
  obtain ⟨η, hη, hL⟩ :=
    lebesgue_number_lemma_of_metric (c := fun p : K => ball (p : ℂ × ℂ) (ρ p)) hK
      (fun p => isOpen_ball) (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hρ p)⟩)
  refine ⟨η, hη, fun μ₀ hμ₀ z₀ h0 h1 => ?_⟩
  have hmem : (μ₀, z₀) ∈ K :=
    ⟨⟨hμ₀, by
        simpa using
          periodic_le hn h0 (le_max_left _ _) ((hB _ hμ₀).trans (le_max_right _ _))⟩,
      sub_eq_zero.2 h0, h1⟩
  obtain ⟨⟨p, hpK⟩, hp⟩ := hL _ hmem
  simp only at hp
  obtain ⟨φ, k1, k2, k3⟩ := hφ p hpK
  have hsub' : ball μ₀ η ⊆ ball p.1 (ρ p) := fun μ hμ =>
    by
    have h2 : (μ, z₀) ∈ ball (μ₀, z₀) η :=
      by
      rw [mem_ball, Prod.dist_eq, dist_self]
      exact max_lt (mem_ball.1 hμ) hη
    have h3 := hp h2
    rw [mem_ball, Prod.dist_eq] at h3
    exact (le_max_left _ _).trans_lt h3
  exact ⟨φ, k1.mono hsub', k3 _ (hp (mem_ball_self hη)) h0, fun μ hμ => k2 μ (hsub' hμ)⟩

/--
**Continuation of a point of exact period `n` over a disk**, provided its multiplier stays at a
definite distance
from `1` on every concentric disk over which it is continued. -/
theorem continuation {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {b z₀ : ℂ} {s₁ s₂ δ : ℝ}
    (hs0 : 0 < s₁) (hs : s₁ < s₂) (hδ : 0 < δ) (hψ : DifferentiableOn ℂ ψ (ball b s₂))
    (hz : minimalPeriod (f (ψ b)) z₀ = n) (h0 : δ ≤ ‖m n (ψ b) z₀ - 1‖)
    (hap :
      ∀ r',
        0 < r' →
          r' ≤ s₁ →
            ∀ φ,
              Branch ψ n (ball b r') φ →
                φ b = z₀ → ∀ μ ∈ ball b r', δ ≤ ‖m n (ψ μ) (φ μ) - 1‖) :
    ∃ φ, Branch ψ n (ball b s₁) φ ∧ φ b = z₀ :=
  by
  obtain ⟨η, hη, hstep⟩ := uniform_step hn hs hδ hψ
  have hne : ∀ {x : ℂ}, δ ≤ ‖x - 1‖ → x ≠ 1 := fun h h' => by
    rw [h', sub_self, norm_zero] at h; linarith
  have key : ∀ k : ℕ, ∃ φ, Branch ψ n (ball b (min s₁ ((k + 1) * η))) φ ∧ φ b = z₀ :=
    by
    intro k
    induction k with
    |
      zero =>
      obtain ⟨φ, h1, h2, h3⟩ :=
        hstep b (mem_closedBall_self hs0.le) z₀ (fix_of_period hz) h0
      have hsub : ball b (min s₁ (((0 : ℕ) + 1) * η)) ⊆ ball b η :=
        ball_subset_ball (by refine (min_le_right _ _).trans ?_; simp)
      have hpos : 0 < min s₁ (((0 : ℕ) + 1) * η) := lt_min hs0 (by positivity)
      refine
        ⟨φ,
          (h1.mono hsub).period hn isOpen_ball (convex_ball _ _).isPreconnected
            (hψ.mono (ball_subset_ball ((min_le_left _ _).trans hs.le)))
            (fun μ hμ => h3 μ (hsub hμ)) (mem_ball_self hpos) (by rwa [h2]),
          h2⟩
    | succ k ih =>
      obtain ⟨φ, h1, h2⟩ := ih
      set r' := min s₁ ((k + 1) * η)
      have hr' : 0 < r' := lt_min hs0 (by positivity)
      have hr's : r' ≤ s₁ := min_le_left _ _
      have hd := hap r' hr' hr's φ h1 h2
      have hcs :
        ∀ c ∈ ball b r',
          ∃ φc,
            Root ψ n (ball c η) φc ∧ φc c = φ c ∧ ∀ μ ∈ ball c η, m n (ψ μ) (φc μ) ≠ 1 :=
        fun c hc =>
        hstep c (ball_subset_closedBall (ball_subset_ball hr's hc)) _ (h1.root.fix c hc)
          (hd c hc)
      choose! h k1 k2 k3 using hcs
      have hagree : ∀ c ∈ ball b r', EqOn (h c) φ (ball c η ∩ ball b r') := fun c hc => by
        refine
          ((k1 c hc).mono inter_subset_left).unique (isOpen_ball.inter isOpen_ball)
            ((convex_ball c η).inter (convex_ball b r')).isPreconnected
            (hψ.mono (inter_subset_right.trans (ball_subset_ball (hr's.trans hs.le))))
            (h1.root.mono inter_subset_right) ⟨mem_ball_self hη, hc⟩ (k2 c hc)
            (k3 c hc c (mem_ball_self hη))
      obtain ⟨G, g1, g2, g3⟩ :=
        glue isOpen_ball (convex_ball b r') Subset.rfl h1.diff (fun c hc => (k1 c hc).diff)
          hagree
      have hcov : ∀ μ ∈ ball b (r' + η), ∃ c ∈ ball b r', μ ∈ ball c η :=
        by
        intro μ hμ
        rw [mem_ball_iff_norm] at hμ
        have hq : 0 < r' + η := by positivity
        have e2 : 1 - r' / (r' + η) = η / (r' + η) := by field_simp; ring
        refine ⟨b + ((r' / (r' + η) : ℝ) : ℂ) * (μ - b), ?_, ?_⟩
        · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hq]
          gcongr
        · have e :
            μ - (b + ((r' / (r' + η) : ℝ) : ℂ) * (μ - b)) =
              ((1 - r' / (r' + η) : ℝ) : ℂ) * (μ - b) :=
            by push_cast; ring
          rw [mem_ball_iff_norm, e, norm_mul, e2, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hq]
          gcongr
      have hsub : ball b (min s₁ (((k + 1 : ℕ) + 1) * η)) ⊆ ball b (r' + η) :=
        ball_subset_ball
          (by
            rw [← min_add_add_right]
            refine min_le_min (by linarith) ?_
            push_cast; linarith)
      have hroot : Root ψ n (ball b (min s₁ (((k + 1 : ℕ) + 1) * η))) G :=
        by
        refine ⟨g1.mono fun μ hμ => ?_, fun μ hμ => ?_⟩
        · obtain ⟨c, hc, hμc⟩ := hcov μ (hsub hμ)
          exact Or.inr (mem_iUnion₂.2 ⟨c, hc, hμc⟩)
        · obtain ⟨c, hc, hμc⟩ := hcov μ (hsub hμ)
          rw [g3 c hc hμc]; exact (k1 c hc).fix μ hμc
      have hGb : G b = z₀ := by rw [g2 (mem_ball_self hr'), h2]
      refine
        ⟨G,
          hroot.period hn isOpen_ball (convex_ball _ _).isPreconnected
            (hψ.mono (ball_subset_ball ((min_le_left _ _).trans hs.le))) (fun μ hμ => ?_)
            (mem_ball_self (lt_min hs0 (by positivity))) (by rwa [hGb]),
          hGb⟩
      obtain ⟨c, hc, hμc⟩ := hcov μ (hsub hμ)
      rw [g3 c hc hμc]; exact k3 c hc μ hμc
  obtain ⟨k, hk⟩ := exists_nat_ge (s₁ / η)
  obtain ⟨φ, h1, h2⟩ := key k
  rw [min_eq_left] at h1
  · exact ⟨φ, h1, h2⟩
  · rw [div_le_iff₀ hη] at hk; nlinarith

/--
**The multiplier stays away from `1` on a short disk** (the paper: "the last two bounds show that
`μ₋` cannot
reach `1` along a short segment"). -/
lemma stay_away {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ψ : ℂ → ℂ} {a : ℂ}
    {r r₁ : ℝ} (hr : 0 < r) (hr1 : r < r₁) (hψ : DifferentiableOn ℂ ψ (ball a r₁))
    (hlow : ∀ μ ∈ ball a r₁, ∀ z, minimalPeriod (f (ψ μ)) z = n → ε ≤ ‖m n (ψ μ) z‖) {b : ℂ}
    {s d : ℝ} (hb : ball b s ⊆ ball a (r / 2)) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 32 * s ≤ r * (ε ^ 2 * d / 2) ^ 3) {φ : ℂ → ℂ} (hφ : Branch ψ n (ball b s) φ)
    (h0 : d ≤ ‖m n (ψ b) (φ b) - 1‖) : ∀ μ ∈ ball b s, ε * d / 4 ≤ ‖m n (ψ μ) (φ μ) - 1‖ :=
  by
  intro μ₁ hμ₁
  have hs0 : 0 < s := nonempty_ball.1 ⟨_, hμ₁⟩
  have hbb : b ∈ ball b s := mem_ball_self hs0
  have hin : ∀ μ ∈ ball b s, μ ∈ ball a r₁ := fun μ hμ =>
    ball_subset_ball (by linarith) (hb hμ)
  set u : ℂ → ℂ := fun μ => m n (ψ μ) (φ μ)
  have hua : ∀ μ ∈ ball b s, AnalyticAt ℂ u μ := fun μ hμ =>
    analyticAt_m (hψ.analyticAt (isOpen_ball.mem_nhds (hin μ hμ)))
      (hφ.diff.analyticAt (isOpen_ball.mem_nhds hμ))
  have hul : ∀ μ ∈ ball b s, ε ≤ ‖u μ‖ := fun μ hμ => hlow μ (hin μ hμ) _ (hφ.per μ hμ)
  have hu0 : ∀ μ ∈ ball b s, u μ ≠ 0 := fun μ hμ => norm_pos_iff.1 (hε.trans_le (hul μ hμ))
  set v : ℂ → ℂ := fun μ => (ε : ℂ) ^ 2 / u μ
  set W : ℂ → ℂ := fun μ => (v μ - ε ^ 2) ^ 3
  have hva : ∀ μ ∈ ball b s, DifferentiableAt ℂ v μ := fun μ hμ =>
    (differentiableAt_const _).div (hua μ hμ).differentiableAt (hu0 μ hμ)
  have hW : ∀ μ ∈ ball b s, HasDerivAt W (3 * (v μ - ε ^ 2) ^ 2 * deriv v μ) μ :=
    fun μ hμ => by simpa using (((hva μ hμ).hasDerivAt).sub_const ((ε : ℂ) ^ 2)).fun_pow 3
  have hWb : ∀ μ ∈ ball b s, ‖deriv W μ‖ ≤ 16 / r := fun μ hμ =>
    by
    have hμa := hb hμ
    rw [mem_ball_iff_norm] at hμa
    have h1 :=
      speed hn hε hε1 hr hr1 hψ hlow μ (by rw [mem_ball_iff_norm]; linarith) _ (hφ.per μ hμ)
    rw [T_branch hε (hψ.analyticAt (isOpen_ball.mem_nhds (hin μ hμ)))
        (hφ.diff.analyticAt (isOpen_ball.mem_nhds hμ))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hμ) hφ.per) (hu0 μ hμ)] at h1
    change ‖deriv v μ * (v μ - ε ^ 2) ^ 2‖ * _ ≤ _ at h1
    rw [(hW μ hμ).deriv]
    have e : 3 * (v μ - ε ^ 2) ^ 2 * deriv v μ = 3 * (deriv v μ * (v μ - ε ^ 2) ^ 2) := by
      ring
    rw [e, norm_mul, le_div_iff₀ hr]
    set X := ‖deriv v μ * (v μ - ε ^ 2) ^ 2‖
    have hX : 0 ≤ X := norm_nonneg _
    have h4 : 3 / 4 * r ^ 2 ≤ r ^ 2 - ‖μ - a‖ ^ 2 := by nlinarith [norm_nonneg (μ - a)]
    have h5 : X * (3 / 4 * r ^ 2) ≤ 4 * r := le_trans (by gcongr) h1
    have h6 : r * (3 * X * r) ≤ r * 16 := by nlinarith
    rw [Complex.norm_ofNat]
    exact le_of_mul_le_mul_left h6 hr
  have h1 :=
    (convex_ball b s).norm_image_sub_le_of_norm_deriv_le
      (fun μ hμ => (hW μ hμ).differentiableAt) hWb hbb hμ₁
  have h2 : ‖W μ₁ - W b‖ ≤ (ε ^ 2 * d / 2) ^ 3 / 2 :=
    by
    refine h1.trans ?_
    rw [mem_ball_iff_norm] at hμ₁
    calc
      _ ≤ 16 / r * s := by gcongr
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
  have hεn : ‖(ε : ℂ) ^ 2‖ = ε ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hvn : ∀ μ ∈ ball b s, ‖v μ - ε ^ 2‖ * ‖u μ‖ = ε ^ 2 * ‖u μ - 1‖ := fun μ hμ =>
    by
    have h3 := hu0 μ hμ
    rw [← norm_mul, ← hεn, ← norm_mul, ← norm_neg]
    congr 1; simp only [v]; field_simp; ring
  have h3 : ε ^ 2 * d / 2 ≤ ‖v b - ε ^ 2‖ :=
    by
    have h4 := hvn b hbb
    have h5 := hε.trans_le (hul b hbb)
    refine le_of_mul_le_mul_right ?_ h5
    rw [h4]
    have h6 : d / 2 * ‖u b‖ ≤ ‖u b - 1‖ :=
      by
      have h7 := norm_sub_norm_le (u b) 1
      rw [norm_one] at h7
      by_cases h8 : ‖u b‖ ≤ 2
      · have : d / 2 * ‖u b‖ ≤ d / 2 * 2 := by gcongr
        change d ≤ ‖u b - 1‖ at h0
        linarith
      · push Not at h8
        have : d / 2 * ‖u b‖ ≤ 1 / 2 * ‖u b‖ := by gcongr
        linarith
    calc
      _ = ε ^ 2 * (d / 2 * ‖u b‖) := by ring
      _ ≤ _ := by gcongr
  have h4 : (ε ^ 2 * d / 2) ^ 3 ≤ ‖W b‖ := by simp only [W, norm_pow]; gcongr
  have h5 : (ε ^ 2 * d / 4) ^ 3 ≤ ‖v μ₁ - ε ^ 2‖ ^ 3 :=
    by
    have h6 := norm_sub_norm_le (W b) (W μ₁)
    rw [norm_sub_rev] at h6
    have h7 : ‖W μ₁‖ = ‖v μ₁ - ε ^ 2‖ ^ 3 := norm_pow _ _
    rw [← h7]
    have h8 : (ε ^ 2 * d / 4) ^ 3 ≤ (ε ^ 2 * d / 2) ^ 3 / 2 :=
      by
      have : 0 < (ε ^ 2 * d) ^ 3 := by positivity
      nlinarith
    linarith
  have h6 := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h5
  have h7 := hvn μ₁ hμ₁
  have h8 : ε ^ 2 * (ε * d / 4) ≤ ε ^ 2 * ‖u μ₁ - 1‖ :=
    by
    rw [← h7]
    calc
      _ = ε ^ 2 * d / 4 * ε := by ring
      _ ≤ _ := mul_le_mul h6 (hul μ₁ hμ₁) hε.le (norm_nonneg _)
  exact le_of_mul_le_mul_left h8 (by positivity)

/-! ## 4. The lower bound for the multipliers -/

/-- The coordinate of the immediate basin that contains the critical point, for an attracting
cycle of period `n` and
multiplier `u`: `φ` is conformal from the disk onto the basin, `φ(0)` is the point of the cycle,
and the return is the
Blaschke product `B(b) = κ b (b - a) / (1 - ā b)`, `κ a = -u` of Lemma 5.1(a). The other basins of
the cycle are disjoint
from this one. -/
structure Basin (c : ℂ) (n : ℕ) (u : ℂ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 1)
  inj : InjOn φ (ball 0 1)
  zero : ∃ p ∈ ball (0 : ℂ) 1, φ p = 0
  conj : ∃ κ a : ℂ, ‖κ‖ = 1 ∧ ‖a‖ < 1 ∧ κ * a = -u ∧ ∀ b ∈ ball (0 : ℂ) 1,
    (f c)^[n] (φ b) = φ (κ * b * (b - a) / (1 - starRingEnd ℂ a * b))
  disj : ∀ j, 0 < j → j < n → ∀ b ∈ ball (0 : ℂ) 1, (f c)^[j] (φ b) ∉ φ '' ball 0 1

/--
PROVED (`CoverFacts.basinFact`; Fatou, Riemann mapping theorem): the immediate basin of an
attracting cycle that contains the critical point
is simply connected and its first return has degree two, so it is a Blaschke product in the
Riemann map. This is the
textbook part of [Jas26b, Lemma 5.1(a)]. -/
def BasinFact : Prop :=
  ∀ (c z : ℂ) (n : ℕ),
    0 < n →
      minimalPeriod (f c) z = n → 0 < ‖m n c z‖ → ‖m n c z‖ < 1 → ∃ φ, Basin c n (m n c z) φ

lemma deriv_f (c z : ℂ) : HasDerivAt (f c) (2 * z) z :=
  by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const c
  exact h

lemma m_zero {n : ℕ} (hn : 0 < n) (c : ℂ) : HasDerivAt (f c)^[n] 0 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [iterate_succ]
  have := (hasDerivAt_iter k c (f c 0)).comp (0 : ℂ) (deriv_f c 0)
  simpa using this

/-- A multiplier `0` means that the critical point is on the cycle. -/
lemma zero_of_m_zero {n : ℕ} {c z : ℂ} (h : m n c z = 0) (hz : (f c)^[n] z = z) :
    (f c)^[n] 0 = 0 :=
  by
  have key : ∀ k : ℕ, m k c z = 0 → ∃ i, (f c)^[i] z = 0 :=
    by
    intro k
    induction k with
    | zero => intro h; rw [m, iterate_zero, deriv_id] at h; exact absurd h one_ne_zero
    | succ k ih =>
      intro h
      have h1 := (deriv_f c ((f c)^[k] z)).comp z (hasDerivAt_iter k c z)
      rw [← m_eq, ← iterate_succ'] at h1
      have h2 : m (k + 1) c z = _ := h1.deriv
      rw [h2] at h
      rcases mul_eq_zero.1 h with h3 | h3
      · exact ⟨k, by simpa using h3⟩
      · exact ih h3
  obtain ⟨i, hi⟩ := key n h
  rw [← hi, ← iterate_add_apply, add_comm, iterate_add_apply, hz]

/-- **Lemma 5.1(a), (5.2)**: the critical point has internal modulus `x` with `2x ≤ |u| (1 + x²)`,
and the points
`z_{jn}`, `j ≥ 1`, have moduli at most `x²`. -/
lemma Basin.crit {c u : ℂ} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ} (h : Basin c n u φ) : ∃ p : ℂ,
    ‖p‖ < 1 ∧ φ p = 0 ∧
    2 * ‖p‖ ≤ ‖u‖ * (1 + ‖p‖ ^ 2) ∧ (p = 0 → u = 0) ∧
      ∀ j : ℕ, 0 < j → ∃ q : ℂ, ‖q‖ ≤ ‖p‖ ^ 2 ∧ (f c)^[j * n] 0 = φ q := by
  obtain ⟨p, hp, hp0⟩ := h.zero
  obtain ⟨κ, a, hκ, ha, hκa, hconj⟩ := h.conj
  have hp1 : ‖p‖ < 1 := by simpa using hp
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hκ]; exact one_pos)
  have hdn : ∀ b : ℂ, ‖b‖ < 1 → 1 - starRingEnd ℂ a * b ≠ 0 := fun b hb h0 => by
    have h1 : ‖starRingEnd ℂ a * b‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg b]
    rw [← sub_eq_zero.1 h0, norm_one] at h1; exact lt_irrefl _ h1
  set B : ℂ → ℂ := fun b => κ * b * (b - a) / (1 - starRingEnd ℂ a * b)
  have hBle : ∀ b : ℂ, ‖b‖ < 1 → ‖B b‖ ≤ ‖b‖ := fun b hb => by
    have h1 : ‖b - a‖ ≤ ‖1 - starRingEnd ℂ a * b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have e : ‖1 - starRingEnd ℂ a * b‖ ^ 2 - ‖b - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
        simp only [Complex.sq_norm, normSq_apply]; simp; ring
      have h2 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg b])
      linarith
    simp only [B, norm_div, norm_mul, hκ, one_mul]
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ h1 (norm_nonneg _))
  have hBp : ‖B p‖ < 1 := (hBle p hp1).trans_lt hp1
  -- the derivative of `B` vanishes at `p`
  have hBd : HasDerivAt B (κ * (2 * p - starRingEnd ℂ a * p ^ 2 - a) / (1 - starRingEnd ℂ a * p)
      ^ 2) p := by
    have h1 := (((hasDerivAt_id' p).const_mul κ).fun_mul ((hasDerivAt_id' p).sub_const a)).fun_div
      (((hasDerivAt_id' p).const_mul (starRingEnd ℂ a)).const_sub 1) (hdn p hp1)
    refine h1.congr_deriv ?_
    congr 1; ring
  have hcrit : 2 * p - starRingEnd ℂ a * p ^ 2 - a = 0 := by
    have e1 : HasDerivAt (fun b => (f c)^[n] (φ b)) (0 * deriv φ p) p := by
      have h1 : HasDerivAt (f c)^[n] 0 (φ p) := by rw [hp0]; exact m_zero hn c
      exact h1.comp p (h.diff.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
    have hBp' : B p ∈ ball (0 : ℂ) 1 := by simpa using hBp
    have e2 := ((h.diff.differentiableAt (isOpen_ball.mem_nhds hBp')).hasDerivAt).comp p hBd
    have e3 := e2.congr_of_eventuallyEq (f₁ := fun b => (f c)^[n] (φ b))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) fun b hb => hconj b hb)
    have e4 := e1.unique e3
    rw [zero_mul] at e4
    have h2 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hBp'
    rcases mul_eq_zero.1 e4.symm with h3 | h3
    · exact absurd h3 h2
    · rcases div_eq_zero_iff.1 h3 with h4 | h4
      · exact (mul_eq_zero.1 h4).resolve_left hκ0
      · exact absurd h4 (pow_ne_zero 2 (hdn p hp1))
  have hau : ‖a‖ = ‖u‖ := by
    have := congrArg norm hκa
    rwa [norm_mul, hκ, one_mul, norm_neg] at this
  have hBpe : B p = -κ * p ^ 2 := by
    have h3 := hdn p hp1
    have h4 : p - a = -p * (1 - starRingEnd ℂ a * p) := by linear_combination hcrit
    simp only [B]; rw [h4, div_eq_iff h3]; ring
  have hBpn : ‖B p‖ = ‖p‖ ^ 2 := by rw [hBpe, norm_mul, norm_neg, hκ, one_mul, norm_pow]
  refine ⟨p, hp1, hp0, ?_, ?_, ?_⟩
  · have h3 : 2 * p = a + starRingEnd ℂ a * p ^ 2 := by linear_combination hcrit
    have h4 := norm_add_le a (starRingEnd ℂ a * p ^ 2)
    rw [← h3, norm_mul, norm_mul, RCLike.norm_conj, norm_pow, hau, Complex.norm_ofNat] at h4
    linarith
  · intro h0
    rw [h0] at hcrit
    have : a = 0 := by linear_combination -hcrit
    rw [this, mul_zero] at hκa
    exact neg_eq_zero.1 hκa.symm
  · intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        exact ⟨B p, hBpn.le, by rw [zero_add, one_mul]; nth_rw 1 [← hp0]; exact hconj p hp⟩
      · obtain ⟨q, hq, hqe⟩ := ih h0
        have hq1 : ‖q‖ < 1 := hq.trans_lt (pow_lt_one₀ (norm_nonneg _) hp1 two_ne_zero)
        refine ⟨B q, (hBle q hq1).trans hq, ?_⟩
        rw [add_mul, one_mul, add_comm, iterate_add_apply, hqe]
        exact hconj q (by simpa using hq1)

lemma ball_sub_unit {p : ℂ} {r : ℝ} (h : ‖p‖ + r ≤ 1) : ball p r ⊆ ball (0 : ℂ) 1 := fun w hw => by
  rw [mem_ball_iff_norm] at hw
  rw [mem_ball_zero_iff]
  have := norm_add_le (w - p) p
  rw [sub_add_cancel] at this; linarith

/--
A point outside the image of `D(p, r)` is at distance at least `r |φ'(p)| / 4` from `φ(p)`.
-/
lemma quarter_dist {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hi : InjOn φ (ball 0 1)) {p : ℂ} {r : ℝ} (hr : 0 < r) (hp : ‖p‖ + r ≤ 1) {w : ℂ}
    (hw : w ∉ φ '' ball p r) : r * ‖deriv φ p‖ / 4 ≤ ‖w - φ p‖ :=
  by
  by_contra h
  push Not at h
  have hs := ball_sub_unit hp
  exact hw (koebe.quarter hr (hd.mono hs) (hi.mono hs) (by rwa [mem_ball_iff_norm]))

lemma koebe_dist {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hi : InjOn φ (ball 0 1)) {ρ : ℝ} (hρ : ρ < 1) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖deriv φ w‖ ≤ 8 / (1 - ρ) ^ 3 * ‖deriv φ 0‖ ∧
      ‖deriv φ 0‖ ≤ 8 / (1 - ρ) ^ 3 * ‖deriv φ w‖ :=
  koebe.dist one_pos hd hi hρ (by simpa using hw)

lemma koebe_lip {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1))
    {ρ : ℝ} (hρ : ρ < 1) {x y : ℂ} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖φ y - φ x‖ ≤ 8 / (1 - ρ) ^ 3 * ‖deriv φ 0‖ * ‖y - x‖ :=
  by
  refine
    (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le (fun w hw => ?_)
      (fun w hw => ?_) (by simpa using hx) (by simpa using hy)
  · exact hd.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ hw))
  · exact (koebe_dist hd hi hρ (by simpa using hw)).1

/-- **A cycle with a small multiplier holds `z_{jn}` and `z_{(j+1)n}` close together** compared
with `|z_{jn}|`. -/
lemma Basin.small {c u : ℂ} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ} (h : Basin c n u φ) (hu0 : u ≠ 0)
    (hu : ‖u‖ ≤ 1 / 2)
    {j : ℕ} (hj : 0 < j) : ‖(f c)^[j * n] 0 - (f c)^[(j + 1) * n] 0‖ ≤ 2 ^ 17 * ‖u‖ * ‖(f c)^[j *
        n] 0‖ := by
  obtain ⟨p, hp1, hp0, hpu, hpz, hq⟩ := h.crit hn
  obtain ⟨q, hq1, hqe⟩ := hq j hj
  obtain ⟨q', hq1', hqe'⟩ := hq (j + 1) (by omega)
  set x := ‖p‖
  have hx0 : 0 < x := norm_pos_iff.2 fun h0 => hu0 (hpz h0)
  have hxu : x ≤ ‖u‖ := by nlinarith [norm_nonneg u, pow_le_one₀ (n := 2) hx0.le hp1.le]
  have hx2 : x ≤ 1 / 2 := hxu.trans hu
  have hxx : x ^ 2 ≤ x / 2 := by nlinarith
  rw [hqe, hqe']
  have hd0 : 0 ≤ ‖deriv φ 0‖ := norm_nonneg _
  have hd1 := norm_nonneg (deriv φ p)
  -- upper bound
  have h1 := koebe_lip h.diff h.inj (ρ := 1 / 2) (by norm_num) (x := q') (y := q) (by linarith)
      (by linarith)
  have h2 : ‖q - q'‖ ≤ 2 * x ^ 2 := (norm_sub_le _ _).trans (by linarith)
  have h3 := (koebe_dist h.diff h.inj (ρ := 1 / 2) (by norm_num) (w := p) hx2).2
  norm_num at h1 h3
  -- lower bound
  have h4 : x / 2 ≤ ‖q - p‖ := by
    have := norm_sub_norm_le p q
    rw [norm_sub_rev] at this; linarith
  have h5 : x / 4 * ‖deriv φ p‖ / 4 ≤ ‖φ q - φ p‖ := by
    refine quarter_dist h.diff h.inj (by positivity) (by change x + _ ≤ 1; linarith) ?_
    rintro ⟨w, hw, hwe⟩
    have hq1b : q ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have := h.inj (ball_sub_unit (by change x + _ ≤ 1; linarith) hw) hq1b hwe
    rw [this, mem_ball_iff_norm] at hw
    linarith
  rw [hp0, sub_zero] at h5
  calc ‖φ q - φ q'‖ ≤ 64 * ‖deriv φ 0‖ * (2 * x ^ 2) := h1.trans (by gcongr)
    _ ≤ 64 * (64 * ‖deriv φ p‖) * (2 * x ^ 2) := by gcongr
    _ = 2 ^ 17 * x * (x / 4 * ‖deriv φ p‖ / 4) := by ring
    _ ≤ 2 ^ 17 * ‖u‖ * ‖φ q‖ := by gcongr

/--
**Inside the disk**: `|z_n|` is at most a constant times the distance of `z_n` to any point
outside the basin.
-/
lemma Basin.inner {c u : ℂ} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ} (h : Basin c n u φ) {d : ℝ}
    (hd : 0 < d) (hu : ‖u‖ ≤ 1 - d) {w : ℂ} (hw : w ∉ φ '' ball 0 1) :
    ‖(f c)^[n] 0‖ ≤ 512 / d ^ 7 * ‖(f c)^[n] 0 - w‖ :=
  by
  obtain ⟨p, hp1, hp0, hpu, -, hq⟩ := h.crit hn
  obtain ⟨q, hq1, hqe⟩ := hq 1 one_pos
  rw [one_mul] at hqe
  set x := ‖p‖
  have hx0 : 0 ≤ x := norm_nonneg p
  have hd1 : d ≤ 1 := by linarith [norm_nonneg u]
  have hxd : x ≤ 1 - d :=
    by
    have h1 : 2 * x ≤ (1 - d) * (1 + x ^ 2) := hpu.trans (by gcongr)
    have h2 : d ^ 2 ≤ (1 - x) ^ 2 := by nlinarith [mul_nonneg hd.le (sq_nonneg x)]
    have := (sq_le_sq₀ hd.le (by linarith)).1 h2
    linarith
  have hqd : ‖q‖ ≤ 1 - d := by nlinarith
  rw [hqe]
  have h1 := koebe_lip h.diff h.inj (ρ := 1 - d) (by linarith) (x := p) (y := q) hxd hqd
  have h2 := (koebe_dist h.diff h.inj (ρ := 1 - d) (by linarith) hqd).2
  rw [hp0, sub_zero] at h1
  rw [sub_sub_cancel] at h1 h2
  have h3 : ‖q - p‖ ≤ 2 := (norm_sub_le _ _).trans (by change ‖q‖ + x ≤ 2; linarith)
  have h4 :=
    quarter_dist h.diff h.inj hd (p := q) (by linarith) (w := w) fun h' =>
      hw (image_mono (ball_sub_unit (by linarith)) h')
  rw [norm_sub_rev] at h4
  calc
    ‖φ q‖ ≤ 8 / d ^ 3 * (8 / d ^ 3 * ‖deriv φ q‖) * 2 := h1.trans (by gcongr)
    _ = 512 / d ^ 7 * (d * ‖deriv φ q‖ / 4) := by field_simp; ring
    _ ≤ _ := by gcongr

lemma differentiableOn_orbit {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : DifferentiableOn ℂ ψ U) (l : ℕ) :
    DifferentiableOn ℂ (fun μ => (f (ψ μ))^[l] 0) U := fun μ hμ =>
  (differentiable_J l (ψ μ, 0)).comp_differentiableWithinAt (f := fun μ => (ψ μ, (0 : ℂ)))
    (s := U) μ ((hψ μ hμ).prodMk (differentiableWithinAt_const _))

/-- **`|u| ≥ ε_V`**: near the unit circle every cycle of exact period `n₋` has a multiplier of
modulus at least `ε_V`.
The function `g = 1 - z_{n+n₋} / z_n` of the paper is `1 / G`. Inputs: Schottky's theorem ((2.8)
of the paper),
`BasinFact`, and [Jas26b, Lemma 4.1(b)] (NEW) for `j = 2`, the hypothesis `hdist`. -/
theorem mult_lower (hS : Near.Schottky) (hB : BasinFact) {εF : ℝ} (hF : 0 < εF) (hF1 : εF ≤ 1) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < ρ ∧ ρ ≤ εF / 8 ∧ ∀ (ψ : ℂ → ℂ) (nm k : ℕ), 0 < nm → 2 ≤ k →
      DifferentiableOn ℂ ψ (ball 0 (1 + εF)) →
      (∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = k * nm ∧ m (k * nm) (ψ μ) z = μ) →
      (∀ μ : ℂ, ‖μ‖ < 1 + εF → μ ≠ 0 → ∀ i j : ℕ, i < j → j ≤ 2 * (k * nm) → (f (ψ μ))^[i]
          0 ≠ (f (ψ μ))^[j] 0) →
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ μ ∈ ball ζ ρ, ∀ z, minimalPeriod (f (ψ μ)) z = nm → ε ≤ ‖m nm (ψ μ)
          z‖ := by
  set d := εF / 8
  have hd : 0 < d := by positivity
  have hd8 : d ≤ 1 / 8 := by simp only [d]; linarith
  obtain ⟨S₀, hS₀⟩ := hS.disk (512 / d ^ 7)
  set S := max S₀ 1
  have hS1 : 1 ≤ S := le_max_right _ _
  refine ⟨min (1 / (2 ^ 18 * S)) (1 / 2), d, by positivity, (min_le_right _ _).trans_lt (by
      norm_num), hd, le_rfl,
    fun ψ nm k hnm hk hψ hcyc hdist ζ hζ μ hμ z hz => ?_⟩
  set n := k * nm
  have hn : 0 < n := by positivity
  have hnmn : 2 * nm ≤ n := Nat.mul_le_mul_right _ hk
  set b : ℂ := ((1 - d : ℝ) : ℂ) * ζ
  have hbn : ‖b‖ = 1 - d := by
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hbζ : ‖ζ - b‖ = d := by
    have : ζ - b = ((d : ℝ) : ℂ) * ζ := by simp only [b]; push_cast; ring
    rw [this, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hball : ∀ w ∈ ball b (4 * d), ‖w‖ < 1 + εF ∧ w ≠ 0 := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    constructor
    · have := norm_add_le (w - b) b
      rw [sub_add_cancel, hbn] at this
      have e : εF = 8 * d := by simp only [d]; ring
      linarith
    · rintro rfl
      rw [zero_sub, norm_neg, hbn] at hw; linarith
  have hsub : ball b (4 * d) ⊆ ball 0 (1 + εF) := fun w hw => by simpa using (hball w hw).1
  have hz0 : ∀ w ∈ ball b (4 * d), (f (ψ w))^[n] 0 ≠ 0 ∧ (f (ψ w))^[n + nm] 0 ≠ 0 ∧
      (f (ψ w))^[n] 0 - (f (ψ w))^[n + nm] 0 ≠ 0 := fun w hw => by
    obtain ⟨h1, h2⟩ := hball w hw
    refine ⟨(hdist w h1 h2 0 n hn (by omega)).symm, (hdist w h1 h2 0 (n + nm) (by omega)
        (by omega)).symm,
      sub_ne_zero.2 (hdist w h1 h2 n (n + nm) (by omega) (by omega))⟩
  set G : ℂ → ℂ := fun w => (f (ψ w))^[n] 0 / ((f (ψ w))^[n] 0 - (f (ψ w))^[n + nm] 0)
  have hGd : DifferentiableOn ℂ G (ball b (4 * d)) := by
    have h1 := differentiableOn_orbit (hψ.mono hsub) n
    have h2 := differentiableOn_orbit (hψ.mono hsub) (n + nm)
    exact h1.div (h1.sub h2) fun w hw => (hz0 w hw).2.2
  have hG01 : ∀ w ∈ ball b (4 * d), G w ≠ 0 ∧ G w ≠ 1 := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := hz0 w hw
    refine ⟨div_ne_zero h1 h3, fun h => h2 ?_⟩
    rw [div_eq_one_iff_eq h3] at h
    linear_combination h
  -- at the center of the disk
  have hGb : ‖G b‖ ≤ 512 / d ^ 7 := by
    have hbb : b ∈ ball b (4 * d) := mem_ball_self (by positivity)
    obtain ⟨z', hz', hm'⟩ := hcyc b (by rw [hbn]; linarith)
    obtain ⟨φ, hφ⟩ := hB (ψ b) z' n hn hz' (by rw [hm', hbn]; linarith) (by rw [hm', hbn]; linarith)
    rw [hm'] at hφ
    obtain ⟨p, hp1, hp0, -, -, hq⟩ := hφ.crit hn
    obtain ⟨q, hq1, hqe⟩ := hq 1 one_pos
    rw [one_mul] at hqe
    have h1 := hφ.inner hn hd hbn.le (w := (f (ψ b))^[n + nm] 0) (by
      rw [add_comm, iterate_add_apply, hqe]
      refine hφ.disj nm hnm (by omega) q ?_
      rw [mem_ball_zero_iff]
      exact hq1.trans_lt (pow_lt_one₀ (norm_nonneg _) hp1 two_ne_zero))
    simp only [G]
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (hz0 b hbb).2.2)]
  have hμb : μ ∈ ball b (4 * d / 2) := by
    rw [mem_ball_iff_norm] at hμ ⊢
    have := norm_add_le (μ - ζ) (ζ - b)
    rw [sub_add_sub_cancel, hbζ] at this; linarith
  have hμ4 : μ ∈ ball b (4 * d) := ball_subset_ball (by linarith) hμb
  have hGμ : ‖G μ‖ ≤ S := (hS₀ G b (4 * d) (by positivity) hGd hG01 hGb μ hμb).trans (le_max_left
      _ _)
  obtain ⟨h1, h2, h3⟩ := hz0 μ hμ4
  -- the cycle
  set u := m nm (ψ μ) z
  by_cases hu : ‖u‖ ≤ 1 / 2
  · have hu0 : u ≠ 0 := fun h0 => by
      have h4 := zero_of_m_zero h0 (fix_of_period hz)
      obtain ⟨h5, h6⟩ := hball μ hμ4
      exact hdist μ h5 h6 0 nm hnm (by omega) h4.symm
    obtain ⟨φ, hφ⟩ := hB (ψ μ) z nm hnm hz (norm_pos_iff.2 hu0) (hu.trans_lt (by norm_num))
    have h4 := hφ.small hnm hu0 hu (j := k) (by omega)
    have e : (k + 1) * nm = n + nm := by simp only [n]; ring
    rw [e] at h4
    change ‖(f (ψ μ))^[n] 0 - (f (ψ μ))^[n + nm] 0‖ ≤ 2 ^ 17 * ‖u‖ * ‖(f (ψ μ))^[n] 0‖ at h4
    have h5 : ‖(f (ψ μ))^[n] 0‖ ≤ S * ‖(f (ψ μ))^[n] 0 - (f (ψ μ))^[n + nm] 0‖ := by
      simp only [G] at hGμ
      rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 h3)] at hGμ
    have h6 : 0 < ‖(f (ψ μ))^[n] 0‖ := norm_pos_iff.2 h1
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h7 : 1 * ‖(f (ψ μ))^[n] 0‖ ≤ (S * (2 ^ 17 * ‖u‖)) * ‖(f (ψ μ))^[n] 0‖ := by
      rw [one_mul]
      calc _ ≤ S * (2 ^ 17 * ‖u‖ * ‖(f (ψ μ))^[n] 0‖) := h5.trans (by gcongr)
        _ = _ := by ring
    have h8 := le_of_mul_le_mul_right h7 h6
    have : 0 ≤ S * ‖u‖ := by positivity
    nlinarith
  · push Not at hu
    exact (min_le_right _ _).trans hu.le

/-! ## 5. The function `Z` near `μ = 1`, from the chart of the parent -/

/-- A primitive `k`-th root of unity is at distance at least `1/k` from `1`. -/
lemma root_dist {ξ : ℂ} {k : ℕ} (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) :
    1 / (k : ℝ) ≤ ‖ξ - 1‖ :=
  by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  by_contra h
  push Not at h
  rw [lt_div_iff₀ hk0] at h
  have h1 : ∀ j : ℕ, ‖ξ ^ j - 1‖ ≤ j * ‖ξ - 1‖ :=
    by
    intro j
    induction j with
    | zero => simp
    | succ j
      ih =>
      have e : ξ ^ (j + 1) - 1 = ξ ^ j * (ξ - 1) + (ξ ^ j - 1) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hn, one_pow, one_mul]
      push_cast; linarith
  have h2 : ∀ j ∈ Finset.range k, 0 < (ξ ^ j).re := fun j hj =>
    by
    have h3 : ‖ξ ^ j - 1‖ < 1 :=
      by
      refine (h1 j).trans_lt (lt_of_le_of_lt ?_ h)
      rw [mul_comm]; gcongr; exact (Finset.mem_range.1 hj).le
    have h4 := (abs_lt.1 ((abs_re_le_norm _).trans_lt h3)).1
    simp only [sub_re, one_re] at h4; linarith
  have h5 : 0 < (∑ j ∈ Finset.range k, ξ ^ j).re := by
    rw [re_sum]; exact Finset.sum_pos h2 ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [hξ.geom_sum_eq_zero (by omega)] at h5
  simp at h5

/-- The chart of the parent is univalent on `D(ξ, 2κ/k)`. -/
lemma parent_inj {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {ψp : ℂ → ℂ}
    (h : Chart.IsChart' κ ψp) {k : ℕ} (hk : 2 ≤ k) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ k) : InjOn ψp (ball ξ (2 * κ / k)) :=
  by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases h with h | rfl
  · refine
      (h.inj_circle ξ (hξ.norm'_eq_one (by omega))).mono (ball_subset_ball ?_)
    rw [div_le_iff₀ hk0]; nlinarith [hκ.1]
  · intro v hv w hw he
    rw [mem_ball_iff_norm] at hv hw
    have h1 : (v - w) * (2 - (v + w)) = 0 := by
      simp only [Chart.cardioid] at he; linear_combination 4 * he
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · exfalso
      have h3 : 2 * (ξ - 1) = -((v - ξ) + (w - ξ)) := by linear_combination -h2
      have h4 := norm_add_le (v - ξ) (w - ξ)
      rw [← norm_neg, ← h3, norm_mul, Complex.norm_ofNat] at h4
      have h5 := root_dist hk hξ
      have h6 : 2 * κ / k < 1 / k := by gcongr; linarith [hκ.2]
      linarith

/-- **`Z` near `1` and for large `k`** (first step of the proof of Lemma 5.3): `Z = k² log(ψp⁻¹ ∘
ψ / ξ)` on every convex
open set `U ∋ 1` of radius `R` about `1` with `C R ≤ k`. For `k ≥ 3 C` this is the whole disk
`D(0, 1 + κ/2)`; for all `k`
it is `D(1, 1/C)`. -/
lemma near {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ψp ψ : ℂ → ℂ) (k : ℕ)
    (ξ : ℂ),
    Chart.IsChart' κ ψp → Chart.IsChart κ ψ → 2 ≤ k → IsPrimitiveRoot ξ k → ψ 1 = ψp ξ →
    deriv ψ 1 = -(ξ * deriv ψp ξ) / k ^ 2 → ∀ (U : Set ℂ) (R : ℝ), IsOpen U → (1 : ℂ)
        ∈ U → U ⊆ ball 0 (1 + κ / 2) →
    (∀ μ ∈ U, ‖μ - 1‖ ≤ R) → C * R ≤ k →
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z U ∧ Z 1 = 0 ∧ deriv Z 1 = -1 ∧ ∀ μ ∈ U, ‖Z μ‖ ≤ C * ‖μ - 1‖ ∧
      ψp (ξ * exp (Z μ / k ^ 2)) = ψ μ ∧ ‖ξ * exp (Z μ / k ^ 2) - ξ‖ ≤ C * ‖μ - 1‖ / k ^ 2 ∧
      ξ * exp (Z μ / k ^ 2) ∈ ball ξ (2 * κ / k) := by
  obtain ⟨A, hA1, hA⟩ := Chart.chart_deriv koebe hκ
  obtain ⟨hκ0, hκ1⟩ := hκ
  have hA0 : 0 < A := by linarith
  have hC5 : 5 * A ^ 2 ≤ 5 * A ^ 2 / κ := by
    rw [le_div_iff₀ hκ0]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hC10 : 10 * A ^ 2 ≤ 10 * A ^ 2 / κ := by
    rw [le_div_iff₀ hκ0]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨10 * A ^ 2 / κ, by nlinarith, fun ψp ψ k ξ hp hc hk hξ hroot hder U R hU h1U hUs hR hRk
      => ?_⟩
  set C := 10 * A ^ 2 / κ
  have hC0 : 0 < C := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hξn : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξn]; exact one_pos)
  set D := ball ξ (2 * κ / k)
  have hr0 : 0 < 2 * κ / k := by positivity
  have hrκ : 2 * κ / k ≤ κ := by rw [div_le_iff₀ hk0]; nlinarith
  have hDsub : D ⊆ ball 0 (1 + κ) := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - ξ) ξ
    rw [sub_add_cancel, hξn] at this; linarith
  have hpd : DifferentiableOn ℂ ψp D := hp.diff.mono hDsub
  have hpi : InjOn ψp D := parent_inj ⟨hκ0, hκ1⟩ hp hk hξ
  set s := ‖deriv ψp ξ‖
  have hs : 0 < s := koebe.deriv_ne hr0 hpd hpi
  -- the size of `ψ μ - ψ 1`
  have hn1 : ‖(1 : ℂ)‖ < 1 + κ / 2 := by rw [norm_one]; linarith
  have hd1 : ‖deriv ψ 1‖ = s / k ^ 2 := by
    rw [hder, norm_div, norm_neg, norm_mul, hξn, one_mul, norm_pow, Complex.norm_natCast]
  have hinc : ∀ μ ∈ U, ‖ψ μ - ψp ξ‖ ≤ A ^ 2 * (s / k ^ 2) * ‖μ - 1‖ := fun μ hμ => by
    rw [← hroot]
    refine Chart.incr_le hκ0 hc.diff (fun w hw => ?_) hn1 (by simpa using hUs hμ)
    calc _ ≤ A * ‖deriv ψ 0‖ := (hA ψ hc w hw).1
      _ ≤ A * (A * ‖deriv ψ 1‖) := by gcongr; exact (hA ψ hc 1 hn1).2
      _ = _ := by rw [hd1]; ring
  -- the inverse branch
  have hex : ∀ μ ∈ U, ∀ r : ℝ, r ≤ 2 * κ / k → 5 * A ^ 2 * ‖μ - 1‖ / k ^ 2 ≤ r → 0 < r →
      ∃ w ∈ ball ξ r, ψp w = ψ μ := fun μ hμ r hr1 hr2 hr3 => by
    have h2 := koebe.quarter hr3 (hpd.mono (ball_subset_ball hr1)) (hpi.mono (ball_subset_ball hr1))
    refine h2 ?_
    rw [mem_ball_iff_norm]
    rcases eq_or_ne μ 1 with rfl | hne
    · rw [hroot, sub_self, norm_zero]; positivity
    · have h3 : 0 < ‖μ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      calc _ ≤ A ^ 2 * (s / k ^ 2) * ‖μ - 1‖ := hinc μ hμ
        _ < 5 / 4 * (A ^ 2 * (s / k ^ 2) * ‖μ - 1‖) := by
            have : 0 < A ^ 2 * (s / k ^ 2) * ‖μ - 1‖ := by positivity
            linarith
        _ = 5 * A ^ 2 * ‖μ - 1‖ / k ^ 2 * s / 4 := by ring
        _ ≤ _ := by gcongr
  have hsmall : ∀ μ ∈ U, 5 * A ^ 2 * ‖μ - 1‖ / k ^ 2 ≤ κ / (2 * k) := fun μ hμ => by
    have h2 : C * ‖μ - 1‖ ≤ k := le_trans (by gcongr; exact hR μ hμ) hRk
    have h3 : 10 * A ^ 2 * ‖μ - 1‖ ≤ k * κ := by
      have : C * ‖μ - 1‖ = 10 * A ^ 2 * ‖μ - 1‖ / κ := by simp only [C]; ring
      rwa [this, div_le_iff₀ hκ0] at h2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hκk : κ / (2 * k) < 2 * κ / k := by
    rw [div_lt_div_iff₀ (by positivity) hk0]; nlinarith [mul_pos hκ0 hk0]
  set w : ℂ → ℂ := fun μ => invFunOn ψp D (ψ μ)
  have himg : ∀ μ ∈ U, ψ μ ∈ ψp '' D := fun μ hμ => by
    obtain ⟨v, hv, he⟩ := hex μ hμ _ le_rfl ((hsmall μ hμ).trans hκk.le) hr0
    exact ⟨v, hv, he⟩
  have hwD : ∀ μ ∈ U, w μ ∈ D := fun μ hμ => invFunOn_mem (himg μ hμ)
  have hwe : ∀ μ ∈ U, ψp (w μ) = ψ μ := fun μ hμ => invFunOn_eq (himg μ hμ)
  have hwn : ∀ μ ∈ U, ‖w μ - ξ‖ ≤ 5 * A ^ 2 * ‖μ - 1‖ / k ^ 2 := fun μ hμ => by
    refine le_of_forall_pos_lt_add fun e he => ?_
    obtain ⟨v, hv, hve⟩ := hex μ hμ (min (2 * κ / k) (5 * A ^ 2 * ‖μ - 1‖ / k ^ 2 + e))
        (min_le_left _ _)
      (le_min ((hsmall μ hμ).trans hκk.le) (by linarith)) (lt_min hr0 (by positivity))
    have hvw : v = w μ := hpi (ball_subset_ball (min_le_left _ _) hv) (hwD μ hμ) (hve.trans (hwe μ
        hμ).symm)
    rw [mem_ball_iff_norm, hvw] at hv
    exact hv.trans_le (min_le_right _ _)
  have hw1 : w 1 = ξ := by
    have := hwn 1 h1U
    rw [sub_self, norm_zero, mul_zero, zero_div] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hψa : ∀ μ ∈ U, DifferentiableAt ℂ ψ μ := fun μ hμ =>
    hc.diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hUs hμ)))
  have hp0 : ∀ v ∈ D, deriv ψp v ≠ 0 := fun v hv => Koebe.deriv_ne_zero_of_injOn isOpen_ball hpd
      hpi hv
  have hwd : ∀ μ ∈ U, HasDerivAt w ((deriv ψp (w μ))⁻¹ * deriv ψ μ) μ := fun μ hμ => by
    have h2 := Chart.hasDerivAt_invFunOn isOpen_ball hpd hpi (hwD μ hμ) (hp0 _ (hwD μ hμ))
    exact h2.comp_of_eq μ (hψa μ hμ).hasDerivAt (hwe μ hμ)
  -- the logarithm
  have hq : ∀ μ ∈ U, ‖w μ / ξ - 1‖ ≤ 5 * A ^ 2 * ‖μ - 1‖ / k ^ 2 := fun μ hμ => by
    have : w μ / ξ - 1 = (w μ - ξ) / ξ := by field_simp
    rw [this, norm_div, hξn, div_one]; exact hwn μ hμ
  have hq4 : ∀ μ ∈ U, ‖w μ / ξ - 1‖ ≤ 1 / 2 := fun μ hμ => by
    refine ((hq μ hμ).trans (hsmall μ hμ)).trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hslit : ∀ μ ∈ U, w μ / ξ ∈ slitPlane := fun μ hμ => by
    refine Or.inl ?_
    have := (abs_le.1 ((abs_re_le_norm _).trans (hq4 μ hμ))).1
    simp only [sub_re, one_re] at this; linarith
  have hkc : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk0.ne')
  have hexp : ∀ μ ∈ U, ξ * exp ((k : ℂ) ^ 2 * log (w μ / ξ) / k ^ 2) = w μ := fun μ hμ => by
    rw [mul_div_cancel_left₀ _ hkc, exp_log (slitPlane_ne_zero (hslit μ hμ))]; field_simp
  have hZd : ∀ μ ∈ U, HasDerivAt (fun μ => (k : ℂ) ^ 2 * log (w μ / ξ))
      ((k : ℂ) ^ 2 * ((deriv ψp (w μ))⁻¹ * deriv ψ μ / ξ / (w μ / ξ))) μ := fun μ hμ =>
    (((hwd μ hμ).div_const ξ).clog (hslit μ hμ)).const_mul _
  refine ⟨fun μ => (k : ℂ) ^ 2 * log (w μ / ξ), fun μ hμ => (hZd μ
      hμ).differentiableAt.differentiableWithinAt, ?_, ?_,
    fun μ hμ => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [hw1, div_self hξ0]
  · have hs' : deriv ψp ξ ≠ 0 := norm_pos_iff.1 hs
    have hkc' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [(hZd 1 h1U).deriv, hw1, hder]; field_simp
  · have h2 := Complex.norm_log_one_add_half_le_self (z := w μ / ξ - 1) (hq4 μ hμ)
    rw [add_sub_cancel] at h2
    simp only
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ (k : ℝ) ^ 2 * (3 / 2 * (5 * A ^ 2 * ‖μ - 1‖ / k ^ 2)) := by
          gcongr; exact h2.trans (by gcongr; exact hq μ hμ)
      _ = 15 / 2 * A ^ 2 * ‖μ - 1‖ := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg A]
  · rw [hexp μ hμ]; exact hwe μ hμ
  · rw [hexp μ hμ]
    refine (hwn μ hμ).trans ?_
    gcongr; nlinarith [sq_nonneg A]
  · rw [hexp μ hμ]; exact hwD μ hμ

/-! ## 6. The area bound -/

/--
Two continuous logarithms of the same function that agree at a point agree on a connected set.
-/
lemma log_unique {S : Set ℂ} (hS : IsPreconnected S) {l₁ l₂ : ℂ → ℂ}
    (h1 : ContinuousOn l₁ S) (h2 : ContinuousOn l₂ S)
    (he : ∀ x ∈ S, exp (l₁ x) = exp (l₂ x)) {x₀ : ℂ} (hx₀ : x₀ ∈ S) (h0 : l₁ x₀ = l₂ x₀) :
    EqOn l₁ l₂ S := fun x hx =>
  by
  have :=
    Lin.lift_sub_log hS (L := fun x => l₁ x - l₂ x) (v := fun _ => 1) (κ := 1) (h1.sub h2)
      continuousOn_const (fun _ _ => one_mem_slitPlane)
      (fun x hx => by rw [exp_sub, he x hx, div_self (exp_ne_zero _), one_mul]) hx hx₀
  simp only [h0, sub_self, log_one, sub_zero] at this
  exact sub_eq_zero.1 this

/-- `log β` with the multiplier `β = 1 + |1 - μ|² / (1 - |μ|²)` of (5.1). -/
noncomputable def lb (μ : ℂ) : ℝ := Real.log (1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2))

/-- The maps `E = ψ ∘ b_i⁻¹ ∘ Φ` of the paper, for all `μ ∈ 𝔻`: `mm μ` is the multiplier `μ₋`. The
properties of each
`E μ` are the hypotheses of Lemma 3.6 with `λ = μ₋`, `r = k`; `cont` is the joint continuity in
`(μ, w)`, which the paper
gets from local linearization and Lemma 5.1(b). Source: [Jas26b, Appendix B.3 and Lemma 5.1(b)],
NEW but routine;
Not constructed in this file.
PROVED where used (`AMap.exists_areaMap_sat`); the labels give the origin. -/
structure AreaMap (k : ℕ) (mm : ℂ → ℂ) (E : ℂ → ℂ → ℂ) : Prop where
  diff : ∀ μ ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (E μ) Lin.uhp
  ne : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w ∈ Lin.uhp, E μ w ≠ 0
  scale : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w ∈ Lin.uhp,
    E μ ((1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) : ℝ) * w) = mm μ ^ k * E μ w
  inj : ∀ μ ∈ ball (0 : ℂ) 1, ∀ w ∈ Lin.uhp, ∀ w' ∈ Lin.uhp, ∀ j : ℤ, E μ w / E μ w' = mm μ ^ j →
    ∃ i : ℤ, w / w' = ((1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) : ℝ) : ℂ) ^ i
  cont : ContinuousOn (fun p : ℂ × ℂ => E p.1 p.2) (ball 0 1 ×ˢ Lin.uhp)

lemma one_sub_pos {μ : ℂ} (h : ‖μ‖ < 1) : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]

lemma ne_one {μ : ℂ} (h : ‖μ‖ < 1) : 0 < ‖1 - μ‖ := norm_pos_iff.2 fun h0 => by
  rw [← sub_eq_zero.1 h0, norm_one] at h; exact lt_irrefl _ h

lemma beta_gt {μ : ℂ} (h : ‖μ‖ < 1) : 1 < 1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) := by
  have := one_sub_pos h; have := ne_one h
  linarith [show 0 < ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) by positivity]

lemma lb_pos {μ : ℂ} (h : ‖μ‖ < 1) : 0 < lb μ := Real.log_pos (beta_gt h)

lemma continuousOn_lb : ContinuousOn lb (ball 0 1) := fun μ hμ => by
  have h : ‖μ‖ < 1 := by simpa using hμ
  have h1 := (one_sub_pos h).ne'
  have h2 := (one_pos.trans (beta_gt h)).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold lb
  exact (continuousAt_const.add ((by fun_prop : ContinuousAt (fun μ : ℂ => ‖1 - μ‖ ^ 2) μ).div
    (by fun_prop) h1)).log h2

lemma strip_add {s : ℂ} (hs : s ∈ Cyl.strip) (x : ℝ) : s + x ∈ Cyl.strip := by
  simpa [Cyl.strip] using hs

/-- `AreaMap.exists_nu`, and `ν(μ)` is the increment of a branch of `log E(eˢ)`. -/
lemma AreaMap.exists_nu' {k : ℕ} {mm : ℂ → ℂ} {E : ℂ → ℂ → ℂ} (h : AreaMap k mm E)
    (hmm : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖mm μ‖) :
    ∃ ν : ℂ → ℂ,
      ContinuousOn ν (ball 0 1) ∧
        ∀ μ ∈ ball (0 : ℂ) 1,
          (exp (ν μ) = mm μ ^ k ∧ ‖ν μ‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb μ) ∧
            ∃ l : ℂ → ℂ,
              DifferentiableOn ℂ l Cyl.strip ∧
                (∀ s ∈ Cyl.strip, exp (l s) = E μ (exp s)) ∧
                  ∀ s ∈ Cyl.strip, l (s + lb μ) = l s + ν μ :=
  by
  have hs0 : (((π / 2 : ℝ) : ℂ) * I) ∈ Cyl.strip := by
    have := Real.pi_pos; constructor <;> simp <;> linarith
  set s₀ : ℂ := ((π / 2 : ℝ) : ℂ) * I
  have hconvs : Convex ℝ Cyl.strip :=
    by
    have : Cyl.strip = Complex.im ⁻¹' Ioo 0 π := rfl
    rw [this]; exact (convex_Ioo 0 π).linear_preimage Complex.imLm
  have hl :
    ∀ μ,
      ∃ l : ℂ → ℂ,
        μ ∈ ball (0 : ℂ) 1 →
          DifferentiableOn ℂ l Cyl.strip ∧ ∀ s ∈ Cyl.strip, exp (l s) = E μ (exp s) :=
    fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨l, h1, h2⟩ :=
        Lin.exists_log Cyl.isOpen_strip hconvs ⟨_, hs0⟩ (f := fun s => E μ (exp s))
          ((h.diff μ hμ).comp (by fun_prop) fun s hs => Lin.exp_mem_uhp hs)
          (fun s hs => h.ne μ hμ _ (Lin.exp_mem_uhp hs))
      exact ⟨l, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hμ⟩
  choose l hl using hl
  have hν :
    ∀ μ,
      ∃ ν : ℂ,
        μ ∈ ball (0 : ℂ) 1 →
          (∀ s ∈ Cyl.strip, l μ (s + lb μ) = l μ s + ν) ∧
            exp ν = mm μ ^ k ∧ ‖ν‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb μ :=
    fun μ => by
    by_cases hμ : μ ∈ ball (0 : ℂ) 1
    · obtain ⟨ν, h1, h2, h3⟩ :=
        Cyl.lemma_3_6 (beta_gt (by simpa using hμ)) (hmm μ hμ) k
          (fun w hw => h.ne μ hμ w hw) (fun w hw => h.scale μ hμ w hw)
          (fun w w' hw hw' j he => h.inj μ hμ w hw w' hw' j he) (hl μ hμ).1 (hl μ hμ).2
      exact ⟨ν, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' hμ⟩
  choose ν hν using hν
  refine
    ⟨ν, fun μ₁ hμ₁ => ?_, fun μ hμ =>
      ⟨(hν μ hμ).2, l μ, (hl μ hμ).1, (hl μ hμ).2, (hν μ hμ).1⟩⟩
      -- continuity at `μ₁`
  refine ContinuousAt.continuousWithinAt ?_
  have hμn := isOpen_ball.mem_nhds hμ₁
  have hlbc : ContinuousAt lb μ₁ := continuousOn_lb.continuousAt hμn
  rw [Metric.continuousAt_iff']
  intro e he
  set e' := min (e / 8) (1 / 2)
  have he' : 0 < e' := by
    positivity
      -- the compact segment
  set P : Set ℂ := (fun x : ℝ => s₀ + x) '' Icc 0 (lb μ₁ + 1)
  have hP : IsCompact P := isCompact_Icc.image (by fun_prop)
  have hPc : IsPreconnected P := isPreconnected_Icc.image _ (by fun_prop)
  have hPs : P ⊆ Cyl.strip := by rintro _ ⟨x, -, rfl⟩; exact strip_add hs0 x
  have hclose : ∀ᶠ μ in 𝓝 μ₁, ∀ s ∈ P, ‖E μ (exp s) / E μ₁ (exp s) - 1‖ < e' :=
    by
    refine hP.eventually_forall_of_forall_eventually fun s hs => ?_
    have hsu := Lin.exp_mem_uhp (hPs hs)
    have hopen : IsOpen (ball (0 : ℂ) 1 ×ˢ Lin.uhp) := isOpen_ball.prod Lin.isOpen_uhp
    have c0 : ContinuousAt (fun p : ℂ × ℂ => E p.1 p.2) (μ₁, exp s) :=
      h.cont.continuousAt (hopen.mem_nhds ⟨hμ₁, hsu⟩)
    have c1 : ContinuousAt (fun p : ℂ × ℂ => E p.1 (exp p.2)) (μ₁, s) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => E p.1 p.2) (f := fun p : ℂ × ℂ =>
        (p.1, exp p.2)) c0 (by fun_prop)
    have c2 : ContinuousAt (fun p : ℂ × ℂ => E μ₁ (exp p.2)) (μ₁, s) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => E p.1 p.2) (f := fun p : ℂ × ℂ =>
        (μ₁, exp p.2)) c0 (by fun_prop)
    have hne : E μ₁ (exp s) ≠ 0 := h.ne μ₁ hμ₁ _ hsu
    have c3 :
      ContinuousAt (fun p : ℂ × ℂ => ‖E p.1 (exp p.2) / E μ₁ (exp p.2) - 1‖) (μ₁, s) :=
      ((c1.div c2 hne).sub continuousAt_const).norm
    refine c3.eventually (gt_mem_nhds ?_)
    simp [div_self hne, he']
  have hl₁c : ContinuousOn (l μ₁) Cyl.strip := (hl μ₁ hμ₁).1.continuousOn
  have hinc : ∀ᶠ μ in 𝓝 μ₁, dist (l μ₁ (s₀ + lb μ)) (l μ₁ (s₀ + lb μ₁)) < e / 4 :=
    by
    have c : ContinuousAt (fun μ => l μ₁ (s₀ + lb μ)) μ₁ :=
      by
      refine
        ContinuousAt.comp (g := l μ₁) (f := fun μ => s₀ + (lb μ : ℂ))
          (hl₁c.continuousAt (Cyl.isOpen_strip.mem_nhds (strip_add hs0 _))) ?_
      exact continuousAt_const.add (Complex.continuous_ofReal.continuousAt.comp hlbc)
    exact Metric.continuousAt_iff'.1 c _ (by positivity)
  filter_upwards [hclose, hinc, hμn,
    hlbc.eventually (gt_mem_nhds (lt_add_one (lb μ₁)))] with μ h1 h2 hμ h3
  have hlbμ := lb_pos (μ := μ) (by simpa using hμ)
  have hlb₁ := lb_pos (μ := μ₁) (by simpa using hμ₁)
  have hp0 : s₀ ∈ P := ⟨0, ⟨le_rfl, by linarith⟩, by simp⟩
  have hp1 : s₀ + lb μ ∈ P := ⟨lb μ, ⟨hlbμ.le, h3.le⟩, rfl⟩
  set q : ℂ → ℂ := fun s => E μ (exp s) / E μ₁ (exp s)
  have hqs : ∀ s ∈ P, q s ∈ slitPlane := fun s hs =>
    by
    refine Or.inl ?_
    have := (abs_lt.1 ((abs_re_le_norm _).trans_lt (h1 s hs))).1
    simp only [sub_re, one_re] at this
    linarith [min_le_right (e / 8) (1 / 2 : ℝ)]
  have hqc : ContinuousOn q P :=
    by
    have a1 : ContinuousOn (fun s => E μ (exp s)) P :=
      ((h.diff μ hμ).continuousOn).comp (by fun_prop) fun s hs => Lin.exp_mem_uhp (hPs hs)
    have a2 : ContinuousOn (fun s => E μ₁ (exp s)) P :=
      ((h.diff μ₁ hμ₁).continuousOn).comp (by fun_prop) fun s hs => Lin.exp_mem_uhp (hPs hs)
    exact a1.div a2 fun s hs => h.ne μ₁ hμ₁ _ (Lin.exp_mem_uhp (hPs hs))
  have h4 :=
    Lin.lift_sub_log hPc (L := fun s => l μ s - l μ₁ s) (v := q) (κ := 1)
      (((hl μ hμ).1.continuousOn.mono hPs).sub (hl₁c.mono hPs)) hqc hqs
      (fun s hs => by
        rw [exp_sub, (hl μ hμ).2 s (hPs hs), (hl μ₁ hμ₁).2 s (hPs hs), one_mul])
      hp1 hp0
  have h5 := (hν μ hμ).1 s₀ hs0
  have h6 := (hν μ₁ hμ₁).1 s₀ hs0
  have hlog : ∀ s ∈ P, ‖log (q s)‖ ≤ e / 4 := fun s hs =>
    by
    have h7 := (h1 s hs).le
    have h8 :=
      Complex.norm_log_one_add_half_le_self (z := q s - 1) (h7.trans (min_le_right _ _))
    rw [add_sub_cancel] at h8
    have := h7.trans (min_le_left _ _)
    linarith
  have e1 :
    ν μ - ν μ₁ =
      (l μ₁ (s₀ + lb μ) - l μ₁ (s₀ + lb μ₁)) + (log (q (s₀ + lb μ)) - log (q s₀)) :=
    by linear_combination h4 - h5 + h6
  rw [dist_eq_norm, e1]
  rw [dist_eq_norm] at h2
  have :=
    norm_add_le (l μ₁ (s₀ + lb μ) - l μ₁ (s₀ + lb μ₁)) (log (q (s₀ + lb μ)) - log (q s₀))
  have := norm_sub_le (log (q (s₀ + lb μ))) (log (q s₀))
  linarith [hlog _ hp0, hlog _ hp1]

/-- The logarithm `ν(μ)` of `μ₋^k` given by Lemma 3.6 depends continuously on `μ`. -/
lemma AreaMap.exists_nu {k : ℕ} {mm : ℂ → ℂ} {E : ℂ → ℂ → ℂ} (h : AreaMap k mm E)
    (hmm : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖mm μ‖) :
    ∃ ν : ℂ → ℂ,
      ContinuousOn ν (ball 0 1) ∧
        ∀ μ ∈ ball (0 : ℂ) 1,
          exp (ν μ) = mm μ ^ k ∧ ‖ν μ‖ ^ 2 ≤ 2 * Real.log ‖mm μ‖ * lb μ :=
  let ⟨ν, h1, h2⟩ := h.exists_nu' hmm;
  ⟨ν, h1, fun μ hμ => (h2 μ hμ).1⟩

/-- `β → 1` as `μ → 1` along the radius. -/
lemma lb_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : lb x ≤ 1 - x := by
  have h2 : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have h3 : ‖1 - (x : ℂ)‖ = 1 - x := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  unfold lb
  rw [h2, h3]
  have h4 : (1 - x) ^ 2 / (1 - x ^ 2) = (1 - x) / (1 + x) := by
    have : 1 - x ≠ 0 := by linarith
    have : 1 + x ≠ 0 := by linarith
    have e : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [e]; field_simp
  rw [h4]
  have h5 : 0 ≤ (1 - x) / (1 + x) := div_nonneg (by linarith) (by linarith)
  have h6 := Real.log_le_sub_one_of_pos (x := 1 + (1 - x) / (1 + x)) (by linarith)
  have h7 : (1 - x) / (1 + x) ≤ 1 - x := div_le_self (by linarith) (by linarith)
  linarith

/-- **The area bound** `|Z|² ≤ 2 log β Re Z` of the proof of Lemma 5.3: `ν = Z / k`, since the
difference is continuous with
values in `2πiℤ` and tends to `0` along the radius to `1`. -/
theorem area_bound {k : ℕ} (hk : 0 < k) {mm Z : ℂ → ℂ} {ξ : ℂ} (hξ : ξ ^ k = 1) {E : ℂ → ℂ → ℂ}
    (h : AreaMap k mm E)
    (hmm : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖mm μ‖) (hZ : ContinuousOn Z (ball 0 1))
    (hZm : ∀ μ ∈ ball (0 : ℂ) 1, mm μ = ξ * exp (Z μ / k ^ 2)) (hZ1 : Tendsto Z (𝓝[ball 0 1] 1)
        (𝓝 0)) :
    ∀ μ ∈ ball (0 : ℂ) 1, ‖Z μ‖ ^ 2 ≤ 2 * lb μ * (Z μ).re := by
  obtain ⟨ν, hνc, hν⟩ := h.exists_nu hmm
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hξn : ‖ξ‖ = 1 := norm_eq_one_of_pow_eq_one hξ hk.ne'
  have hlog : ∀ μ ∈ ball (0 : ℂ) 1, Real.log ‖mm μ‖ = (Z μ).re / k ^ 2 := fun μ hμ => by
    rw [hZm μ hμ, norm_mul, hξn, one_mul, Complex.norm_exp, Real.log_exp]
    have : Z μ / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Z μ := by push_cast; ring
    rw [this, re_ofReal_mul]; ring
  have hexp : ∀ μ ∈ ball (0 : ℂ) 1, exp (ν μ - Z μ / k) = 1 := fun μ hμ => by
    rw [exp_sub, (hν μ hμ).1, hZm μ hμ, mul_pow, hξ, one_mul, ← exp_nat_mul]
    have : (k : ℂ) * (Z μ / k ^ 2) = Z μ / k := by field_simp
    rw [this, div_self (exp_ne_zero _)]
  -- the difference is constant
  have hconst : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ν x - Z x / k = ν y - Z y / k :=
      fun x hx y hy => by
    have := Lin.lift_sub_log (convex_ball (0 : ℂ) 1).isPreconnected (L := fun x => ν x - Z x / k)
        (v := fun _ => 1)
      (κ := 1) (hνc.sub (hZ.div_const _)) continuousOn_const (fun _ _ => one_mem_slitPlane)
      (fun x hx => by rw [hexp x hx, one_mul]) hx hy
    simpa using this
  -- the radius
  have hrad : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝[ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s :=
        Iio 1))
      simpa using this
    · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
  have hZr := hZ1.comp hrad
  have hνr : Tendsto (fun x : ℝ => ν x) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => ‖ν x‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => 2 * (‖Z x‖ / k ^ 2) * (1 - x)) (𝓝[<] 1) (𝓝 (2 * (‖(0 : ℂ)‖ /
          k ^ 2) * (1 - 1))) := by
        refine ((hZr.norm.div_const _).const_mul 2).mul ?_
        exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      rw [sub_self, mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun x => by positivity) ?_
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
      refine (hν x hxb).2.trans ?_
      have h3 : 0 ≤ Real.log ‖mm x‖ := (Real.log_pos (hmm x hxb)).le
      have h4 : Real.log ‖mm x‖ ≤ ‖Z x‖ / k ^ 2 := by
        rw [hlog x hxb]; gcongr; exact (le_abs_self _).trans (abs_re_le_norm _)
      have h5 := lb_real hx.1 hx.2
      have h6 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
      calc _ ≤ 2 * Real.log ‖mm x‖ * (1 - x) := by gcongr
        _ ≤ _ := by gcongr
    have h7 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h7
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h7.congr fun x => ?_)
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hzero : ∀ x ∈ ball (0 : ℂ) 1, ν x = Z x / k := fun x hx => by
    have h1 : Tendsto (fun y : ℝ => ν y - Z y / k) (𝓝[<] 1) (𝓝 (0 - 0 / k)) := hνr.sub
        (hZr.div_const _)
    have h2 : Tendsto (fun y : ℝ => ν y - Z y / k) (𝓝[<] 1) (𝓝 (ν x - Z x / k)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with y hy
      refine hconst x hx y ?_
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
    have h3 := tendsto_nhds_unique h2 h1
    rw [zero_div, sub_zero] at h3
    exact sub_eq_zero.1 h3
  intro μ hμ
  have h1 := (hν μ hμ).2
  rw [hzero μ hμ, hlog μ hμ, norm_div, Complex.norm_natCast, div_pow] at h1
  have h2 : 2 * ((Z μ).re / k ^ 2) * lb μ = 2 * lb μ * (Z μ).re / k ^ 2 := by ring
  rw [h2] at h1
  exact (div_le_div_iff_of_pos_right (by positivity)).1 h1

/--
**`|μ₋ - 1| ≥ 1/(C l)`**, for `k ≤ k₀`; the constant depends on `k₀`, which is absolute in the
proof of Lemma 5.3.
-/
lemma away_of_area {k k₀ : ℕ} (hk : 2 ≤ k) (hk₀ : k ≤ k₀) {ξ Zv : ℂ}
    (hξ : IsPrimitiveRoot ξ k) {L : ℝ} (hL : 0 < L) (h : ‖Zv‖ ^ 2 ≤ 2 * L * Zv.re) :
    min (1 / (2 * (k₀ : ℝ))) (1 / (32 * L)) ≤ ‖ξ * exp (Zv / k ^ 2) - 1‖ :=
  by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hξn : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hwn : ‖Zv / (k : ℂ) ^ 2‖ = ‖Zv‖ / k ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
  by_cases hs : ‖Zv‖ ≤ k / 4
  · refine (min_le_left _ _).trans ?_
    have h1 : ‖Zv‖ / k ^ 2 ≤ 1 / (4 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 := Complex.norm_exp_sub_one_le (x := Zv / (k : ℂ) ^ 2) (by rw [hwn]; linarith)
    rw [hwn] at h3
    have h4 := root_dist hk hξ
    have e : ξ * exp (Zv / k ^ 2) - 1 = (ξ - 1) + ξ * (exp (Zv / k ^ 2) - 1) := by ring
    have h5 := norm_sub_le_norm_add (ξ - 1) (ξ * (exp (Zv / k ^ 2) - 1))
    rw [← e, norm_mul, hξn, one_mul] at h5
    have h6 : 1 / (2 * (k₀ : ℝ)) ≤ 1 / (2 * k) := by gcongr
    have h7 : 1 / (k : ℝ) - 2 * (1 / (4 * k)) = 1 / (2 * k) := by field_simp; ring
    linarith
  · push Not at hs
    refine (min_le_right _ _).trans ?_
    have h1 : (k : ℝ) ^ 2 / (32 * L) ≤ Zv.re :=
      by
      rw [div_le_iff₀ (by positivity)]
      have : ((k : ℝ) / 4) ^ 2 ≤ ‖Zv‖ ^ 2 := by gcongr
      nlinarith
    have h2 : ‖ξ * exp (Zv / k ^ 2)‖ = Real.exp (Zv.re / k ^ 2) :=
      by
      rw [norm_mul, hξn, one_mul, Complex.norm_exp]
      have : Zv / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Zv := by push_cast; ring
      rw [this, re_ofReal_mul]; congr 1; ring
    have h3 := norm_sub_norm_le (ξ * exp (Zv / k ^ 2)) 1
    rw [h2, norm_one] at h3
    have h4 := Real.add_one_le_exp (Zv.re / k ^ 2)
    have h5 : 1 / (32 * L) ≤ Zv.re / k ^ 2 :=
      by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (k : ℝ) ^ 2 / (32 * L) := by ring
        _ ≤ _ := h1
    linarith

/-! ## 7. At most one attracting cycle -/

/-- Inverse branches of `f_c^j` on a disk without the critical values. -/
lemma inverse_branch (c : ℂ) {a : ℂ} {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ∀ w : ℂ,
      (∀ i, 1 ≤ i → i ≤ j → (f c)^[i] 0 ∉ ball a R) →
        (f c)^[j] w ∈ ball a R →
          ∃ G : ℂ → ℂ,
            DifferentiableOn ℂ G (ball a R) ∧
              (∀ z ∈ ball a R, (f c)^[j] (G z) = z) ∧ G ((f c)^[j] w) = w :=
  by
  have hfe : ∀ z, f c z = z ^ 2 + c := fun _ => rfl
  induction j with
  | zero => exact fun w _ _ => ⟨id, differentiableOn_id, fun z _ => rfl, rfl⟩
  | succ j ih =>
    intro w hj hw
    rw [iterate_succ_apply] at hw
    obtain ⟨G, hG, hGr, hGw⟩ := ih (f c w) (fun i h1 h2 => hj i h1 (by omega)) hw
    have h0 : ∀ z ∈ ball a R, G z - c ≠ 0 := fun z hz h =>
      by
      apply hj (j + 1) (by omega) le_rfl
      have e : f c 0 = G z := by rw [hfe]; linear_combination -h
      rw [iterate_succ_apply, e, hGr z hz]; exact hz
    obtain ⟨l, hl, hl2⟩ :=
      Lin.exists_log isOpen_ball (convex_ball a R) ⟨a, mem_ball_self hR⟩ (hG.sub_const c) h0
    set s : ℂ → ℂ := fun z => exp (l z / 2)
    have hs : DifferentiableOn ℂ s (ball a R) := (hl.div_const 2).cexp
    have hs2 : ∀ z ∈ ball a R, s z ^ 2 = G z - c := fun z hz => by
      simp only [s]
      rw [← exp_nat_mul, ← hl2 z hz]; congr 1; push_cast; ring
    have hsw : s ((f c)^[j] (f c w)) ^ 2 = w ^ 2 := by rw [hs2 _ hw, hGw, hfe]; ring
    have hstep : ∀ z ∈ ball a R, ∀ y, y ^ 2 = s z ^ 2 → (f c)^[j + 1] y = z :=
      fun z hz y hy => by
      rw [iterate_succ_apply, hfe, hy, hs2 z hz, sub_add_cancel, hGr z hz]
    rw [iterate_succ_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsw with h | h
    · exact ⟨s, hs, fun z hz => hstep z hz _ rfl, h⟩
    · exact
        ⟨fun z => -s z, hs.neg, fun z hz => hstep z hz _ (neg_sq _), by
          simp only [h, neg_neg]⟩

/-- Points of large modulus do not come back. -/
lemma escape {c w : ℂ} (h : 2 + ‖c‖ ≤ ‖w‖) (n : ℕ) : ‖w‖ ≤ ‖(f c)^[n] w‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    set u := (f c)^[n] w
    change _ ≤ ‖u ^ 2 + c‖
    have h1 : ‖u‖ ^ 2 - ‖c‖ ≤ ‖u ^ 2 + c‖ := by
      rw [← norm_pow]
      have := norm_sub_norm_le (u ^ 2) (-c)
      rwa [norm_neg, sub_neg_eq_add] at this
    nlinarith [norm_nonneg c, norm_nonneg u]

/-- **Fatou**: an attracting periodic point attracts an orbit point of the critical point.
-/
theorem attracts {c b : ℂ} {p : ℕ} (hFb : (f c)^[p] b = b) (h : ‖m p c b‖ < 1) :
    ∃ j : ℕ, Tendsto (fun n => (f c)^[p * n + j] 0) atTop (𝓝 b) :=
  by
  set F := (f c)^[p]
  have hFn : ∀ n, F^[n] b = b := fun n => iterate_fixed hFb n
  have hFd : HasDerivAt F (m p c b) b := (hasDerivAt_iter p c b).differentiableAt.hasDerivAt
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between h
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ1.le
  have h1 : ∀ᶠ z in 𝓝 b, ‖F z - b‖ ≤ κ * ‖z - b‖ :=
    by
    have := hFd.isLittleO.def (sub_pos.2 hκ1)
    filter_upwards [this] with z hz
    have e : F z - b = (F z - F b - (z - b) • m p c b) + (z - b) • m p c b := by rw [hFb]; ring
    rw [e]
    exact
      (norm_add_le _ _).trans
        ((add_le_add hz (norm_smul_le _ _)).trans (le_of_eq (by ring)))
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hit : ∀ z ∈ ball b r, ∀ n, ‖F^[n] z - b‖ ≤ κ ^ n * ‖z - b‖ :=
    by
    intro z hz n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      have h2 : F^[n] z ∈ ball b r :=
        by
        rw [mem_ball_iff_norm] at hz ⊢
        exact
          ih.trans_lt
            ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0 hκ2.le)).trans_lt hz)
      calc
        _ ≤ κ * ‖F^[n] z - b‖ := hrs _ h2
        _ ≤ κ * (κ ^ n * ‖z - b‖) := by gcongr
        _ = _ := by ring
  have hconv : ∀ z ∈ ball b r, Tendsto (fun n => F^[n] z) atTop (𝓝 b) := fun z hz =>
    by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (hit z hz) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ2).mul_const ‖z - b‖
  by_cases hex : ∃ j, (f c)^[j] 0 ∈ ball b r
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, (hconv _ hj).congr fun n => ?_⟩
    rw [← iterate_mul, ← iterate_add_apply]
  · exfalso
    push Not at hex
    have hb := mem_ball_self (x := b) hr
    set T := 2 + ‖c‖ + ‖b‖ + r + 1
    have hT : 0 < T := by positivity
    obtain ⟨n, hn⟩ :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (m p c b)) h).mul_const
              (T + ‖b‖ + 1)).eventually_lt_const
          (show 0 * (T + ‖b‖ + 1) < r / 4 by rw [zero_mul]; positivity)).exists
    have e : (f c)^[p * n] b = b := by rw [iterate_mul]; exact hFn n
    obtain ⟨G, g1, g2, g3⟩ :=
      inverse_branch c hr (p * n) b (fun j _ _ => hex j) (by rw [e]; exact hb)
    rw [e] at g3
    have hd : m p c b ^ n * deriv G b = 1 :=
      by
      have d1 := (g1.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
      have d2 : HasDerivAt (f c)^[p * n] (m p c b ^ n) (G b) := by
        rw [g3, iterate_mul]
        exact HasDerivAt.iterate b hFd hFb n
      have d3 : HasDerivAt (fun z => (f c)^[p * n] (G z)) (m p c b ^ n * deriv G b) b :=
        HasDerivAt.comp (h₂ := (f c)^[p * n]) (h := G) b d2 d1
      exact
        d3.unique
          ((hasDerivAt_id' b).congr_of_eventuallyEq
            (by filter_upwards [isOpen_ball.mem_nhds hb] with z hz using g2 z hz))
    have hi : InjOn G (ball b r) := fun u hu v hv e => by rw [← g2 u hu, e, g2 v hv]
    have hq := koebe.quarter hr g1 hi
    rw [g3] at hq
    have hd' : ‖m p c b‖ ^ n * ‖deriv G b‖ = 1 := by
      rw [← norm_pow, ← norm_mul, hd, norm_one]
    have hdn : 0 < ‖deriv G b‖ :=
      by
      rcases (norm_nonneg (deriv G b)).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hd'; exact absurd hd' zero_ne_one
    have hbig : T + ‖b‖ + 1 < r * ‖deriv G b‖ / 4 :=
      by
      have h3 := mul_lt_mul_of_pos_right hn hdn
      have h4 : ‖m p c b‖ ^ n * (T + ‖b‖ + 1) * ‖deriv G b‖ = T + ‖b‖ + 1 := by
        rw [mul_right_comm, hd', one_mul]
      linarith
    have hTn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT.le]
    obtain ⟨z, hz, hzT⟩ :=
      hq
        (show (T : ℂ) ∈ _ by
          rw [mem_ball_iff_norm]
          refine (norm_sub_le _ _).trans_lt ?_
          rw [hTn]; linarith)
    have h3 := g2 z hz
    rw [hzT] at h3
    have h4 :=
      escape (c := c) (w := T) (by rw [hTn]; simp only [T]; linarith [norm_nonneg b])
        (p * n)
    rw [h3, hTn] at h4
    rw [mem_ball_iff_norm] at hz
    have h5 : ‖z‖ ≤ ‖z - b‖ + ‖b‖ := by simpa using norm_add_le (z - b) b
    simp only [T] at h4
    linarith [norm_nonneg c]

/--
**Fatou**: two attracting cycles of `z² + c` have the same period (they are the same cycle).
-/
theorem attracting_period {c z w : ℂ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : minimalPeriod (f c) z = p) (hw : minimalPeriod (f c) w = q) (h1 : ‖m p c z‖ < 1)
    (h2 : ‖m q c w‖ < 1) : p = q :=
  by
  have hzf : (f c)^[p] z = z := hz ▸ iterate_minimalPeriod
  have hwf : (f c)^[q] w = w := hw ▸ iterate_minimalPeriod
  obtain ⟨j, hj⟩ := attracts hzf h1
  obtain ⟨k, hk⟩ := attracts hwf h2
  have hc : Continuous (f c) := by unfold f; fun_prop
  have h1 : Tendsto (fun n => (f c)^[p * (q * n) + j] 0) atTop (𝓝 z) :=
    hj.comp (tendsto_id.const_mul_atTop' hq)
  have h2 : Tendsto (fun n => (f c)^[q * (p * n) + k] 0) atTop (𝓝 w) :=
    hk.comp (tendsto_id.const_mul_atTop' hp)
  have h3 := ((hc.iterate k).tendsto _).comp h1
  have h4 := ((hc.iterate j).tendsto _).comp h2
  have h5 : (f c)^[k] z = (f c)^[j] w :=
    by
    refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
    simp only [comp_apply]
    rw [← iterate_add_apply, ← iterate_add_apply]
    congr 1; ring_nf
  have h6 := minimalPeriod_apply_iterate (mk_mem_periodicPts hp hzf) k
  have h7 := minimalPeriod_apply_iterate (mk_mem_periodicPts hq hwf) j
  rw [h5, h7, hw, hz] at h6
  exact h6.symm

/-! ## 8. Continuation across the circle: (a) without its last inequality, and (b) -/

/-- The data of Lemma 5.3: `H = ψ(𝔻)`, of period `k nm`, is attached at `ψp ξ` to its parent
`ψp(𝔻)`, of period `nm`.
`V μ` is a vertex at `ψ μ`, `|μ| < 1`. `κ` is the absolute constant of Theorem 2.1; `εF` is a
quarter of the constant `ε_F` of
Lemma 4.1, whose disk for `j = 2` is `|μ| < 1 + ε_F / 4`. No instance of the whole structure is
given here, since `chart` and
`sat` need Theorem 2.1 for infinitely many components; `SatFun` and `AreaMap` have instances in
Section 9. -/
structure SatData (κ εF : ℝ) (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ) (E : ℂ → ℂ → ℂ)
    : Prop where
  /-- [Jas26b, Theorem 2.1] for the parent, or the parent is the main cardioid. NEW -/
  parent : Chart.IsChart' κ ψp
  /-- [Jas26b, Theorem 2.1] for `H`. NEW -/
  chart : Chart.IsChart κ ψ
  nm_pos : 0 < nm
  two_le : 2 ≤ k
  prim : IsPrimitiveRoot ξ k
  /-- definition of "attached" -/
  root : ψ 1 = ψp ξ
  /-- (2.1), [Jas26b, Proposition A.9]. NEW there, classical (Guckenheimer, McGehee; [Mil00b]) -/
  der : deriv ψ 1 = -(ξ * deriv ψp ξ) / k ^ 2
  /-- `ψ` is the inverse of the multiplier of the attracting cycle of `H`. ACCEPTED
  (Douady-Hubbard) -/
  cyc : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ μ)) z = k * nm ∧ m (k * nm) (ψ μ) z = μ
  /-- [Jas26b, Lemma 4.1(b)] with `j = 2`. NEW -/
  dist : ∀ μ : ℂ, ‖μ‖ < 1 + εF → μ ≠ 0 → ∀ i j : ℕ, i < j → j ≤ 2 * (k * nm) → (f (ψ μ))^[i]
      0 ≠ (f (ψ μ))^[j] 0
  /-- the vertices move holomorphically over `H`, Lemma 5.1(c). ACCEPTED (implicit function
  theorem) -/
  V_branch : Branch ψ nm (ball 0 1) V
  /-- at the root of `H` the vertices become the parabolic cycle, of multiplier `ξ`. ACCEPTED
  [Mil00b] -/
  V_lim : Tendsto (fun μ => m nm (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)
  /-- near the root the extended chart of the parent is the inverse of the multiplier of the
  vertices. ACCEPTED -/
  V_chart : ∀ᶠ μ in 𝓝[ball 0 1] 1, ψp (m nm (ψ μ) (V μ)) = ψ μ
  /-- [Jas26b, Appendix B.3]. NEW, routine -/
  area : AreaMap k (fun μ => m nm (ψ μ) (V μ)) E
  /-- at every root of unity `η ≠ 1` a component is attached to `H`; it has a chart (Theorem 2.1),
  (2.1) holds for it, and its
  chart is the inverse of the multiplier of its attracting cycle. NEW / ACCEPTED as for `H` -/
  sat : ∀ (r : ℕ) (η : ℂ), 2 ≤ r → IsPrimitiveRoot η r → ∃ ψ' : ℂ → ℂ, Chart.IsChart κ ψ' ∧ ψ' 1 =
      ψ η ∧
    deriv ψ' 1 = -(η * deriv ψ η) / r ^ 2 ∧
    ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, minimalPeriod (f (ψ' μ)) z = r * (k * nm) ∧ m (r * (k * nm)) (ψ' μ)
        z = μ

variable {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ} {E : ℂ → ℂ → ℂ}

lemma analyticAt_mult {n : ℕ} {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    (hφ : DifferentiableOn ℂ φ U) : AnalyticOnNhd ℂ (fun μ => m n (ψ μ) (φ μ)) U := fun _ hμ =>
  analyticAt_m (hψ.analyticAt (hU.mem_nhds hμ)) (hφ.analyticAt (hU.mem_nhds hμ))

lemma analyticAt_model {Z : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hZ : DifferentiableOn ℂ Z U) :
    AnalyticOnNhd ℂ (fun μ => ξ * exp (Z μ / k ^ 2)) U :=
  (((hZ.div_const _).cexp).const_mul ξ).analyticOnNhd hU

lemma one_mem_closure : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
  rw [closure_ball _ one_ne_zero]; simp

/--
**Lemma 5.1(c)**, as far as needed: the vertices are repelling in `H`. A second attracting cycle
is impossible, and a
neutral one at one parameter would make the multiplier constant, by the maximum principle.
-/
lemma SatData.V_rep (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (D : SatData κ εF ψp ψ nm k ξ V E) :
    ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m nm (ψ μ) (V μ)‖ :=
  by
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    D.chart.diff.mono (ball_subset_ball (by linarith [hκ.1]))
  set M : ℂ → ℂ := fun μ => m nm (ψ μ) (V μ)
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    (analyticAt_mult isOpen_ball hψ D.V_branch.diff).differentiableOn
  have hkn : nm < k * nm := by nlinarith [D.two_le, D.nm_pos]
  have h1 : ∀ μ ∈ ball (0 : ℂ) 1, 1 ≤ ‖M μ‖ := fun μ hμ =>
    by
    by_contra h
    push Not at h
    obtain ⟨z, hz, hzm⟩ := D.cyc μ (by simpa using hμ)
    have :=
      attracting_period D.nm_pos (D.nm_pos.trans hkn) (D.V_branch.per μ hμ) hz h
        (by rw [hzm]; simpa using hμ)
    omega
  intro μ₀ hμ₀
  refine lt_of_le_of_ne (h1 μ₀ hμ₀) fun h => ?_
  have h0 : ∀ μ ∈ ball (0 : ℂ) 1, M μ ≠ 0 := fun μ hμ =>
    norm_pos_iff.1 (one_pos.trans_le (h1 μ hμ))
  have hconst :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball (hMd.inv h0) hμ₀
      (fun μ hμ => by
        change ‖(M μ)⁻¹‖ ≤ ‖(M μ₀)⁻¹‖
        rw [norm_inv, norm_inv, ← h, inv_one]; exact inv_le_one_of_one_le₀ (h1 μ hμ))
  have hM : ∀ μ ∈ ball (0 : ℂ) 1, M μ = M μ₀ := fun μ hμ => inv_injective (hconst hμ)
  obtain ⟨O, hO, h1O, hOe⟩ := mem_nhdsWithin.1 D.V_chart
  obtain ⟨x, hxO, hxb⟩ := mem_closure_iff.1 one_mem_closure O hO h1O
  have hev1 : ∀ᶠ y in 𝓝[≠] x, y ∈ O ∩ ball (0 : ℂ) 1 :=
    nhdsWithin_le_nhds ((hO.inter isOpen_ball).mem_nhds ⟨hxO, hxb⟩)
  have hev : ∀ᶠ y in 𝓝[≠] x, y ∈ O ∩ ball (0 : ℂ) 1 ∧ y ≠ x := hev1.and self_mem_nhdsWithin
  obtain ⟨y, hy, hyx⟩ := hev.exists
  have e1 : ψp (M x) = ψ x := hOe ⟨hxO, hxb⟩
  have e2 : ψp (M y) = ψ y := hOe hy
  rw [hM x hxb] at e1
  rw [hM y hy.2] at e2
  exact hyx (D.chart.inj hy.2 hxb (e2.symm.trans e1))

/-- In `𝔻`, the multiplier of the vertices is the one given by the chart of the parent. -/
lemma SatData.near_eq (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (D : SatData κ εF ψp ψ nm k ξ V E)
    {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (h1 : (1 : ℂ) ∈ U) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z U)
    (hZe :
      ∀ μ ∈ U,
        ψp (ξ * exp (Z μ / k ^ 2)) = ψ μ ∧ ξ * exp (Z μ / k ^ 2) ∈ ball ξ (2 * κ / k)) :
    ∀ μ ∈ U ∩ ball 0 1, m nm (ψ μ) (V μ) = ξ * exp (Z μ / k ^ 2) :=
  by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by linarith [D.two_le] : 0 < k)
  have ho : IsOpen (U ∩ ball 0 1) := hU.inter isOpen_ball
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    D.chart.diff.mono (ball_subset_ball (by linarith [hκ.1]))
  have hr : 0 < 2 * κ / k := by have := hκ.1; positivity
  obtain ⟨O, hO, h1O, hOe⟩ :=
    mem_nhdsWithin.1
      (D.V_chart.and (D.V_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))))
  obtain ⟨x, ⟨hxO, hxU⟩, hxb⟩ :=
    mem_closure_iff.1 one_mem_closure (O ∩ U) (hO.inter hU) ⟨h1O, h1⟩
  refine
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((analyticAt_mult isOpen_ball hψ D.V_branch.diff).mono inter_subset_right)
      ((analyticAt_model hU hZ).mono inter_subset_left)
      (hUc.inter (convex_ball 0 1)).isPreconnected (z₀ := x) ⟨hxU, hxb⟩ ?_
  filter_upwards [hO.mem_nhds hxO, ho.mem_nhds ⟨hxU, hxb⟩] with y hy hy'
  obtain ⟨e1, e2⟩ := hOe ⟨hy, hy'.2⟩
  obtain ⟨e3, e4⟩ := hZe y hy'.1
  exact parent_inj hκ D.parent D.two_le D.prim e2 e4 (e1.trans e3.symm)

/-- `Z` on the disk `𝔻`, with the area bound. -/
lemma SatData.disk (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (D : SatData κ εF ψp ψ nm k ξ V E)
    {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (h1 : (1 : ℂ) ∈ U) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z U) (hZ1 : Z 1 = 0)
    (hZe :
      ∀ μ ∈ U,
        ψp (ξ * exp (Z μ / k ^ 2)) = ψ μ ∧ ξ * exp (Z μ / k ^ 2) ∈ ball ξ (2 * κ / k)) :
    ∃ Zd : ℂ → ℂ,
      (∀ μ ∈ ball (0 : ℂ) 1, m nm (ψ μ) (V μ) = ξ * exp (Zd μ / k ^ 2)) ∧
        ∀ μ ∈ ball (0 : ℂ) 1, ‖Zd μ‖ ^ 2 ≤ 2 * lb μ * (Zd μ).re :=
  by
  have hk0 : 0 < k := by linarith [D.two_le]
  have hkc : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk0.ne')
  have hξ0 : ξ ≠ 0 := D.prim.ne_zero hk0.ne'
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    D.chart.diff.mono (ball_subset_ball (by linarith [hκ.1]))
  have hmd : DifferentiableOn ℂ (fun μ => m nm (ψ μ) (V μ)) (ball 0 1) :=
    (analyticAt_mult isOpen_ball hψ D.V_branch.diff).differentiableOn
  have hm0 : ∀ μ ∈ ball (0 : ℂ) 1, m nm (ψ μ) (V μ) ≠ 0 := fun μ hμ =>
    norm_pos_iff.1 (one_pos.trans (D.V_rep hκ μ hμ))
  obtain ⟨l, hl, hle⟩ :=
    Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩ hmd hm0
  obtain ⟨x, hxU, hxb⟩ := mem_closure_iff.1 one_mem_closure U hU h1
  have hnear := D.near_eq hκ hU hUc h1 hZ hZe
  set Zd : ℂ → ℂ := fun μ => k ^ 2 * (l μ - l x) + Z x
  have hZd : DifferentiableOn ℂ Zd (ball 0 1) := ((hl.sub_const _).const_mul _).add_const _
  have hZdm : ∀ μ ∈ ball (0 : ℂ) 1, m nm (ψ μ) (V μ) = ξ * exp (Zd μ / k ^ 2) := fun μ hμ =>
    by
    have e : Zd μ / (k : ℂ) ^ 2 = l μ - l x + Z x / k ^ 2 := by
      simp only [Zd]; rw [add_div, mul_div_cancel_left₀ _ hkc]
    have h2 := hnear x ⟨hxU, hxb⟩
    rw [e, exp_add, exp_sub, hle μ hμ, hle x hxb]
    have h3 := hm0 x hxb
    rw [mul_left_comm, ← h2, div_mul_cancel₀ _ h3]
  have heq : EqOn (fun μ => Zd μ / k ^ 2) (fun μ => Z μ / k ^ 2) (U ∩ ball 0 1) :=
    by
    refine
      log_unique (hUc.inter (convex_ball 0 1)).isPreconnected
        ((hZd.continuousOn.mono inter_subset_right).div_const _)
        ((hZ.continuousOn.mono inter_subset_left).div_const _) (fun y hy => ?_) (x₀ := x)
        ⟨hxU, hxb⟩ (by simp [Zd])
    exact mul_left_cancel₀ hξ0 ((hZdm y hy.2).symm.trans (hnear y hy))
  have hlim : Tendsto Zd (𝓝[ball 0 1] 1) (𝓝 0) :=
    by
    have h2 : Tendsto Z (𝓝[ball 0 1] 1) (𝓝 0) :=
      by
      have := (hZ.differentiableAt (hU.mem_nhds h1)).continuousAt.tendsto
      rw [hZ1] at this; exact this.mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds h1), self_mem_nhdsWithin] with y hy hy'
    exact ((div_left_inj₀ hkc).1 (heq ⟨hy, hy'⟩)).symm
  exact
    ⟨Zd, hZdm,
      area_bound hk0 D.prim.pow_eq_one D.area (D.V_rep hκ) hZd.continuousOn hZdm hlim⟩

/-- `log β ≤ 8 / t` for `|μ| ≤ 1 - t⁴`. -/
lemma lb_le {t : ℝ} (ht : 0 < t) {μ : ℂ} (h : ‖μ‖ ≤ 1 - t ^ 4) : lb μ ≤ 8 / t :=
  by
  have ht4 : 0 < t ^ 4 := by positivity
  have h0 := norm_nonneg μ
  have h1 : t ^ 4 ≤ 1 - ‖μ‖ ^ 2 := by nlinarith
  have h2 : ‖1 - μ‖ ^ 2 ≤ 4 := by
    have := norm_sub_le 1 μ
    rw [norm_one] at this
    nlinarith [norm_nonneg (1 - μ)]
  have h3 : 1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) ≤ (2 / t) ^ 4 := by
    calc
      _ ≤ 1 + 4 / t ^ 4 := by gcongr
      _ ≤ 12 / t ^ 4 + 4 / t ^ 4 := by gcongr; rw [le_div_iff₀ ht4]; linarith
      _ = _ := by ring
  have h4 : 0 < 1 + ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) :=
    by
    have : 0 ≤ ‖1 - μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  calc
    lb μ ≤ Real.log ((2 / t) ^ 4) := Real.log_le_log h4 h3
    _ = 4 * Real.log (2 / t) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (2 / t) := by gcongr; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
        linarith)
    _ = _ := by ring

/-- **The vertices continue to `D(b, 2εₛ)`**, `|b| = 1 - εₛ`, `εₛ = t⁴`. For large `k` the
multiplier is given by the chart of
the parent; for `k ≤ k₀` the area bound and the bound for the speed keep it away from `1`. -/
lemma SatData.cont (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hFκ : εF ≤ κ) (D : SatData κ εF ψp ψ nm k ξ V E)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (hnear : ∀ (U : Set ℂ) (R : ℝ), IsOpen U → (1 : ℂ) ∈ U → U ⊆ ball 0 (1 + κ / 2) →
      (∀ μ ∈ U, ‖μ - 1‖ ≤ R) → C₁ * R ≤ k →
      ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z U ∧ Z 1 = 0 ∧ deriv Z 1 = -1 ∧ ∀ μ ∈ U, ‖Z μ‖ ≤ C₁ * ‖μ -
          1‖ ∧
        ψp (ξ * exp (Z μ / k ^ 2)) = ψ μ ∧ ‖ξ * exp (Z μ / k ^ 2) - ξ‖ ≤ C₁ * ‖μ - 1‖ / k ^ 2 ∧
        ξ * exp (Z μ / k ^ 2) ∈ ball ξ (2 * κ / k))
    {ε ρ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hρF : ρ ≤ εF / 8)
    (hlow : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ μ ∈ ball ζ ρ, ∀ z, minimalPeriod (f (ψ μ)) z = nm → ε ≤ ‖m nm (ψ
        μ) z‖)
    {k₀ : ℕ} (hk₀ : 6 * C₁ ≤ k₀) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htρ : 16 * t ^ 4 ≤ ρ)
    (htk : t / 256 ≤ 1 / (2 * (k₀ : ℝ))) (hts : 32 * (2 * t ^ 4) ≤ ρ / 2 * (ε ^ 2 * (t / 256) / 2)
        ^ 3)
    {b : ℂ} (hb : ‖b‖ = 1 - t ^ 4) :
    ∃ φ, Branch ψ nm (ball b (2 * t ^ 4)) φ ∧ φ b = V b ∧ ∀ μ ∈ ball b (2 * t ^ 4), m nm (ψ μ)
        (φ μ) ≠ 1 := by
  obtain ⟨hκ0, hκ1⟩ := hκ
  have ht4 : 0 < t ^ 4 := by positivity
  have hb1 : b ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hb]; linarith
  have hkN : 0 < k := by linarith [D.two_le]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkN
  -- it is enough to find `δ`
  suffices H : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ‖m nm (ψ b) (V b) - 1‖ ∧ ∀ r', 0 < r' → r' ≤ 2 * t ^ 4 →
      ∀ φ, Branch ψ nm (ball b r') φ → φ b = V b → ∀ μ ∈ ball b r', δ ≤ ‖m nm (ψ μ) (φ μ) - 1‖ by
    obtain ⟨δ, hδ, h0, hap⟩ := H
    have hψb : DifferentiableOn ℂ ψ (ball b (3 * t ^ 4)) := D.chart.diff.mono fun w hw => by
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - b) b
      rw [sub_add_cancel, hb] at this; linarith
    obtain ⟨φ, h1, h2⟩ := continuation D.nm_pos (by positivity) (by linarith : 2 * t ^ 4 < 3 * t ^
        4) hδ hψb
      (D.V_branch.per b hb1) h0 hap
    refine ⟨φ, h1, h2, fun μ hμ h => ?_⟩
    have := hap _ (by positivity) le_rfl φ h1 h2 μ hμ
    rw [h, sub_self, norm_zero] at this; linarith
  by_cases hkk : k ≤ k₀
  · -- small `k`
    set ζ : ℂ := ((1 / (1 - t ^ 4) : ℝ) : ℂ) * b
    have h1t : 0 < 1 - t ^ 4 := by linarith
    have hζ : ‖ζ‖ = 1 := by
      rw [norm_mul, hb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    have hbζ : ‖b - ζ‖ = t ^ 4 := by
      have : b - ζ = ((-(t ^ 4) : ℝ) : ℂ) * ζ := by
        have h2 : ((1 - t ^ 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
        simp only [ζ]; push_cast at h2 ⊢; field_simp; ring
      rw [this, norm_mul, hζ, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg ht4.le]
    have hballζ : ∀ x : ℝ, ball ζ x ⊆ ball 0 (1 + x) := fun x w hw => by
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - ζ) ζ
      rw [sub_add_cancel, hζ] at this; linarith
    -- the area bound at `b`
    set ρ' := min (κ / 2) (1 / C₁)
    have hρ' : 0 < ρ' := by positivity
    obtain ⟨Z, h1, h2, -, h3⟩ := hnear (ball 1 ρ') ρ' isOpen_ball (mem_ball_self hρ')
        (fun w hw => by
        rw [mem_ball_iff_norm] at hw
        rw [mem_ball_zero_iff]
        have := norm_add_le (w - 1) 1
        rw [sub_add_cancel, norm_one] at this
        linarith [min_le_left (κ / 2) (1 / C₁)])
      (fun _ hμ => (mem_ball_iff_norm.1 hμ).le) (by
        calc C₁ * ρ' ≤ C₁ * (1 / C₁) := by gcongr; exact min_le_right _ _
          _ = 1 := by field_simp
          _ ≤ k := by exact_mod_cast hkN)
    obtain ⟨Zd, h4, h5⟩ := D.disk ⟨hκ0, hκ1⟩ isOpen_ball (convex_ball _ _) (mem_ball_self hρ') h1 h2
      (fun μ hμ => ⟨(h3 μ hμ).2.1, (h3 μ hμ).2.2.2⟩)
    have hd : t / 256 ≤ ‖m nm (ψ b) (V b) - 1‖ := by
      rw [h4 b hb1]
      have h6 := h5 b hb1
      have h7 := lb_le ht hb.le
      have h8 := lb_pos (μ := b) (by simpa using hb1)
      have h9 : 0 ≤ (Zd b).re := by
        by_contra hc; push Not at hc
        nlinarith [sq_nonneg ‖Zd b‖, mul_pos h8 (neg_pos.2 hc)]
      refine le_trans ?_ (away_of_area D.two_le hkk D.prim (L := 8 / t) (by positivity)
          (h6.trans (by gcongr)))
      refine le_min htk (le_of_eq ?_)
      field_simp; norm_num
    refine ⟨ε * (t / 256) / 4, by positivity, le_trans ?_ hd, fun r' hr' hr'2 φ hφ hφb μ hμ => ?_⟩
    · have : ε * (t / 256) ≤ 1 * (t / 256) := by gcongr
      have : 0 < t / 256 := by positivity
      linarith
    refine stay_away D.nm_pos hε hε1 (a := ζ) (r := ρ / 2) (r₁ := ρ) (by positivity) (by linarith)
      (D.chart.diff.mono ((hballζ ρ).trans (ball_subset_ball (by linarith)))) (hlow ζ hζ) (b := b)
          (s := r')
      (d := t / 256) (fun w hw => ?_) (by positivity) (by linarith) (le_trans (by gcongr) hts)
          hφ (by rwa [hφb]) μ hμ
    rw [mem_ball_iff_norm] at hw ⊢
    have := norm_add_le (w - b) (b - ζ)
    rw [sub_add_sub_cancel, hbζ] at this; linarith
  · -- large `k`
    push Not at hkk
    have hkk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hkk.le
    obtain ⟨Z, h1, h2, -, h3⟩ := hnear (ball 0 (1 + κ / 2)) 3 isOpen_ball
      (by rw [mem_ball_zero_iff, norm_one]; linarith) Subset.rfl (fun w hw => by
        rw [mem_ball_zero_iff] at hw
        have := norm_sub_le w 1
        rw [norm_one] at this; linarith) (by linarith)
    have hV := D.near_eq ⟨hκ0, hκ1⟩ isOpen_ball (convex_ball _ _)
        (by rw [mem_ball_zero_iff, norm_one]; linarith) h1
      (fun μ hμ => ⟨(h3 μ hμ).2.1, (h3 μ hμ).2.2.2⟩)
    have hfar : ∀ μ ∈ ball (0 : ℂ) (1 + κ / 2), 1 / (2 * (k : ℝ)) ≤ ‖ξ * exp (Z μ / k ^ 2) - 1‖ :=
        fun μ hμ => by
      have h4 := (h3 μ hμ).2.2.1
      have h5 := root_dist D.two_le D.prim
      have h6 : ‖μ - 1‖ ≤ 3 := by
        rw [mem_ball_zero_iff] at hμ
        have := norm_sub_le μ 1
        rw [norm_one] at this; linarith
      have h7 : C₁ * ‖μ - 1‖ / k ^ 2 ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : C₁ * ‖μ - 1‖ ≤ C₁ * 3 := by gcongr
        nlinarith
      have h8 := norm_sub_norm_le (ξ - 1) (ξ - ξ * exp (Z μ / k ^ 2))
      rw [sub_sub_sub_cancel_left, norm_sub_rev ξ (ξ * _)] at h8
      have h9 : 1 / (k : ℝ) - 1 / (2 * k) = 1 / (2 * k) := by field_simp; norm_num
      linarith
    have hbU : ball b (2 * t ^ 4) ⊆ ball 0 (1 + κ / 2) := fun w hw => by
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - b) b
      rw [sub_add_cancel, hb] at this; linarith
    refine ⟨1 / (2 * k), by positivity, ?_, fun r' hr' hr'2 φ hφ hφb μ hμ => ?_⟩
    · have hbU' := hbU (mem_ball_self (by positivity))
      rw [hV b ⟨hbU', hb1⟩]; exact hfar b hbU'
    · have hsub : ball b r' ⊆ ball 0 (1 + κ / 2) := (ball_subset_ball hr'2).trans hbU
      have hψ1 : DifferentiableOn ℂ ψ (ball b r') := D.chart.diff.mono (hsub.trans
          (ball_subset_ball (by linarith)))
      have hbb : b ∈ ball b r' ∩ ball 0 1 := ⟨mem_ball_self hr', hb1⟩
      have ho : IsOpen (ball b r' ∩ ball (0 : ℂ) 1) := isOpen_ball.inter isOpen_ball
      have e1 : EqOn φ V (ball b r' ∩ ball 0 1) := by
        refine (hφ.root.mono inter_subset_left).unique ho ((convex_ball b r').inter (convex_ball 0
            1)).isPreconnected
          (hψ1.mono inter_subset_left) (D.V_branch.root.mono inter_subset_right) hbb hφb (fun h =>
              ?_)
        have := D.V_rep ⟨hκ0, hκ1⟩ b hb1
        rw [hφb] at h; rw [h, norm_one] at this; exact lt_irrefl _ this
      have e2 : EqOn (fun μ => m nm (ψ μ) (φ μ)) (fun μ => ξ * exp (Z μ / k ^ 2)) (ball b r') := by
        refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (analyticAt_mult isOpen_ball hψ1
            hφ.diff)
          ((analyticAt_model isOpen_ball h1).mono hsub) (convex_ball b r').isPreconnected
              (mem_ball_self hr') ?_
        filter_upwards [ho.mem_nhds hbb] with w hw
        rw [e1 hw]; exact hV w ⟨hsub hw.1, hw.2⟩
      rw [show m nm (ψ μ) (φ μ) = _ from e2 hμ]
      exact hfar μ (hsub hμ)

private lemma exists_extension_radius {radius ε : ℝ} (hρ : 0 < radius) (hε : 0 < ε)
    {k₀ : ℕ} (hk₀p : (0 : ℝ) < k₀) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 16 * t ^ 4 ≤ radius ∧ t / 256 ≤ 1 / (2 * (k₀ : ℝ)) ∧
      32 * (2 * t ^ 4) ≤ radius / 2 * (ε ^ 2 * (t / 256) / 2) ^ 3 := by
  refine ⟨min (min 1 (radius / 16)) (min (256 / (2 * k₀)) (radius / 128 * (ε ^ 2 / 512) ^ 3)),
      by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩ <;>
    set t := min (min 1 (radius / 16)) (min (256 / (2 * k₀)) (radius / 128 * (ε ^ 2 / 512) ^ 3)) <;>
    have ht : 0 < t := by positivity
  · have h1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : t ≤ radius / 16 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : t ^ 4 ≤ t := pow_le_of_le_one ht.le h1 (by norm_num)
    linarith
  · have h1 : t ≤ 256 / (2 * k₀) := (min_le_right _ _).trans (min_le_left _ _)
    calc _ ≤ 256 / (2 * (k₀ : ℝ)) / 256 := by gcongr
      _ = _ := by ring
  · have h1 : t ≤ radius / 128 * (ε ^ 2 / 512) ^ 3 := (min_le_right _ _).trans (min_le_right _ _)
    calc _ = 64 * t ^ 3 * t := by ring
      _ ≤ 64 * t ^ 3 * (radius / 128 * (ε ^ 2 / 512) ^ 3) := by gcongr
      _ = _ := by ring

private lemma glue_satellite_extension {ψ V : ℂ → ℂ} {nm : ℕ} (hnm : 0 < nm)
    (hV : Branch ψ nm (ball 0 1) V) (hVrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m nm (ψ μ) (V μ)‖)
    {t : ℝ} (ht : 0 < t) (ht4 : t ^ 4 < 1)
    (hψΩ : DifferentiableOn ℂ ψ (ball 0 (1 + t ^ 4)))
    (hcont : ∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4},
      ∃ φ, Branch ψ nm (ball b (2 * t ^ 4)) φ ∧ φ b = V b ∧
        ∀ μ ∈ ball b (2 * t ^ 4), m nm (ψ μ) (φ μ) ≠ 1) :
    ∃ G : ℂ → ℂ, Branch ψ nm (ball 0 (1 + t ^ 4)) G ∧ EqOn G V (ball 0 1) ∧
      (∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), m nm (ψ μ) (G μ) ≠ 1) ∧
      (∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ball b (2 * t ^ 4) ⊆ ball 0 (1 + t ^ 4)) ∧
      (∀ μ : ℂ, 1 - t ^ 4 < ‖μ‖ →
        ∃ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ‖μ - b‖ = ‖μ‖ - (1 - t ^ 4)) ∧
      ∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), μ ∈ ball (0 : ℂ) 1 ∨
        ∃ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, μ ∈ ball b (2 * t ^ 4) := by
  choose! φ h1 h2 h3 using hcont
  have ht_pow := pow_pos ht 4
  have hSU : {b : ℂ | ‖b‖ = 1 - t ^ 4} ⊆ ball 0 1 := fun b hb => by
    have hb' : ‖b‖ = 1 - t ^ 4 := hb
    rw [mem_ball_zero_iff, hb']; linarith
  have hsub2 : ∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ball b (2 * t ^ 4) ⊆ ball 0 (1 + t ^ 4) :=
      fun b hb w hw => by
    have hb' : ‖b‖ = 1 - t ^ 4 := hb
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - b) b
    rw [sub_add_cancel, hb'] at this; linarith
  have hψ1 := hψΩ.mono (ball_subset_ball (le_add_of_nonneg_right (by positivity)))
  have hag : ∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, EqOn (φ b) V (ball b (2 * t ^ 4) ∩ ball 0 1) :=
      fun b hb =>
    ((h1 b hb).root.mono inter_subset_left).unique (isOpen_ball.inter isOpen_ball)
      ((convex_ball b _).inter (convex_ball 0 1)).isPreconnected (hψ1.mono inter_subset_right)
      (hV.root.mono inter_subset_right) ⟨mem_ball_self (by positivity), hSU hb⟩ (h2 b hb)
      (h3 b hb b (mem_ball_self (by positivity)))
  obtain ⟨G, g1, g2, g3⟩ := glue isOpen_ball (convex_ball (0 : ℂ) 1) hSU hV.diff (fun b hb
      => (h1 b hb).diff) hag
  have hcov : ∀ μ : ℂ, 1 - t ^ 4 < ‖μ‖ → ∃ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ‖μ - b‖ =
      ‖μ‖ - (1 - t ^ 4) := fun μ hμ => by
    have h0 : 0 ≤ 1 - t ^ 4 := by linarith
    have h4 : 0 < ‖μ‖ := by linarith
    refine ⟨(((1 - t ^ 4) / ‖μ‖ : ℝ) : ℂ) * μ, ?_, ?_⟩
    · change ‖_‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _
          h4.ne']
    · have e : μ - (((1 - t ^ 4) / ‖μ‖ : ℝ) : ℂ) * μ = ((1 - (1 - t ^ 4) / ‖μ‖ : ℝ) : ℂ) * μ :=
        by push_cast; ring
      have h5 : (1 - t ^ 4) / ‖μ‖ ≤ 1 := (div_le_one h4).2 hμ.le
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
          div_mul_cancel₀ _ h4.ne']
  have hcase : ∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), μ ∈ ball (0 : ℂ) 1 ∨
      ∃ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, μ ∈ ball b (2 * t ^ 4) := fun μ hμ => by
    rw [mem_ball_zero_iff] at hμ
    by_cases h : ‖μ‖ < 1
    · exact Or.inl (by simpa using h)
    · push Not at h
      obtain ⟨b, hb, he⟩ := hcov μ (by linarith)
      exact Or.inr ⟨b, hb, by rw [mem_ball_iff_norm, he]; linarith⟩
  have hroot : Root ψ nm (ball 0 (1 + t ^ 4)) G := by
    refine ⟨g1.mono fun μ hμ => ?_, fun μ hμ => ?_⟩
    · rcases hcase μ hμ with h | ⟨b, hb, h⟩
      · exact Or.inl h
      · exact Or.inr (mem_iUnion₂.2 ⟨b, hb, h⟩)
    · rcases hcase μ hμ with h | ⟨b, hb, h⟩
      · rw [g2 h]; exact hV.root.fix μ h
      · rw [g3 b hb h]; exact (h1 b hb).root.fix μ h
  have hG1 : ∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), m nm (ψ μ) (G μ) ≠ 1 := fun μ hμ => by
    rcases hcase μ hμ with h | ⟨b, hb, h⟩
    · rw [g2 h]; intro h'
      have := hVrep μ h
      rw [h', norm_one] at this; exact lt_irrefl _ this
    · rw [g3 b hb h]; exact h3 b hb μ h
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hGb : Branch ψ nm (ball 0 (1 + t ^ 4)) G := hroot.period hnm isOpen_ball (convex_ball
      _ _).isPreconnected hψΩ
    hG1 (mem_ball_self (by positivity)) (by rw [g2 h0b]; exact hV.per 0 h0b)
  exact ⟨G, hGb, g2, hG1, hsub2, hcov, hcase⟩

private lemma satellite_extension_multiplier_ne_zero {ψ G V : ℂ → ℂ} {nm : ℕ} {t ε ρ : ℝ}
    (ht : 0 < t) (ht4 : t ^ 4 < 1) (hε : 0 < ε)
    (htρ : 16 * t ^ 4 ≤ ρ)
    (hGb : Branch ψ nm (ball 0 (1 + t ^ 4)) G) (g2 : EqOn G V (ball 0 1))
    (hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖m nm (ψ μ) (V μ)‖)
    (hsub2 : ∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ball b (2 * t ^ 4) ⊆ ball 0 (1 + t ^ 4))
    (hcase : ∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), μ ∈ ball (0 : ℂ) 1 ∨
      ∃ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, μ ∈ ball b (2 * t ^ 4))
    (hlow : ∀ b : ℂ, ‖b‖ = 1 → ∀ μ ∈ ball b ρ, ∀ z,
      minimalPeriod (f (ψ μ)) z = nm → ε ≤ ‖m nm (ψ μ) z‖) :
    (∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ∀ μ ∈ ball b (2 * t ^ 4),
      ε ≤ ‖m nm (ψ μ) (G μ)‖) ∧
      (∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), m nm (ψ μ) (G μ) ≠ 0) := by
  have htpos := pow_pos ht 4
  have hlowG : ∀ b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}, ∀ μ ∈ ball b (2 * t ^ 4), ε ≤ ‖m nm (ψ μ)
      (G μ)‖ := fun b hb μ hμ => by
    have hb' : ‖b‖ = 1 - t ^ 4 := hb
    have h1t : 0 < 1 - t ^ 4 := by linarith
    refine hlow (((1 / (1 - t ^ 4) : ℝ) : ℂ) * b) ?_ μ ?_ _ (hGb.per μ (hsub2 b hb hμ))
    · rw [norm_mul, hb', Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    · have h5 : b - ((1 / (1 - t ^ 4) : ℝ) : ℂ) * b = ((-(t ^ 4 / (1 - t ^ 4)) : ℝ) : ℂ) * b := by
        have h2 : ((1 - t ^ 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
        push_cast at h2 ⊢; field_simp; ring
      have h6 : ‖b - ((1 / (1 - t ^ 4) : ℝ) : ℂ) * b‖ = t ^ 4 := by
        rw [h5, norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity), hb',
          div_mul_cancel₀ _ h1t.ne']
      rw [mem_ball_iff_norm] at hμ ⊢
      have := norm_add_le (μ - b) (b - ((1 / (1 - t ^ 4) : ℝ) : ℂ) * b)
      rw [sub_add_sub_cancel, h6] at this; linarith
  refine ⟨hlowG, ?_⟩
  intro μ hμ
  rcases hcase μ hμ with h | ⟨b, hb, h⟩
  · rw [g2 h]
    exact norm_pos_iff.1 (one_pos.trans (hrep μ h))
  · exact norm_pos_iff.1 (hε.trans_le (hlowG b hb μ h))

/-- **Lemma 5.3(a) without the last inequality of (5.3), and (b)**, with the vertices themselves. -/
theorem extension (hS : Near.Schottky) (hB : BasinFact) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF)
    (hFκ : εF ≤ κ) : ∃ c C : ℝ, 0 < c ∧ c ≤ κ / 2 ∧ 1 ≤ C ∧ ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ)
        (V : ℂ → ℂ)
      (E : ℂ → ℂ → ℂ), SatData κ εF ψp ψ nm k ξ V E → ∃ G Z : ℂ → ℂ, Branch ψ nm (ball 0 (1 + c))
          G ∧
        EqOn G V (ball 0 1) ∧ (∀ μ ∈ ball (0 : ℂ) (1 + c), m nm (ψ μ) (G μ) ≠ 1) ∧
        DifferentiableOn ℂ Z (ball 0 (1 + c)) ∧
        (∀ μ ∈ ball (0 : ℂ) (1 + c), m nm (ψ μ) (G μ) = ξ * exp (Z μ / k ^ 2)) ∧ Z 1 =
            0 ∧ deriv Z 1 = -1 ∧
        (∀ μ ∈ ball (0 : ℂ) (1 + c), ‖Z μ‖ ≤ C) ∧
        ∀ μ : ℂ, ‖μ - 1‖ < c → ‖Z μ - (1 - μ)‖ ≤ C * ‖1 - μ‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hnear⟩ := near hκ
  obtain ⟨ε, ρ, hε, hε1, hρ, hρF, hlow⟩ := mult_lower hS hB hεF (hFκ.trans (by linarith [hκ.2]))
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (6 * C₁)
  have hκ0 := hκ.1
  have hκ1 := hκ.2
  have hk₀p : (0 : ℝ) < k₀ := by linarith
  obtain ⟨t, ht, ht1, htρ, htk, hts⟩ := exists_extension_radius hρ hε hk₀p
  have ht4 : 0 < t ^ 4 := by positivity
  have ht4κ : t ^ 4 ≤ κ / 2 := by linarith
  -- the disk about `1`
  set ρ' := min (t ^ 4) (1 / C₁)
  have hρ' : 0 < ρ' := by positivity
  have hρ't : ρ' ≤ t ^ 4 := min_le_left _ _
  have hρ'C : C₁ * ρ' ≤ 1 := by
    calc C₁ * ρ' ≤ C₁ * (1 / C₁) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  obtain ⟨K, hK, hT⟩ := taylor hρ' (C := 1) zero_le_one
  have hεl : 0 < -Real.log ε := by have := Real.log_neg hε hε1; linarith
  set C := max (max K (3 * C₁)) (6 * (k₀ ^ 2 * -Real.log ε) + 7 * (16 / t))
  refine ⟨min (t ^ 4 / 2) ρ', C, by positivity, (min_le_left _ _).trans (by linarith),
    hK.trans ((le_max_left _ _).trans (le_max_left _ _)), fun ψp ψ nm k ξ V E D => ?_⟩
  have hkN : 0 < k := by linarith [D.two_le]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkN
  have hkc : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk0.ne')
  have hξ0 : ξ ≠ 0 := D.prim.ne_zero hkN.ne'
  have hξn : ‖ξ‖ = 1 := D.prim.norm'_eq_one hkN.ne'
  have hnear' := hnear ψp ψ k ξ D.parent D.chart D.two_le D.prim D.root D.der
  have hlow' := hlow ψ nm k D.nm_pos D.two_le (D.chart.diff.mono (ball_subset_ball (by linarith)))
      D.cyc D.dist
  -- glue
  have hcont := fun b (hb : b ∈ {b : ℂ | ‖b‖ = 1 - t ^ 4}) =>
    D.cont hκ hFκ hC₁ hnear' hε hε1 hρ hρF hlow' hk₀ ht ht1 htρ htk hts hb
  have hψΩ : DifferentiableOn ℂ ψ (ball 0 (1 + t ^ 4)) :=
    D.chart.diff.mono (ball_subset_ball (by linarith))
  obtain ⟨G, hGb, g2, hG1, hsub2, hcov, hcase⟩ :=
    glue_satellite_extension D.nm_pos D.V_branch (D.V_rep hκ) ht (by linarith) hψΩ hcont
  obtain ⟨hlowG, hM0⟩ := satellite_extension_multiplier_ne_zero ht (by linarith) hε htρ
    hGb g2 (D.V_rep hκ) hsub2 hcase hlow'
  have hMa := analyticAt_mult (n := nm) isOpen_ball hψΩ hGb.diff
  -- the multiplier is the model near `1`
  have hmodel : ∀ U : Set ℂ, IsOpen U → Convex ℝ U → (1 : ℂ) ∈ U → U ⊆ ball 0 (1 + t ^ 4)
      → ∀ Zn : ℂ → ℂ,
      DifferentiableOn ℂ Zn U → (∀ μ ∈ U, ψp (ξ * exp (Zn μ / k ^ 2)) = ψ μ ∧
        ξ * exp (Zn μ / k ^ 2) ∈ ball ξ (2 * κ / k)) →
      ∀ μ ∈ U, m nm (ψ μ) (G μ) = ξ * exp (Zn μ / k ^ 2) := fun U hU hUc h1U hUs Zn hZn hZe => by
    obtain ⟨x, hxU, hxb⟩ := mem_closure_iff.1 one_mem_closure U hU h1U
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hMa.mono hUs) (analyticAt_model hU
        hZn)
      hUc.isPreconnected hxU ?_
    filter_upwards [(hU.inter isOpen_ball).mem_nhds ⟨hxU, hxb⟩] with y hy
    rw [g2 hy.2]; exact D.near_eq hκ hU hUc h1U hZn hZe y hy
  have hU1 : ball (1 : ℂ) ρ' ⊆ ball 0 (1 + t ^ 4) := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have h1U : (1 : ℂ) ∈ ball (1 : ℂ) ρ' := mem_ball_self hρ'
  have h1Ω : (1 : ℂ) ∈ ball (0 : ℂ) (1 + t ^ 4) := hU1 h1U
  obtain ⟨Zn, n1, n2, n3, n4⟩ := hnear' (ball 1 ρ') ρ' isOpen_ball h1U
    (hU1.trans (ball_subset_ball (by linarith))) (fun _ hμ => (mem_ball_iff_norm.1 hμ).le)
        (hρ'C.trans hk1)
  have n5 := hmodel _ isOpen_ball (convex_ball _ _) h1U hU1 Zn n1 fun μ hμ => ⟨(n4 μ hμ).2.1,
      (n4 μ hμ).2.2.2⟩
  -- `Z`
  obtain ⟨l, hl, hle⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) (1 + t ^ 4)) ⟨1, h1Ω⟩
      hMa.differentiableOn hM0
  have hM1 : m nm (ψ 1) (G 1) = ξ := by rw [n5 1 h1U, n2, zero_div, exp_zero, mul_one]
  set Z : ℂ → ℂ := fun μ => k ^ 2 * (l μ - l 1)
  have hZd : DifferentiableOn ℂ Z (ball 0 (1 + t ^ 4)) := (hl.sub_const _).const_mul _
  have hZe : ∀ μ ∈ ball (0 : ℂ) (1 + t ^ 4), m nm (ψ μ) (G μ) = ξ * exp (Z μ / k ^ 2) :=
      fun μ hμ => by
    simp only [Z]
    rw [mul_div_cancel_left₀ _ hkc, exp_sub, hle μ hμ, hle 1 h1Ω, hM1]; field_simp
  have hZ1 : Z 1 = 0 := by simp [Z]
  have huniq : ∀ U : Set ℂ, IsPreconnected U → (1 : ℂ) ∈ U → U ⊆ ball 0 (1 + t ^ 4) → ∀ Zn : ℂ → ℂ,
      DifferentiableOn ℂ Zn U → Zn 1 = 0 → (∀ μ ∈ U, m nm (ψ μ) (G μ) = ξ * exp (Zn μ / k ^ 2))
          → EqOn Z Zn U :=
    fun U hUc h1U hUs Zn hZn h0 he μ hμ => by
      have := log_unique hUc ((hZd.continuousOn.mono hUs).div_const ((k : ℂ) ^ 2))
          (hZn.continuousOn.div_const _)
        (fun x hx => mul_left_cancel₀ hξ0 ((hZe x (hUs hx)).symm.trans (he x hx)))
            h1U (by simp only [hZ1, h0]) hμ
      exact (div_left_inj₀ hkc).1 this
  have hZZn := huniq _ (convex_ball _ _).isPreconnected h1U hU1 Zn n1 n2 n5
  -- the area bound on the disk
  have harea : ∀ μ ∈ ball (0 : ℂ) 1, ‖Z μ‖ ^ 2 ≤ 2 * lb μ * (Z μ).re := by
    refine area_bound hkN D.prim.pow_eq_one D.area (D.V_rep hκ)
      (hZd.continuousOn.mono (ball_subset_ball (by linarith))) (fun μ hμ => ?_) ?_
    · rw [← hZe μ (ball_subset_ball (by linarith) hμ), g2 hμ]
    · have := (hZd.differentiableAt (isOpen_ball.mem_nhds h1Ω)).continuousAt.tendsto
      rw [hZ1] at this; exact this.mono_left nhdsWithin_le_nhds
  have hin : ∀ μ : ℂ, ‖μ‖ ≤ 1 - t ^ 4 → ‖Z μ‖ ≤ 16 / t := fun μ hμ => by
    have hμ1 : μ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have h4 := harea μ hμ1
    have h5 := lb_le ht hμ
    have h6 := lb_pos (μ := μ) (by simpa using hμ1)
    have h7 : (Z μ).re ≤ ‖Z μ‖ := (le_abs_self _).trans (abs_re_le_norm _)
    rcases (norm_nonneg (Z μ)).eq_or_lt with h8 | h8
    · rw [← h8]; positivity
    · have h9 : ‖Z μ‖ * ‖Z μ‖ ≤ ‖Z μ‖ * (2 * lb μ) := by nlinarith
      have h10 := le_of_mul_le_mul_left h9 h8
      calc _ ≤ 2 * (8 / t) := h10.trans (by gcongr)
        _ = _ := by ring
  have hΩsub : ball (0 : ℂ) (1 + min (t ^ 4 / 2) ρ') ⊆ ball 0 (1 + t ^ 4) :=
    ball_subset_ball (by linarith [min_le_left (t ^ 4 / 2) ρ'])
  refine ⟨G, Z, hGb.mono hΩsub, g2, fun μ hμ => hG1 μ (hΩsub hμ), hZd.mono hΩsub,
      fun μ hμ => hZe μ (hΩsub hμ), hZ1,
    ?_, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · rw [← n3]
    have he : Z =ᶠ[𝓝 1] Zn := Filter.eventually_of_mem (isOpen_ball.mem_nhds h1U) hZZn
    exact he.deriv_eq
  · -- the bound for `Z`
    have hμ' : ‖μ‖ < 1 + t ^ 4 / 2 := (mem_ball_zero_iff.1 hμ).trans_le (by
        linarith [min_le_left (t ^ 4 / 2) ρ'])
    by_cases hkk : k ≤ k₀
    · refine le_trans ?_ (le_max_right _ _)
      have hkk' : (k : ℝ) ≤ k₀ := by exact_mod_cast hkk
      have hA0 : 0 ≤ (k₀ : ℝ) ^ 2 * -Real.log ε := by positivity
      by_cases h : ‖μ‖ ≤ 1 - t ^ 4
      · have := hin μ h
        have h16 : 0 < 16 / t := by positivity
        linarith
      · push Not at h
        obtain ⟨b, hb, he⟩ := hcov μ h
        have hb' : ‖b‖ = 1 - t ^ 4 := hb
        have hM : 0 < (k : ℝ) ^ 2 * -Real.log ε := by positivity
        have hmap : ∀ w ∈ ball (0 : ℂ) (2 * t ^ 4), b + w ∈ ball b (2 * t ^ 4) := fun w hw => by
          rw [mem_ball_iff_norm, add_sub_cancel_left]; simpa using hw
        have hbc := Complex.borelCaratheodory (f := fun w => -Z (b + w)) (R := 2 * t ^ 4) (z :=
            μ - b) hM
          ((hZd.comp (by fun_prop) fun w hw => hsub2 b hb (hmap w hw)).neg) (fun w hw => ?_)
              (by positivity)
          (by rw [mem_ball_zero_iff, he]; linarith)
        · simp only [add_sub_cancel, norm_neg, add_zero] at hbc
          have h5 := hin b hb'.le
          have h6 : ‖μ - b‖ ≤ 3 / 2 * t ^ 4 := by rw [he]; linarith
          have h7 : 0 < 2 * t ^ 4 - ‖μ - b‖ := by linarith
          refine hbc.trans ?_
          have h8 : 2 * ((k : ℝ) ^ 2 * -Real.log ε) * ‖μ - b‖ / (2 * t ^ 4 - ‖μ - b‖) ≤
              6 * (k₀ ^ 2 * -Real.log ε) := by
            rw [div_le_iff₀ h7]
            have h9 : (k : ℝ) ^ 2 * -Real.log ε ≤ k₀ ^ 2 * -Real.log ε := by gcongr
            have h10 := norm_nonneg (μ - b)
            calc _ ≤ 2 * ((k₀ : ℝ) ^ 2 * -Real.log ε) * ‖μ - b‖ := by gcongr
              _ = (k₀ : ℝ) ^ 2 * -Real.log ε * (2 * ‖μ - b‖) := by ring
              _ ≤ (k₀ : ℝ) ^ 2 * -Real.log ε * (6 * (2 * t ^ 4 - ‖μ - b‖)) :=
                  mul_le_mul_of_nonneg_left (by linarith) hA0
              _ = _ := by ring
          have h9 : ‖Z b‖ * (2 * t ^ 4 + ‖μ - b‖) / (2 * t ^ 4 - ‖μ - b‖) ≤ 7 * (16 / t) := by
            rw [div_le_iff₀ h7]
            calc _ ≤ 16 / t * (7 * (2 * t ^ 4 - ‖μ - b‖)) :=
                  mul_le_mul h5 (by linarith) (by positivity) (by positivity)
              _ = _ := by ring
          linarith
        · -- `Re (-Z) ≤ -k² log ε`
          have hw' := hmap w hw
          have h5 := hlowG b hb _ hw'
          rw [hZe _ (hsub2 b hb hw'), norm_mul, hξn, one_mul, Complex.norm_exp] at h5
          have h6 : Z (b + w) / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Z (b + w) :=
              by push_cast; ring
          rw [h6, re_ofReal_mul, ← Real.log_le_iff_le_exp hε, one_div_mul_eq_div,
              le_div_iff₀ (by positivity)] at h5
          change (-Z (b + w)).re ≤ _
          rw [neg_re]; linarith
    · push Not at hkk
      have hkk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hkk.le
      refine le_trans ?_ ((le_max_right K (3 * C₁)).trans (le_max_left _ _))
      have hR : ∀ w ∈ ball (0 : ℂ) (1 + t ^ 4), ‖w - 1‖ ≤ 3 := fun w hw => by
        rw [mem_ball_zero_iff] at hw
        have := norm_sub_le w 1
        rw [norm_one] at this; linarith
      obtain ⟨Zb, b1, b2, -, b4⟩ := hnear' (ball 0 (1 + t ^ 4)) 3 isOpen_ball h1Ω
        (ball_subset_ball (by linarith)) hR (by linarith)
      have b5 := hmodel _ isOpen_ball (convex_ball _ _) h1Ω Subset.rfl Zb b1 fun μ hμ =>
        ⟨(b4 μ hμ).2.1, (b4 μ hμ).2.2.2⟩
      have hμΩ : μ ∈ ball (0 : ℂ) (1 + t ^ 4) := by rw [mem_ball_zero_iff]; linarith
      rw [huniq _ (convex_ball _ _).isPreconnected h1Ω Subset.rfl Zb b1 b2 b5 hμΩ]
      calc _ ≤ C₁ * ‖μ - 1‖ := (b4 μ hμΩ).1
        _ ≤ C₁ * 3 := by gcongr; exact hR μ hμΩ
        _ = _ := by ring
  · -- the quadratic bound
    have hμρ : ‖μ - 1‖ < ρ' := hμ.trans_le (min_le_right _ _)
    have hmp : ∀ w ∈ ball (0 : ℂ) ρ', 1 + w ∈ ball (1 : ℂ) ρ' := fun w hw => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; simpa using hw
    obtain ⟨-, -, -, q, -⟩ := hT (fun w => Zn (1 + w)) (n1.comp (by fun_prop) hmp) (fun w hw => by
      refine (n4 _ (hmp w hw)).1.trans ?_
      rw [add_sub_cancel_left]
      refine le_trans ?_ hρ'C
      gcongr; exact (mem_ball_zero_iff.1 hw).le)
    have hd : deriv (fun w => Zn (1 + w)) 0 = -1 := by
      rw [deriv_comp_const_add, add_zero, n3]
    have q1 := q (μ - 1) (by simpa using hμρ)
    simp only [hd, add_zero, n2, add_sub_cancel] at q1
    rw [hZZn (by rwa [mem_ball_iff_norm])]
    have e : Zn μ - (1 - μ) = Zn μ - (0 + -1 * (μ - 1)) := by ring
    rw [e, norm_sub_rev 1 μ]
    refine q1.trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)

/--
The function `Z` satisfies the hypotheses of `re_lower`: at the parameters of the attached
components another cycle
attracts, so the vertices do not. -/
lemma satFun_const (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {c C : ℝ} (hc : 0 < c) :
    ∃ A x₀ : ℝ,
      0 ≤ A ∧
        0 < x₀ ∧
          ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ) (E : ℂ → ℂ → ℂ),
            SatData κ εF ψp ψ nm k ξ V E →
              ∀ G Z : ℂ → ℂ,
                Branch ψ nm (ball 0 (1 + c)) G →
                  EqOn G V (ball 0 1) →
                    DifferentiableOn ℂ Z (ball 0 (1 + c)) →
                      (∀ μ ∈ ball (0 : ℂ) (1 + c),
                          m nm (ψ μ) (G μ) = ξ * exp (Z μ / k ^ 2)) →
                        Z 1 = 0 →
                          deriv Z 1 = -1 →
                            (∀ μ ∈ ball (0 : ℂ) (1 + c), ‖Z μ‖ ≤ C) → SatFun c C A x₀ Z :=
  by
  obtain ⟨C₁, hC₁, hnear⟩ := near hκ
  have hκ0 := hκ.1
  set ρ := min (κ / 2) (1 / C₁)
  have hρ : 0 < ρ := by positivity
  have hρC : C₁ * ρ ≤ 1 := by
    calc
      C₁ * ρ ≤ C₁ * (1 / C₁) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  obtain ⟨K, hK, hT⟩ := taylor hρ (C := 1) zero_le_one
  set x₀ := min (min (ρ / 2) (1 / 2)) (min (1 / K) (c / 4))
  have hx₀ : 0 < x₀ := by positivity
  refine ⟨K, x₀, by linarith, hx₀, fun ψp ψ nm k ξ V E D G Z hG hGV hZ hM h1 hd hb => ?_⟩
  have hkN : 0 < k := by linarith [D.two_le]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkN
  have hξn : ‖ξ‖ = 1 := D.prim.norm'_eq_one hkN.ne'
  have hnorm :
    ∀ μ ∈ ball (0 : ℂ) (1 + c), ‖m nm (ψ μ) (G μ)‖ = Real.exp ((Z μ).re / k ^ 2) :=
    fun μ hμ => by
    rw [hM μ hμ, norm_mul, hξn, one_mul, Complex.norm_exp]
    have : Z μ / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Z μ := by push_cast; ring
    rw [this, re_ofReal_mul]; congr 1; ring
  refine ⟨hZ, hb, h1, hd, fun μ hμ => ?_, fun r η hr hη x hx hxx => ?_⟩
  · have hμ' := ball_subset_ball (show (1 : ℝ) ≤ 1 + c by linarith) hμ
    have h2 := D.V_rep hκ μ hμ
    rw [← hGV hμ, hnorm μ hμ', Real.one_lt_exp_iff] at h2
    exact (div_pos_iff_of_pos_right (by positivity)).1 h2
  · obtain ⟨ψ', s1, s2, s3, s4⟩ := D.sat r η hr hη
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have x1 : x ≤ ρ / 2 := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
    have x2 : x ≤ 1 / 2 := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
    have x3 : x ≤ 1 / K := hxx.trans ((min_le_right _ _).trans (min_le_left _ _))
    have x4 : x ≤ c / 4 := hxx.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨Zn, n1, n2, n3, n4⟩ :=
      hnear ψ ψ' r η (Or.inl D.chart) s1 hr hη s2 s3 (ball 1 ρ) ρ isOpen_ball
        (mem_ball_self hρ)
        (fun w hw => by
          rw [mem_ball_iff_norm] at hw
          rw [mem_ball_zero_iff]
          have := norm_add_le (w - 1) 1
          rw [sub_add_cancel, norm_one] at this; linarith [min_le_left (κ / 2) (1 / C₁)])
        (fun _ hμ => (mem_ball_iff_norm.1 hμ).le) (by linarith)
    have hmp : ∀ w ∈ ball (0 : ℂ) ρ, 1 + w ∈ ball (1 : ℂ) ρ := fun w hw => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; simpa using hw
    obtain ⟨-, -, -, q, -⟩ :=
      hT (fun w => Zn (1 + w)) (n1.comp (by fun_prop) hmp)
        (fun w hw => by
          refine (n4 _ (hmp w hw)).1.trans ?_
          rw [add_sub_cancel_left]
          refine le_trans ?_ hρC
          gcongr; exact (mem_ball_zero_iff.1 hw).le)
    have hdn : deriv (fun w => Zn (1 + w)) 0 = -1 := by
      rw [deriv_comp_const_add, add_zero, n3]
    have hxn : ‖-(x : ℂ)‖ = x := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hxb : -(x : ℂ) ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, hxn]; linarith
    have q1 := q _ hxb
    simp only [hdn, add_zero, n2] at q1
    rw [hxn] at q1
    set μ' : ℂ := 1 + -(x : ℂ)
    set δ : ℂ := Zn μ' - x
    have hδ : ‖δ‖ ≤ K * x ^ 2 :=
      by
      refine le_trans (le_of_eq ?_) q1
      congr 1; simp only [δ]; ring
    refine ⟨δ, hδ, ?_⟩
    have e : (x : ℂ) + δ = Zn μ' := by simp only [δ]; ring
    rw [e]
    set μ := η * exp (Zn μ' / r ^ 2)
    have hμψ : ψ μ = ψ' μ' := (n4 _ (hmp _ hxb)).2.1
    have hμ : μ ∈ ball (0 : ℂ) (1 + c) :=
      by
      have h2 : ‖Zn μ'‖ ≤ 2 * x := by
        rw [← e]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
        have : K * x ≤ 1 := by
          calc
            _ ≤ K * (1 / K) := by gcongr
            _ = 1 := by field_simp
        nlinarith
      have h3 : (Zn μ' / (r : ℂ) ^ 2).re ≤ x :=
        by
        refine (le_abs_self _).trans ((abs_re_le_norm _).trans ?_)
        rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
        have h4 : (2 : ℝ) ≤ r ^ 2 := by nlinarith
        calc
          _ ≤ x * 2 := by linarith
          _ ≤ _ := by gcongr
      rw [mem_ball_zero_iff, norm_mul, hη.norm'_eq_one (by omega), one_mul,
        Complex.norm_exp]
      have h4 : Real.exp x ≤ 1 + 2 * x :=
        by
        have h5 := Real.one_sub_le_exp_neg x
        rw [Real.exp_neg] at h5
        have h6 := Real.exp_pos x
        have h7 : (1 - x) * Real.exp x ≤ 1 := by
          calc
            _ ≤ (Real.exp x)⁻¹ * Real.exp x := by gcongr
            _ = 1 := inv_mul_cancel₀ h6.ne'
        have h8 : (1 - x) * Real.exp x ≤ (1 - x) * (1 + 2 * x) := h7.trans (by nlinarith)
        exact le_of_mul_le_mul_left h8 (by linarith)
      linarith [Real.exp_le_exp.2 h3]
        -- another cycle attracts
    have hμ'n : ‖μ'‖ < 1 :=
      by
      have : μ' = ((1 - x : ℝ) : ℂ) := by simp only [μ']; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    obtain ⟨z, z1, z2⟩ := s4 μ' hμ'n
    have h2 : 1 ≤ ‖m nm (ψ μ) (G μ)‖ := by
      by_contra h
      push Not at h
      have hkn : nm < r * (k * nm) :=
        by
        have h3 : 2 * nm ≤ k * nm := Nat.mul_le_mul_right _ D.two_le
        have h4 : 2 * (k * nm) ≤ r * (k * nm) := Nat.mul_le_mul_right _ hr
        have := D.nm_pos
        omega
      have :=
        attracting_period D.nm_pos (D.nm_pos.trans hkn) (hG.per μ hμ) (hμψ ▸ z1) h
          (by rw [hμψ, z2]; exact hμ'n)
      omega
    rw [hnorm μ hμ, Real.one_le_exp_iff] at h2
    by_contra h
    push Not at h
    exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos h (by positivity)))

/--
**[Jas26b, Lemma 5.3]**. The constants `cV`, `C` depend only on `κ` and `εF`, the absolute
constants of Theorem 2.1 and
Lemma 4.1. `G` is the continuation of the vertices along `ψ`, so `m nm (ψ μ) (G μ)` is `μ₋`, and
`k² log(μ₋/ξ) = Z`.
-/
theorem lemma_5_3 (hS : Near.Schottky) (hB : BasinFact) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ cV C : ℝ,
      0 < cV ∧
        cV < 1 / 2 ∧
          1 ≤ C ∧
            ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ) (E : ℂ → ℂ → ℂ),
              SatData κ εF ψp ψ nm k ξ V E →
                ∃ G Z : ℂ → ℂ,
                  -- (a)
                  (Branch ψ nm (ball 0 (1 + cV)) G ∧
                      EqOn G V (ball 0 1) ∧
                        (∀ μ ∈ ball (0 : ℂ) (1 + cV),
                            m nm (ψ μ) (G μ) ≠ 0 ∧ m nm (ψ μ) (G μ) ≠ 1) ∧
                          DifferentiableOn ℂ Z (ball 0 (1 + cV)) ∧
                            (∀ μ ∈ ball (0 : ℂ) (1 + cV),
                                m nm (ψ μ) (G μ) = ξ * exp (Z μ / k ^ 2)) ∧
                              (∀ μ ∈ ball (0 : ℂ) (1 + cV), ‖Z μ‖ ≤ C) ∧
                                Z 1 = 0 ∧
                                  deriv Z 1 = -1 ∧
                                    ∀ μ : ℂ, ‖μ‖ ≤ 1 → cV * (1 - μ.re) ≤ (Z μ).re) ∧
                    -- (b)
                    (∀ μ : ℂ, ‖μ - 1‖ < cV → ‖Z μ - (1 - μ)‖ ≤ C * ‖1 - μ‖ ^ 2) ∧
                      -- (c)
                      (‖(m nm (ψ 0) (G 0))⁻¹ - starRingEnd ℂ ξ‖ ≤ C / k ^ 2 ∧
                        1 / (C * k) ≤ 1 - (‖m nm (ψ 0) (G 0)‖ ^ k)⁻¹ ∧
                          1 - (‖m nm (ψ 0) (G 0)‖ ^ k)⁻¹ ≤ C / k) :=
  by
  obtain ⟨c, C, hc, hcκ, hC, H⟩ := extension hS hB hκ hεF hFκ
  obtain ⟨A, x₀, hA, hx₀, hsat⟩ := satFun_const (εF := εF) hκ (C := C) hc
  obtain ⟨c', hc', hlow⟩ := re_lower (C := C) hc (by linarith) hA hx₀
  have hκ1 := hκ.2
  set cV := min c c'
  have hcV : 0 < cV := lt_min hc hc'
  have hcVc : cV ≤ c := min_le_left _ _
  have hCe : C ≤ C * Real.exp C :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  set C' := max (C * Real.exp C) (2 / cV)
  have hCC' : C ≤ C' := hCe.trans (le_max_left _ _)
  refine ⟨cV, C', hcV, by linarith, hC.trans hCC', fun ψp ψ nm k ξ V E D => ?_⟩
  obtain ⟨G, Z, g1, g2, g3, z1, z2, z3, z4, z5, z6⟩ := H ψp ψ nm k ξ V E D
  have hZsat := hsat ψp ψ nm k ξ V E D G Z g1 g2 z1 z2 z3 z4 z5
  have hsub : ball (0 : ℂ) (1 + cV) ⊆ ball 0 (1 + c) := ball_subset_ball (by linarith)
  have hkN : 0 < k := by linarith [D.two_le]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkN
  have hξn : ‖ξ‖ = 1 := D.prim.norm'_eq_one hkN.ne'
  have hξ0 : ξ ≠ 0 := D.prim.ne_zero hkN.ne'
  have hre : ∀ μ : ℂ, ‖μ‖ ≤ 1 → cV * (1 - μ.re) ≤ (Z μ).re := fun μ hμ =>
    by
    refine le_trans ?_ (hlow Z hZsat μ hμ)
    have : 0 ≤ 1 - μ.re := by linarith [(le_abs_self _).trans ((abs_re_le_norm μ).trans hμ)]
    gcongr; exact min_le_right _ _
  refine
    ⟨G, Z,
      ⟨g1.mono hsub, g2, fun μ hμ => ⟨?_, g3 μ (hsub hμ)⟩, z1.mono hsub, fun μ hμ =>
        z2 μ (hsub hμ), fun μ hμ => (z5 μ (hsub hμ)).trans hCC', z3, z4, hre⟩,
      fun μ hμ => (z6 μ (hμ.trans_le hcVc)).trans (by gcongr), ?_⟩
  · rw [z2 μ (hsub hμ)];
    exact
      mul_ne_zero hξ0
        (exp_ne_zero _)
          -- (c)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 + c) := mem_ball_self (by linarith)
  have hM := z2 0 h0
  set R := (Z 0).re
  have hR1 : cV ≤ R := by have := hre 0 (by simp); simpa using this
  have hR2 : R ≤ C := (le_abs_self _).trans ((abs_re_le_norm _).trans (z5 0 h0))
  have hwn : ‖-(Z 0 / (k : ℂ) ^ 2)‖ ≤ C / k ^ 2 := by
    rw [norm_neg, norm_div, norm_pow, Complex.norm_natCast]; gcongr; exact z5 0 h0
  have hwC : C / (k : ℝ) ^ 2 ≤ C := div_le_self (by linarith) (one_le_pow₀ hk1)
  have hpow : (‖m nm (ψ 0) (G 0)‖ ^ k)⁻¹ = Real.exp (-(R / k)) :=
    by
    rw [hM, norm_mul, hξn, one_mul, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_neg]
    have : Z 0 / (k : ℂ) ^ 2 = ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * Z 0 := by push_cast; ring
    rw [this, re_ofReal_mul]; congr 1; field_simp; rfl
  have hR0 : 0 < R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hconj : starRingEnd ℂ ξ = ξ⁻¹ := (Complex.inv_eq_conj hξn).symm
    have e : (m nm (ψ 0) (G 0))⁻¹ - starRingEnd ℂ ξ = ξ⁻¹ * (exp (-(Z 0 / k ^ 2)) - 1) := by
      rw [hM, hconj, mul_inv, exp_neg]; ring
    rw [e, norm_mul, norm_inv, hξn, inv_one, one_mul]
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(Z 0 / (k : ℂ) ^ 2)) 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one] at h1
    calc
      _ ≤ _ := h1
      _ ≤ C / k ^ 2 * Real.exp C := by gcongr; exact hwn.trans hwC
      _ = C * Real.exp C / k ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [hpow]
    have h1 := Real.add_one_le_exp (R / k)
    have h2 : 0 < R / k := by positivity
    have h3 : Real.exp (-(R / k)) ≤ (1 + R / k)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith)
    have h4 : cV / (2 * k) ≤ 1 - (1 + R / k)⁻¹ :=
      by
      have e : 1 - (1 + R / k)⁻¹ = R / (k + R) := by field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have : cV * R ≤ 1 * R := by gcongr; linarith
      nlinarith
    have h5 : 1 / (C' * k) ≤ cV / (2 * k) := by
      calc
        _ ≤ 1 / (2 / cV * k) := by gcongr; exact le_max_right _ _
        _ = _ := by field_simp
    linarith
  · rw [hpow]
    have h1 := Real.add_one_le_exp (-(R / k))
    have h2 : R / k ≤ C' / k := by gcongr; linarith
    linarith

/--
**The fields `Z_diff`, `Z_one`, `Z_near`, `Z_bdd`, `mult` of `MLC.Chart.Attached`**, with one
absolute `C₁`. `mm` is the
multiplier of the vertices as a function of the parameter `c` (the field `m` of `Attached`).
-/
theorem attached_fields (hS : Near.Schottky) (hB : BasinFact) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C₁ : ℝ,
      1 ≤ C₁ ∧
        ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ) (E : ℂ → ℂ → ℂ),
          SatData κ εF ψp ψ nm k ξ V E →
            ∃ Z : ℂ → ℂ,
              DifferentiableOn ℂ Z (ball 0 (1 + 1 / C₁)) ∧
                Z 1 = 0 ∧
                  (∀ μ : ℂ, ‖μ - 1‖ < 1 / C₁ → ‖Z μ - (1 - μ)‖ ≤ C₁ * ‖1 - μ‖ ^ 2) ∧
                    (∀ μ : ℂ, ‖μ‖ < 1 + 1 / C₁ → ‖Z μ‖ ≤ C₁) ∧
                      ∀ mm : ℂ → ℂ,
                        AnalyticAt ℂ mm (ψ 1) →
                          (∀ᶠ μ in 𝓝[ball 0 1] 1, mm (ψ μ) = m nm (ψ μ) (V μ)) →
                            ∀ᶠ μ in 𝓝 (1 : ℂ), mm (ψ μ) = ξ * exp (Z μ / k ^ 2) :=
  by
  obtain ⟨c, C, hc, -, hC, H⟩ := lemma_5_3 hS hB hκ hεF hFκ
  have hκ0 := hκ.1
  set C₁ := max C (1 / c)
  have hC₁ : 0 < C₁ := by positivity
  have h1 : 1 / C₁ ≤ c := by
    rw [div_le_iff₀ hC₁]
    calc
      1 = c * (1 / c) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hCC : C ≤ C₁ := le_max_left _ _
  refine ⟨C₁, hC.trans hCC, fun ψp ψ nm k ξ V E D => ?_⟩
  obtain ⟨G, Z, ⟨-, g2, -, z1, z2, z5, z3, -, -⟩, z6, -⟩ := H ψp ψ nm k ξ V E D
  refine
    ⟨Z, z1.mono (ball_subset_ball (by linarith)), z3, fun μ hμ =>
      (z6 μ (hμ.trans_le h1)).trans (by gcongr), fun μ hμ =>
      (z5 μ (by rw [mem_ball_zero_iff]; linarith)).trans hCC, fun mm hmm hev => ?_⟩
  have h1c : (1 : ℂ) ∈ ball (0 : ℂ) (1 + c) := by rw [mem_ball_zero_iff, norm_one]; linarith
  have h1κ : (1 : ℂ) ∈ ball (0 : ℂ) (1 + κ) := by rw [mem_ball_zero_iff, norm_one]; linarith
  have a1 : AnalyticAt ℂ (fun μ => mm (ψ μ)) 1 :=
    hmm.comp (D.chart.diff.analyticAt (isOpen_ball.mem_nhds h1κ))
  have a2 := analyticAt_model (ξ := ξ) (k := k) isOpen_ball z1 1 h1c
  refine (a1.frequently_eq_iff_eventually_eq a2).1 ?_
  have h2 : ∀ᶠ μ in 𝓝[ball 0 1] (1 : ℂ), mm (ψ μ) = ξ * exp (Z μ / k ^ 2) ∧ μ ≠ 1 :=
    by
    filter_upwards [hev, self_mem_nhdsWithin] with μ hμ hμ1
    refine ⟨?_, fun h => ?_⟩
    · rw [hμ, ← g2 hμ1]; exact z2 μ (ball_subset_ball (by linarith) hμ1)
    · rw [h, mem_ball_zero_iff, norm_one] at hμ1; exact lt_irrefl _ hμ1
  have : (𝓝[ball (0 : ℂ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 one_mem_closure
  rw [frequently_nhdsWithin_iff]
  exact h2.frequently.filter_mono nhdsWithin_le_nhds

/-! ## 9. The hypotheses are satisfiable -/

end MLC.Vertex
