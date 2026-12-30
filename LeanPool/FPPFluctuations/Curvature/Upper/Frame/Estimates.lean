/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Trial
import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Estimates
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The transverse slope gap in the adapted chart and the endpoint penalty estimates
of pl:996–1004 and pl:1073–1080. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem upper_frame_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun z : Pt 1 => z.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

private theorem upper_frame_point_zero : point (corVtx 0 0 1) = pt2 0 1 := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change ((0 - 0 * 1 : ℤ) : ℝ) = 0
    norm_num
  · apply PiLp.ext
    intro i
    change ((1 : ℤ) : ℝ) = 1
    exact Int.cast_one

private theorem upper_frame_form_zero (μ : PtNorm 1) (t p : ℝ) :
    upperForm μ t p (point (corVtx 0 0 1)) = p := by
  rw [upper_frame_point_zero]
  change (slopeCost μ t - t * p) * 0 + p * 1 = p
  rw [mul_zero, zero_add, mul_one]

private theorem upper_frame_vertical_zero (μ : PtNorm 1) :
    corVertical μ 0 = μ.val (pt2 0 1) := by
  rw [corVertical, upper_frame_point_zero]

private theorem upper_frame_amplitude (A x : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (hx : ∀ j, 1 ≤ x j) : ∀ᶠ j in atTop, 1 ≤ A j * x j ∧ x j ≤ A j * x j := by
  filter_upwards [hA.eventually_ge_atTop 1] with j hj
  have h := mul_le_mul_of_nonneg_right hj (zero_le_one.trans (hx j))
  rw [one_mul] at h
  exact ⟨(hx j).trans h, h⟩

private theorem upper_frame_slope_le_one {n : ℕ} {y : ℤ} (hn : 1 ≤ n)
    (hy : |(y : ℝ)| ≤ n) : |(y : ℝ) / n| ≤ 1 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast zero_lt_one.trans_le hn
  rw [abs_div, abs_of_pos hn₀]
  exact (div_le_one₀ hn₀).mpr hy

private theorem upper_frame_width_bounds (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 2) :
    ∀ (n : ℕ) (Z t : ℝ), 1 ≤ n → 1 ≤ Z → |t| ≤ 1 →
      let Q := envelopeB μ ρ Z n t
      let w := upperWidth μ ρ Z n t
      0 < Q ∧ 0 < w ∧ |upperSecant μ ρ Z n t| + Q / w ≤ μ.val (pt2 0 1) := by
  obtain ⟨c, hc, hbounds⟩ := scWidth_bounds μ hρ hρ'
  intro n Z t hn hZ ht
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast zero_lt_one.trans_le hn
  obtain ⟨hQ, hw, _, hp⟩ := hbounds n Z t hn hZ (ht.trans (by norm_num))
  have hQ₀ := (mul_pos (mul_pos hc (sq_pos_of_pos (zero_lt_one.trans_le hZ)))
    (Real.rpow_pos_of_pos hn₀ ρ)).trans_le hQ
  exact ⟨hQ₀, (mul_pos hc hQ₀).trans_le hw, hp⟩

/-- (u:strict) along the sequence (pl:996–1004), with the regime facts used by u:local. -/
theorem upper_strict_eventually (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (_hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j))) :
    ∃ κ₀ cq Cw : ℝ, 0 < κ₀ ∧ 0 < cq ∧ 0 < Cw ∧ (σ = 0 ∨ σ = 1 ∨ σ = -1) ∧ ∀ᶠ j in atTop,
      0 ≤ σ * ((y j : ℝ) / n j) ∧ |upperForm μ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j)
        ((y j : ℝ) / n j)) (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ₀ ∧
      (A j * x j) ^ 2 * upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) ≤ (envelopeB μ ρ (A j *
        x j) (n j) ((y j : ℝ) / n j)) ^ 2 ∧ cq * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)
        ≤ upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) ∧ upperWidth μ ρ (A j * x j) (n j) ((y
        j : ℝ) / n j) ≤ Cw * n j := by
  let m := μ.val (pt2 0 1)
  let t (j : ℕ) : ℝ := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  have ht (j : ℕ) := upper_frame_slope_le_one (hn j) (hy j)
  have hZ := upper_frame_amplitude A x hA (fun j => (hx j).1)
  obtain ⟨cq, Cw, hcq, hCw, hscale⟩ := upper_failure_scales F hF P hP μ hμ ρ hρ hρ'
  have hscales : ∀ᶠ j in atTop, Z j ^ 2 * w j ≤ Q j ^ 2 ∧ cq * Q j ≤ w j ∧
      w j ≤ Cw * n j := by
    filter_upwards [hZ] with j hj
    obtain ⟨_, _, hlow, hsq, hupp⟩ :=
      hscale (n j) (Z j) (x j) (y j) (hn j) hj.1 (hx j).1 hj.2 (hy j) (hfail j)
    exact ⟨hsq, hlow, hupp⟩
  suffices ∃ k : ℝ, 0 < k ∧ (σ = 0 ∨ σ = 1 ∨ σ = -1) ∧ ∀ᶠ j in atTop,
      0 ≤ (σ : ℝ) * t j ∧
      |upperForm μ (t j) (p j) (point (corVtx σ 0 1))| ≤ corVertical μ σ - k by
    obtain ⟨k, hk, hchart, hgap⟩ := this
    refine ⟨k, cq, Cw, hk, hcq, hCw, hchart, ?_⟩
    filter_upwards [hgap, hscales] with j hj hs
    exact ⟨hj.1, hj.2, hs⟩
  have hm : 0 < m := upper_frame_vertical_pos μ
  rcases hσ with ⟨rfl, hdpos | hp⟩ | ⟨_, htilt⟩
  · refine ⟨d / 2, half_pos hdpos, Or.inl rfl, ?_⟩
    filter_upwards [hZ, hd.eventually_const_lt (half_lt_self hdpos)] with j hj hjd
    have hgap := (upper_frame_width_bounds μ hρ hρ'.le (n j) (Z j) (t j)
      (hn j) hj.1 (ht j)).2.2
    change |p j| + Q j / w j ≤ m at hgap
    change d / 2 < Q j / w j at hjd
    rw [upper_frame_form_zero, upper_frame_vertical_zero]
    exact ⟨by simp, by linarith only [hgap, hjd]⟩
  · refine ⟨m / 8, by positivity, Or.inl rfl, .of_forall fun j => ?_⟩
    rw [upper_frame_form_zero, upper_frame_vertical_zero]
    exact ⟨by simp, by linarith only [hp j]⟩
  · have hswap := timeConstant_swap F P hP μ hμ
    have hrefl := timeConstant_refl F P hP μ hμ
    have htilted : ∀ᶠ j in atTop, t j ≠ 0 ∧ 0 ≤ (σ : ℝ) * t j ∧
        |upperForm μ (t j) (p j) (point (corVtx σ 0 1))| ≤ corVertical μ σ - 5 / 8 * m := by
      filter_upwards [hZ] with j hj
      have hw := (upper_frame_width_bounds μ hρ hρ'.le (n j) (Z j) (t j)
        (hn j) hj.1 (ht j)).2.1
      have hn₀ : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
      exact abs_upperForm_tilt_le μ hswap hrefl (t j) (w j / n j) (ht j)
        (div_pos hw hn₀) (htilt j).1 σ (htilt j).2
    obtain ⟨j, hj⟩ := htilted.exists
    have hsign := (htilt j).2
    have hchart : σ = 0 ∨ σ = 1 ∨ σ = -1 := by
      rcases hj.1.lt_or_gt with hneg | hpos
      · right
        right
        rw [sign_neg hneg, SignType.coe_neg_one] at hsign
        exact_mod_cast hsign
      · right
        left
        rw [sign_pos hpos, SignType.coe_one] at hsign
        exact_mod_cast hsign
    exact ⟨5 / 8 * m, by positivity, hchart, htilted.mono fun _ h => h.2⟩

private theorem upper_frame_sqrt_pos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    0 < Real.sqrt (lam ^ 2 + s ^ 2) :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _))

private theorem upper_frame_abs_le_sqrt (lam s : ℝ) : |s| ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem upper_frame_abs_div_sqrt_le_one {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    |s / Real.sqrt (lam ^ 2 + s ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (upper_frame_sqrt_pos hlam s)]
  exact (div_le_one (upper_frame_sqrt_pos hlam s)).mpr (upper_frame_abs_le_sqrt lam s)

private theorem upper_frame_sqrt_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (lam ^ 2 + x ^ 2)) (s / Real.sqrt (lam ^ 2 + s ^ 2)) s := by
  have hsq := ((hasDerivAt_id s).pow 2).const_add (lam ^ 2)
  have h := HasDerivAt.sqrt hsq (show lam ^ 2 + s ^ 2 ≠ 0 from
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)).ne')
  convert h using 1
  · funext x
    simp only [Pi.pow_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [(upper_frame_sqrt_pos hlam s).ne']

private theorem upper_frame_symm_lower {M lam : ℝ} (hM : 1 ≤ M) (s : ℝ) :
    |s| / 2 ≤ scPenSym M lam s := by
  calc
    |s| / 2 ≤ |s| := half_le_self (abs_nonneg s)
    _ = 1 * |s| := (one_mul _).symm
    _ ≤ M * |s| := mul_le_mul_of_nonneg_right hM (abs_nonneg s)
    _ ≤ scPenSym M lam s :=
      mul_le_mul_of_nonneg_left (upper_frame_abs_le_sqrt lam s) (zero_le_one.trans hM)

private theorem upper_frame_symm_deriv {M lam : ℝ} (hM : 1 ≤ M) (hlam : 0 < lam) (s : ℝ) :
    |deriv (scPenSym M lam) s| ≤ M := by
  have hD : HasDerivAt (scPenSym M lam) (M * (s / Real.sqrt (lam ^ 2 + s ^ 2))) s :=
    (upper_frame_sqrt_hasDerivAt hlam s).const_mul M
  rw [hD.deriv, abs_mul, abs_of_nonneg (zero_le_one.trans hM)]
  exact mul_le_of_le_one_right (zero_le_one.trans hM) (upper_frame_abs_div_sqrt_le_one hlam s)

private theorem upper_frame_deriv_gap {p m k r M a : ℝ}
    (hp : |p| ≤ m - k) (hr : 0 ≤ r) (ha : |a| ≤ M) (hM : r * M ≤ k / 2) :
    |p + r * a| ≤ m - k / 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hr]
  linarith only [hp, (mul_le_mul_of_nonneg_left ha hr).trans hM]

private theorem upper_frame_asymm {m δ lam p r : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hr : 0 < r) (hδr : 4 * δ ≤ r)
    (hp : |p| + r ≤ m) (s : ℝ) :
    |s| / 2 ≤ scPenAsym m δ lam p (1 / r) 1 s ∧
    |p + r * deriv (scPenAsym m δ lam p (1 / r) 1) s| ≤ m - δ := by
  have hm : 0 < m - δ := by linarith only [hδ, hδr, hp, abs_nonneg p]
  have hls : r / 2 ≤ m - δ - |p| := by linarith only [hδr, hp, hr]
  have hrest := mul_le_mul_of_nonneg_right hls (abs_nonneg s)
  have hsqrt := mul_le_mul_of_nonneg_left (upper_frame_abs_le_sqrt lam s) hm.le
  constructor
  · rw [scPenAsym, one_mul, one_div_mul_eq_div]
    apply (le_div_iff₀ hr).mpr
    linarith only [hrest, hsqrt, le_abs_self (p * s), abs_mul p s]
  · have hD : HasDerivAt (scPenAsym m δ lam p (1 / r) 1)
        (1 / r * ((m - δ) * (s / Real.sqrt (lam ^ 2 + s ^ 2)) - p)) s := by
      have hdiff : HasDerivAt (fun q => (m - δ) * Real.sqrt (lam ^ 2 + q ^ 2) - p * q)
          ((m - δ) * (s / Real.sqrt (lam ^ 2 + s ^ 2)) - p) s :=
        HasDerivAt.sub ((upper_frame_sqrt_hasDerivAt hlam s).const_mul (m - δ))
          (hasDerivAt_const_mul p)
      have hfun : scPenAsym m δ lam p (1 / r) 1 =
          fun q => 1 / r * ((m - δ) * Real.sqrt (lam ^ 2 + q ^ 2) - p * q) := by
        funext q
        rw [scPenAsym, one_mul]
      rw [hfun]
      exact hdiff.const_mul (1 / r)
    rw [hD.deriv, ← mul_assoc, mul_one_div_cancel hr.ne', one_mul, add_sub_cancel]
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_of_le_one_right hm.le (upper_frame_abs_div_sqrt_le_one hlam s)

/-- (u:penlb), (u:penlip) (pl:1073–1080). -/
theorem upper_penalty_estimates (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, ∀ s : ℝ,
      |s| / 2 ≤ upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y
        j : ℝ) / n j))) 0 s ∧ |s| / 2 ≤ upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j)
        ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A
        j * x j) (n j) ((y j : ℝ) / n j))) 1 s ∧
      |upperForm μ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (point
        (corVtx σ 0 1)) + envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (upperWidth μ ρ (A j
        * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j))) * deriv (upperPenalty μ mode
        lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n j)
        ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))) 0) s| ≤
        corVertical μ σ - κ ∧
      |-upperForm μ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (point
        (corVtx σ 0 1)) + envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (upperWidth μ ρ (A j
        * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j))) * deriv (upperPenalty μ mode
        lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n j)
        ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))) 1) s| ≤
        corVertical μ σ - κ := by
  let m := μ.val (pt2 0 1)
  let t (j : ℕ) : ℝ := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  let r (j : ℕ) := Q j / w j
  have hw : ∀ᶠ j in atTop, 0 < r j ∧ |p j| + r j ≤ m := by
    filter_upwards [upper_frame_amplitude A x hA (fun j => (hx j).1)] with j hj
    obtain ⟨hQ, hw, hgap⟩ := upper_frame_width_bounds μ hρ hρ'.le (n j) (Z j) (t j)
      (hn j) hj.1 (upper_frame_slope_le_one (hn j) (hy j))
    exact ⟨div_pos hQ hw, hgap⟩
  cases mode with
  | symm M =>
      obtain ⟨hM, rfl⟩ := hmode
      obtain ⟨k, _, _, hk, _, _, hchart, hgap⟩ :=
        upper_strict_eventually F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ 0 hA hn hx hy hreg hfail hd hσ
      have hMul : Tendsto (fun j => r j * (2 * M)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hd.mul (tendsto_const_nhds (x := 2 * M))
      refine ⟨k / 2, half_pos hk, ?_⟩
      filter_upwards [hw, hgap, hMul.eventually_lt_const (half_pos hk)] with j hj hjgap hjM
      let Λ := 1 + (σ : ℝ) * t j
      have hΛ : 1 ≤ Λ := le_add_of_nonneg_right hjgap.1
      have ht := abs_le.mp (upper_frame_slope_le_one (hn j) (hy j))
      have hΛ₂ : Λ ≤ 2 := by
        dsimp only [Λ]
        rcases hchart with hzero | hone | hneg
        · simpa only [hzero, Int.cast_zero, zero_mul, add_zero] using (one_le_two : (1 : ℝ) ≤ 2)
        · simp only [hone, Int.cast_one, one_mul]
          linarith only [ht.2]
        · simp only [hneg, Int.cast_neg, Int.cast_one, neg_one_mul]
          linarith only [ht.1]
      have hM' : (r j * Λ) * M ≤ k / 2 := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hΛ₂ (zero_le_one.trans hM)) hj.1.le).trans hjM.le
      have hr : 0 ≤ r j * Λ := mul_nonneg hj.1.le (zero_le_one.trans hΛ)
      have hscale : Q j / (w j / Λ) = r j * Λ := by
        rw [div_div_eq_mul_div, mul_div_right_comm]
      intro s
      change
        |s| / 2 ≤ scPenSym M lam s ∧ |s| / 2 ≤ scPenSym M lam s ∧
        |upperForm μ (t j) (p j) (point (corVtx σ 0 1)) +
          Q j / (w j / Λ) * deriv (scPenSym M lam) s| ≤ corVertical μ σ - k / 2 ∧
        |-upperForm μ (t j) (p j) (point (corVtx σ 0 1)) +
          Q j / (w j / Λ) * deriv (scPenSym M lam) s| ≤ corVertical μ σ - k / 2
      rw [hscale]
      have hlow := upper_frame_symm_lower (lam := lam) hM s
      have hD := upper_frame_symm_deriv hM hlam s
      refine ⟨hlow, hlow, upper_frame_deriv_gap hjgap.2.1 hr hD hM', ?_⟩
      have hneg : |-upperForm μ (t j) (p j) (point (corVtx σ 0 1))| ≤ corVertical μ σ - k := by
        rw [abs_neg]
        exact hjgap.2.1
      exact upper_frame_deriv_gap hneg hr hD hM'
  | asymm δ =>
      obtain ⟨rfl, hδ, hδd⟩ := hmode
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hw, hd.eventually_const_lt hδd] with j hj hjδ
      change 4 * δ < r j at hjδ
      intro s
      have h₀ := upper_frame_asymm hlam hδ hj.1 hjδ.le hj.2 s
      have hneg : |-p j| + r j ≤ m := by rw [abs_neg]; exact hj.2
      have h₁ := upper_frame_asymm hlam hδ hj.1 hjδ.le hneg s
      have hEq : scPenAsym m δ lam (-p j) (1 / r j) 1 =
          scPenAsym m δ lam (p j) (1 / r j) (-1) := by
        funext q
        simp only [scPenAsym, one_mul, neg_one_mul]
      rw [hEq] at h₁
      let φ := upperPenalty μ (.asymm δ) lam (p j) (w j / Q j)
      change |s| / 2 ≤ φ 0 s ∧ |s| / 2 ≤ φ 1 s ∧
        |upperForm μ (t j) (p j) (point (corVtx 0 0 1)) +
          Q j / (w j / (1 + ((0 : ℤ) : ℝ) * t j)) * deriv (φ 0) s| ≤ corVertical μ 0 - δ ∧
        |-upperForm μ (t j) (p j) (point (corVtx 0 0 1)) +
          Q j / (w j / (1 + ((0 : ℤ) : ℝ) * t j)) * deriv (φ 1) s| ≤ corVertical μ 0 - δ
      have hinv : w j / Q j = 1 / r j := (one_div_div (Q j) (w j)).symm
      have hφ₀ : φ 0 = scPenAsym m δ lam (p j) (1 / r j) 1 := by
        funext q
        simp only [φ, upperPenalty, hinv, ite_true, m]
      have hφ₁ : φ 1 = scPenAsym m δ lam (p j) (1 / r j) (-1) := by
        have hfin : (1 : Fin 2) ≠ 0 := by decide
        funext q
        simp only [φ, upperPenalty, hinv, ite_eq_right hfin, m]
      simp only [hφ₀, hφ₁, upper_frame_form_zero, upper_frame_vertical_zero,
        Int.cast_zero, zero_mul, add_zero, div_one]
      exact ⟨h₀.1, h₁.1, h₀.2, h₁.2⟩

/-- (u:penlb), the value at zero (pl:1074): `λ_N → λ_∞`. -/
theorem upper_penalty_zero_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (_hA : Tendsto A atTop atTop) (_hn : ∀ j, 1 ≤ n j) (_hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (_hy : ∀ j, |(y j : ℝ)| ≤ n j) (_hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (_hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (_hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d) :
    Tendsto (fun j => upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
      (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y j
      : ℝ) / n j))) 0 0) atTop (𝓝 (match mode with
        | .symm M => M * lam
        | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d)) ∧
      ∀ j, upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y
        j : ℝ) / n j))) 0 0 = upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ)
        / n j)) (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n
        j) ((y j : ℝ) / n j))) 1 0 := by
  have hroot : Real.sqrt (lam ^ 2 + (0 : ℝ) ^ 2) = lam := by
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hlam.le]
  cases mode with
  | symm M =>
      refine ⟨?_, fun _ => rfl⟩
      simpa only [upperPenalty, scPenSym, hroot] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => M * lam) atTop (𝓝 (M * lam)))
  | asymm δ =>
      obtain ⟨_, hδ, hδd⟩ := hmode
      have hdpos : 0 < d := by linarith only [hδ, hδd]
      let t (j : ℕ) : ℝ := (y j : ℝ) / n j
      let Q (j : ℕ) := envelopeB μ ρ (A j * x j) (n j) (t j)
      let w (j : ℕ) := upperWidth μ ρ (A j * x j) (n j) (t j)
      let p (j : ℕ) := upperSecant μ ρ (A j * x j) (n j) (t j)
      let V := (μ.val (pt2 0 1) - δ) * lam
      have hval (i : Fin 2) (j : ℕ) :
          upperPenalty μ (.asymm δ) lam (p j) (w j / Q j) i 0 = V / (Q j / w j) := by
        simp only [upperPenalty, scPenAsym, hroot, mul_zero, sub_zero]
        change w j / Q j * V = V / (Q j / w j)
        rw [← one_div_div (Q j) (w j), one_div_mul_eq_div]
      constructor
      · change Tendsto (fun j => upperPenalty μ (.asymm δ) lam (p j) (w j / Q j) 0 0)
          atTop (𝓝 (V / d))
        simp_rw [hval]
        exact (tendsto_const_nhds (x := V)).div hd hdpos.ne'
      · intro j
        exact (hval 0 j).trans (hval 1 j).symm

end FPPCurvature
