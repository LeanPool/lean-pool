/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Rio's moment inequality for martingales

For `p ≥ 2` and a real martingale `M` in `L^p`,

`‖M_n‖_p² ≤ ‖M_0‖_p² + (p - 1) ∑_{i < n} ‖M_{i+1} - M_i‖_p²`.

This is a Marcinkiewicz–Zygmund type inequality in which the sum of the squares is outside the
norm. The martingale bound appears in Rio (2009). Pinelis (1994, Proposition 2.1 and
inequality (2.3)) gives the earlier curvature estimate underlying the factor `p - 1`.

## Main results

* `ProbabilityTheory.rpow_integral_abs_add_le`: the inequality for two functions `X`, `Y` with
  `∫ |X|^(p-2) X Y = 0`, on any measure space.
* `ProbabilityTheory.eLpNorm_add_sq_le`: the same inequality for `eLpNorm`.
* `ProbabilityTheory.eLpNorm_martingale_sq_le`: the inequality for martingales.

## Implementation notes

Put `φ(t) = ∫ |X + t Y|^p`. Then `φ'(0) = 0`, `φ` is convex, and Hölder's inequality bounds `φ''` by
`p (p - 1) φ^(1 - 2/p) ‖Y‖_p²`. As `φ` increases on `[0, 1]`, the derivative of `φ^(2/p)` at `t` is
at most `2 (p - 1) t ‖Y‖_p²`.

## References

* E. Rio, *Moment inequalities for sums of dependent random variables under projective
  conditions*, J. Theoret. Probab. 22 (2009), 146–163, doi:10.1007/s10959-008-0155-9.
* I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*,
  Ann. Probab. 22 (1994), 1679–1706, doi:10.1214/aop/1176988477.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### The function `|x|^(p-2) x` -/

/-- The derivative of `|x|^(p-2) x` is `(p - 1) |x|^(p-2)`. -/
private theorem hasDerivAt_abs_rpow_mul {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hasDerivAt_id' x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := ((hasDerivAt_neg x).rpow_const (p := p - 1) (Or.inl (neg_pos.2 hx).ne')).neg
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hx] with y hy
      have hy : 0 < -y := neg_pos.2 hy
      rw [Pi.neg_apply, abs_of_neg (neg_pos.1 hy), show p - 1 = p - 2 + 1 by ring,
        Real.rpow_add_one hy.ne']
      simp
    · rw [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring]
      ring
  · have h0 : (0 : ℝ) ^ (p - 2) = 0 := Real.zero_rpow (by linarith)
    rw [abs_zero, h0, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Tendsto (fun y : ℝ => |y| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_abs (G := ℝ)).rpow_const
        (p := p - 2) fun _ => Or.inr (by linarith)).tendsto 0
      rw [abs_zero, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    simp [mul_div_assoc, div_self (show y ≠ 0 from hy)]
  · have h := (hasDerivAt_id' x).rpow_const (p := p - 1) (Or.inl hx.ne')
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy : 0 < y := hy
      rw [abs_of_pos hy, show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hy.ne']
    · rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]
      ring

private theorem abs_rpow_mul_sq {p : ℝ} (hp : 2 ≤ p) {u : ℝ} (hu : 0 ≤ u) :
    u ^ (p - 2) * u ^ 2 = u ^ p := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_pow two_ne_zero, mul_zero, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]
    congr 1
    push_cast
    ring

/-! ### Two functions -/

section Two

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {p : ℝ}

private theorem integrable_dom (hp : 2 ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hY : MemLp Y (ENNReal.ofReal p) μ) (c : ℝ) :
    Integrable (fun ω => (|X ω| + c * |Y ω|) ^ p) μ := by
  have h : MemLp (fun ω => |X ω| + c * |Y ω|) (ENNReal.ofReal p) μ :=
    hX.abs.add (hY.abs.const_mul c)
  have := h.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  refine this.mono' ?_ ?_
  · exact (h.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
  · exact .of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact Real.abs_rpow_le_abs_rpow _ _

private theorem abs_add_mul_le {x y t t₀ : ℝ} (ht : t ∈ Metric.ball t₀ 1) :
    |x + t * y| ≤ |x| + (|t₀| + 1) * |y| := by
  have h1 : |t| ≤ |t₀| + 1 := by
    have := abs_sub_abs_le_abs_sub t t₀
    rw [Metric.mem_ball, Real.dist_eq] at ht
    linarith
  calc |x + t * y| ≤ |x| + |t| * |y| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ _ := by gcongr

private theorem aesm_add (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) (t : ℝ) :
    AEStronglyMeasurable (fun ω => X ω + t * Y ω) μ := hX.add (hY.const_mul t)

private theorem aesm_rpow {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (q : ℝ) :
    AEStronglyMeasurable (fun ω => |f ω| ^ q) μ :=
  ((continuous_abs.comp_aestronglyMeasurable hf).aemeasurable.pow_const q).aestronglyMeasurable

/-- First derivative of `t ↦ ∫ |X + t Y|^p`. -/
private theorem hasDerivAt_moment (hp : 2 ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hY : MemLp Y (ENNReal.ofReal p) μ) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ ω, |X ω + t * Y ω| ^ p ∂μ)
      (p * ∫ ω, |X ω + t₀ * Y ω| ^ (p - 2) * (X ω + t₀ * Y ω) * Y ω ∂μ) t₀ := by
  have mX := hX.aestronglyMeasurable
  have mY := hY.aestronglyMeasurable
  have hi : Integrable (fun ω => |X ω + t₀ * Y ω| ^ p) μ :=
    (integrable_dom hp hX hY (|t₀| + 1)).mono' (aesm_rpow (aesm_add mX mY t₀) p)
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_mul_le (Metric.mem_ball_self one_pos))
          (by linarith))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds t₀
    one_pos) (F := fun t ω => |X ω + t * Y ω| ^ p)
    (F' := fun t ω => p * (|X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω))
    (bound := fun ω => p * (|X ω| + (|t₀| + 2) * |Y ω|) ^ p)
    (.of_forall fun t => aesm_rpow (aesm_add mX mY t) p) hi
    ((((aesm_rpow (aesm_add mX mY t₀) (p - 2)).mul (aesm_add mX mY t₀)).mul mY).const_mul p)
    (.of_forall fun ω t ht => ?_) ((integrable_dom hp hX hY (|t₀| + 2)).const_mul p)
    (.of_forall fun ω t _ => ?_)
  · rw [← integral_const_mul]
    exact h.2
  · have h0 : 0 ≤ |X ω| + (|t₀| + 2) * |Y ω| := by positivity
    have h1 : |X ω + t * Y ω| ≤ |X ω| + (|t₀| + 2) * |Y ω| :=
      (abs_add_mul_le ht).trans (by gcongr; norm_num)
    have h2 : |Y ω| ≤ |X ω| + (|t₀| + 2) * |Y ω| := by
      nlinarith [abs_nonneg (X ω), abs_nonneg (Y ω), abs_nonneg t₀,
        mul_nonneg (abs_nonneg t₀) (abs_nonneg (Y ω))]
    have h3 : 0 ≤ p - 2 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p),
      abs_of_nonneg (by positivity : 0 ≤ |X ω + t * Y ω| ^ (p - 2)), ← abs_rpow_mul_sq hp h0, sq,
      ← mul_assoc (_ ^ (p - 2))]
    gcongr
  · have h1 : HasDerivAt (fun t => X ω + t * Y ω) (Y ω) t := by
      simpa using ((hasDerivAt_id' t).mul_const (Y ω)).const_add (X ω)
    refine ((hasDerivAt_abs_rpow (X ω + t * Y ω) (by linarith : 1 < p)).comp t h1).congr_deriv ?_
    ring

/-- Second derivative. -/
private theorem hasDerivAt_moment_deriv (hp : 2 ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hY : MemLp Y (ENNReal.ofReal p) μ) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ ω, |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω ∂μ)
      ((p - 1) * ∫ ω, |X ω + t₀ * Y ω| ^ (p - 2) * |Y ω| ^ 2 ∂μ) t₀ := by
  have mX := hX.aestronglyMeasurable
  have mY := hY.aestronglyMeasurable
  have h3 : 0 ≤ p - 2 := by linarith
  have hb : ∀ ω, ∀ t ∈ Metric.ball t₀ 1, |X ω + t * Y ω| ≤ |X ω| + (|t₀| + 2) * |Y ω| ∧
      |Y ω| ≤ |X ω| + (|t₀| + 2) * |Y ω| := fun ω t ht =>
    ⟨(abs_add_mul_le ht).trans (by gcongr; norm_num), by
      nlinarith [abs_nonneg (X ω), abs_nonneg (Y ω), abs_nonneg t₀,
        mul_nonneg (abs_nonneg t₀) (abs_nonneg (Y ω))]⟩
  have hm : ∀ t, AEStronglyMeasurable
      (fun ω => |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω) μ := fun t =>
    ((aesm_rpow (aesm_add mX mY t) (p - 2)).mul (aesm_add mX mY t)).mul mY
  have hi : Integrable (fun ω => |X ω + t₀ * Y ω| ^ (p - 2) * (X ω + t₀ * Y ω) * Y ω) μ := by
    refine (integrable_dom hp hX hY (|t₀| + 2)).mono' (hm t₀) (.of_forall fun ω => ?_)
    obtain ⟨h1, h2⟩ := hb ω t₀ (Metric.mem_ball_self one_pos)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ |X ω + t₀ * Y ω| ^ (p - 2)),
      ← abs_rpow_mul_sq hp (by positivity), sq, ← mul_assoc]
    gcongr
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (Metric.ball_mem_nhds t₀
    one_pos) (F := fun t ω => |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω)
    (F' := fun t ω => (p - 1) * (|X ω + t * Y ω| ^ (p - 2) * |Y ω| ^ 2))
    (bound := fun ω => (p - 1) * (|X ω| + (|t₀| + 2) * |Y ω|) ^ p)
    (.of_forall hm) hi
    (((aesm_rpow (aesm_add mX mY t₀) (p - 2)).mul
      ((continuous_abs.comp_aestronglyMeasurable mY).pow 2)).const_mul (p - 1))
    (.of_forall fun ω t ht => ?_) ((integrable_dom hp hX hY (|t₀| + 2)).const_mul (p - 1))
    (.of_forall fun ω t _ => ?_)
  · rw [← integral_const_mul]
    exact h.2
  · obtain ⟨h1, h2⟩ := hb ω t ht
    have h4 : 0 ≤ p - 1 := by linarith
    rw [Real.norm_of_nonneg (by positivity), ← abs_rpow_mul_sq hp (by positivity)]
    gcongr
  · have h1 : HasDerivAt (fun t => X ω + t * Y ω) (Y ω) t := by
      simpa using ((hasDerivAt_id' t).mul_const (Y ω)).const_add (X ω)
    refine (((hasDerivAt_abs_rpow_mul hp (X ω + t * Y ω)).comp t h1).mul_const
      (Y ω)).congr_deriv ?_
    rw [sq_abs]
    ring

/-- Hölder's inequality with exponents `p / (p - 2)` and `p / 2`. -/
private theorem integral_rpow_mul_sq_le (hp : 2 ≤ p) {V : Ω → ℝ}
    (hV : MemLp V (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal p) μ) :
    ∫ ω, |V ω| ^ (p - 2) * |Y ω| ^ 2 ∂μ ≤
      (∫ ω, |V ω| ^ p ∂μ) ^ (1 - 2 / p) * (∫ ω, |Y ω| ^ p ∂μ) ^ (2 / p) := by
  rcases hp.eq_or_lt with rfl | hp'
  · norm_num
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hc : (p / (p - 2)).HolderConjugate (p / 2) := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_div hp2).2 (by linarith), ?_⟩
    field_simp
    ring
  have mem : ∀ {g : Ω → ℝ} {q r : ℝ}, MemLp g (ENNReal.ofReal p) μ → 0 < q → 0 < r → q * r = p →
      MemLp (fun ω => |g ω| ^ q) (ENNReal.ofReal r) μ := fun {g q r} hg hq hr e => by
    refine (integrable_norm_rpow_iff (aesm_rpow hg.aestronglyMeasurable q) (by simpa using hr)
      ENNReal.ofReal_ne_top).1 ?_
    have := hg.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    refine this.congr (.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp0.le]
    rw [abs_of_nonneg (by positivity : 0 ≤ |g ω| ^ q), ← Real.rpow_mul (abs_nonneg _), e]
  have e1 : (p - 2) * (p / (p - 2)) = p := by field_simp
  have e2 : (2 : ℝ) * (p / 2) = p := by ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc (μ := μ) (f := fun ω => |V ω| ^ (p - 2))
    (g := fun ω => |Y ω| ^ (2 : ℝ)) (.of_forall fun ω => by positivity)
    (.of_forall fun ω => by positivity) (mem hV hp2 (by positivity) e1)
    (mem hY two_pos (by positivity) e2)
  have e3 : 1 / (p / (p - 2)) = 1 - 2 / p := by field_simp
  have e4 : 1 / (p / 2) = 2 / p := by field_simp
  simp only [← Real.rpow_mul (abs_nonneg _), e1, e2, e3, e4] at h
  simpa only [Real.rpow_two] using h

/-- **Rio's inequality for two functions.** If `p ≥ 2` and `∫ |X|^(p-2) X Y = 0`, then
`‖X + Y‖_p² ≤ ‖X‖_p² + (p - 1) ‖Y‖_p²`. -/
theorem rpow_integral_abs_add_le (hp : 2 ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hY : MemLp Y (ENNReal.ofReal p) μ) (h0 : ∫ ω, |X ω| ^ (p - 2) * X ω * Y ω ∂μ = 0) :
    (∫ ω, |X ω + Y ω| ^ p ∂μ) ^ (2 / p) ≤
      (∫ ω, |X ω| ^ p ∂μ) ^ (2 / p) + (p - 1) * (∫ ω, |Y ω| ^ p ∂μ) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  set φ : ℝ → ℝ := fun t => ∫ ω, |X ω + t * Y ω| ^ p ∂μ with hφ
  set ψ : ℝ → ℝ := fun t => ∫ ω, |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω ∂μ with hψ
  set B := (∫ ω, |Y ω| ^ p ∂μ) ^ (2 / p) with hB
  have hB0 : 0 ≤ B := by positivity
  have dφ : ∀ t, HasDerivAt φ (p * ψ t) t := hasDerivAt_moment hp hX hY
  have dψ := hasDerivAt_moment_deriv hp hX hY
  have φ0 : ∀ t, 0 ≤ φ t := fun t => integral_nonneg fun ω => by positivity
  have hψ0 : ψ 0 = 0 := by simpa [hψ] using h0
  have ψmono : Monotone ψ := monotone_of_hasDerivAt_nonneg dψ fun t =>
    mul_nonneg (by linarith) (integral_nonneg fun ω => by positivity)
  have ψnn : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht => hψ0 ▸ ψmono ht
  have φmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (dφ t).continuousAt.continuousWithinAt) (fun t _ => (dφ t).hasDerivWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    exact mul_nonneg hp0.le (ψnn t (le_of_lt ht))
  have he : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp
  -- the first derivative
  have hψle : ∀ t, 0 ≤ t → ψ t ≤ (p - 1) * B * t * φ t ^ (1 - 2 / p) := fun t ht => by
    have h1 := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f := ψ)
      (C := (p - 1) * (φ t ^ (1 - 2 / p) * B))
      (fun s _ => (dψ s).continuousAt.continuousWithinAt)
      (fun s _ => (dψ s).differentiableAt.differentiableWithinAt) (fun s hs => by
        rw [interior_Icc] at hs
        rw [(dψ s).deriv]
        have hV : MemLp (fun ω => X ω + s * Y ω) (ENNReal.ofReal p) μ := hX.add (hY.const_mul s)
        refine mul_le_mul_of_nonneg_left ((integral_rpow_mul_sq_le hp hV hY).trans ?_)
          (by linarith)
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (φ0 s)
          (φmono hs.1.le (hs.1.le.trans hs.2.le) hs.2.le) he) hB0)
      0 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
    rw [hψ0, sub_zero, sub_zero] at h1
    exact h1.trans_eq (by ring)
  -- the power `2 / p`, away from zero
  have key : ∀ ε : ℝ, 0 < ε → (φ 1 + ε) ^ (2 / p) ≤ (φ 0 + ε) ^ (2 / p) + (p - 1) * B :=
      fun ε hε => by
    have hpos : ∀ t, 0 < φ t + ε := fun t => add_pos_of_nonneg_of_pos (φ0 t) hε
    have dχ : ∀ t, HasDerivAt (fun t => (φ t + ε) ^ (2 / p) - (p - 1) * B * t ^ 2)
        (p * ψ t * (2 / p) * (φ t + ε) ^ (2 / p - 1) - (p - 1) * B * (2 * t)) t := fun t => by
      have h1 := ((dφ t).add_const ε).rpow_const (p := 2 / p) (Or.inl (hpos t).ne')
      have h2 := (hasDerivAt_pow 2 t).const_mul ((p - 1) * B)
      exact (h1.fun_sub h2).congr_deriv (by simp)
    have h1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun t _ => (dχ t).continuousAt.continuousWithinAt) (fun t _ => (dχ t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have h2 := hψle t ht.1.le
        have h3 : φ t ^ (1 - 2 / p) * (φ t + ε) ^ (2 / p - 1) ≤ 1 := by
          calc _ ≤ (φ t + ε) ^ (1 - 2 / p) * (φ t + ε) ^ (2 / p - 1) := by
                have := φ0 t
                gcongr
                linarith
            _ = 1 := by
                rw [← Real.rpow_add (hpos t)]
                simp
        have h4 : 0 ≤ (φ t + ε) ^ (2 / p - 1) := (Real.rpow_pos_of_pos (hpos t) _).le
        have h5 : 0 ≤ (p - 1) * B * t := mul_nonneg (mul_nonneg (by linarith) hB0) ht.1.le
        have e : p * ψ t * (2 / p) = 2 * ψ t := by field_simp
        rw [e]
        have h6 := mul_le_mul_of_nonneg_right h2 h4
        have h7 := mul_le_mul_of_nonneg_left h3 h5
        nlinarith)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h1
    linarith
  have hlim : ∀ t, Tendsto (fun ε : ℝ => (φ t + ε) ^ (2 / p)) (𝓝[>] 0) (𝓝 (φ t ^ (2 / p))) :=
    fun t => by
      have hc : Continuous fun ε : ℝ => (φ t + ε) ^ (2 / p) :=
        (continuous_const.add continuous_id).rpow_const fun _ => Or.inr (by positivity)
      have := hc.tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto (hlim 1) ((hlim 0).add_const ((p - 1) * B))
    (eventually_of_mem self_mem_nhdsWithin key)
  simpa [hφ] using h

/-- Rio's inequality for two functions, for `eLpNorm`. -/
theorem eLpNorm_add_sq_le (hp : 2 ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hY : MemLp Y (ENNReal.ofReal p) μ) (h0 : ∫ ω, |X ω| ^ (p - 2) * X ω * Y ω ∂μ = 0) :
    eLpNorm (X + Y) (ENNReal.ofReal p) μ ^ 2 ≤ eLpNorm X (ENNReal.ofReal p) μ ^ 2 +
      ENNReal.ofReal (p - 1) * eLpNorm Y (ENNReal.ofReal p) μ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have e : ∀ {g : Ω → ℝ}, MemLp g (ENNReal.ofReal p) μ → eLpNorm g (ENNReal.ofReal p) μ ^ 2 =
      ENNReal.ofReal ((∫ ω, |g ω| ^ p ∂μ) ^ (2 / p)) := fun {g} hg => by
    have hn : 0 ≤ ∫ ω, |g ω| ^ p ∂μ := integral_nonneg fun ω => by positivity
    rw [hg.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_pow (by positivity)]
    simp only [Real.norm_eq_abs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    congr 2
    push_cast
    field_simp
  rw [e (hX.add hY), e hX, e hY, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by positivity))]
  exact ENNReal.ofReal_le_ofReal (rpow_integral_abs_add_le hp hX hY h0)

end Two

/-! ### Martingales -/

/-- **Rio's inequality.** For `p ≥ 2` and a real martingale `M` in `L^p`,
`‖M_n‖_p² ≤ ‖M_0‖_p² + (p - 1) ∑_{i < n} ‖M_{i+1} - M_i‖_p²`. -/
theorem eLpNorm_martingale_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {p : ℝ} (hp : 2 ≤ p) (hLp : ∀ n, MemLp (M n) (ENNReal.ofReal p) μ) (n : ℕ) :
    eLpNorm (M n) (ENNReal.ofReal p) μ ^ 2 ≤ eLpNorm (M 0) (ENNReal.ofReal p) μ ^ 2 +
      ENNReal.ofReal (p - 1) *
        ∑ i ∈ Finset.range n, eLpNorm (M (i + 1) - M i) (ENNReal.ofReal p) μ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : MemLp (M (n + 1) - M n) (ENNReal.ofReal p) μ := (hLp (n + 1)).sub (hLp n)
    have hG : StronglyMeasurable[ℱ n] fun ω => |M n ω| ^ (p - 2) * M n ω :=
      (((continuous_abs.comp_stronglyMeasurable (hM.stronglyAdapted n)).measurable.pow_const
        (p - 2)).mul (hM.stronglyAdapted n).measurable).stronglyMeasurable
    have hi : Integrable (fun ω => |M n ω| ^ (p - 2) * M n ω * (M (n + 1) - M n) ω) μ := by
      refine (integrable_dom hp (hLp n) hD 1).mono'
        ((hG.mono (ℱ.le n)).aestronglyMeasurable.mul hD.aestronglyMeasurable)
        (.of_forall fun ω => ?_)
      have h1 : |M n ω| ≤ |M n ω| + 1 * |(M (n + 1) - M n) ω| :=
        le_add_of_nonneg_right (by positivity)
      have h2 : |(M (n + 1) - M n) ω| ≤ |M n ω| + 1 * |(M (n + 1) - M n) ω| := by
        rw [one_mul]
        exact le_add_of_nonneg_left (abs_nonneg _)
      have h3 : 0 ≤ p - 2 := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ |M n ω| ^ (p - 2)),
        ← abs_rpow_mul_sq hp (by positivity), sq, ← mul_assoc]
      gcongr
    have h0 : ∫ ω, |M n ω| ^ (p - 2) * M n ω * (M (n + 1) - M n) ω ∂μ = 0 := by
      have hDi := (hM.integrable (n + 1)).sub (hM.integrable n)
      have h1 := condExp_mul_of_stronglyMeasurable_left hG hi hDi
      have h2 : μ[M (n + 1) - M n | ℱ n] =ᵐ[μ] 0 := by
        filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
          hM.condExp_ae_eq n.le_succ, hM.condExp_ae_eq (le_refl n)] with ω a b c
        rw [a, Pi.sub_apply, b, c, sub_self, Pi.zero_apply]
      have h3 : μ[fun ω => |M n ω| ^ (p - 2) * M n ω * (M (n + 1) - M n) ω | ℱ n] =ᵐ[μ] 0 := by
        filter_upwards [h1, h2] with ω a b
        exact a.trans (by simp [b])
      exact (integral_condExp (ℱ.le n)).symm.trans ((integral_congr_ae h3).trans (by simp))
    have h := eLpNorm_add_sq_le hp (hLp n) hD h0
    rw [add_sub_cancel] at h
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    exact h.trans (by gcongr)

end ProbabilityTheory
