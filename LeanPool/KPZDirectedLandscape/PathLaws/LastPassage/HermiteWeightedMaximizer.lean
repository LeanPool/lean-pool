/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteRealSimpleRoots
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! The critical equation for a Gaussian-weighted Hermite maximum. -/

@[expose] public section

open Polynomial

namespace PathLaws

 /-- The weighted square is positive somewhere, by the monic Hermite normalization
`physicistsHermite_eq_scaled` and `Polynomial.hermite_monic`. -/
theorem physicistsHermite_weighted_exists_pos (k : ℕ) :
    ∃ x : ℝ, 0 < physicistsHermite k x ^ 2 * Real.exp (-x ^ 2) := by
  -- A monic polynomial cannot vanish at every real point.
  let p : Polynomial ℝ := (hermite k).map (algebraMap ℤ ℝ)
  have hp : p ≠ 0 := ((hermite_monic k).map (algebraMap ℤ ℝ)).ne_zero
  have hex : ∃ y : ℝ, p.eval y ≠ 0 := by
    by_contra h
    push Not at h
    apply hp
    apply Polynomial.funext
    intro y
    simpa using h y
  obtain ⟨y, hy⟩ := hex
  -- Rescale the nonzero value to the actual physicists’ normalization.
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hv : physicistsHermite k (y / Real.sqrt 2) ≠ 0 := by
    rw [physicistsHermite_eq_scaled]
    apply mul_ne_zero (pow_ne_zero _ hs)
    have he : Real.sqrt 2 * (y / Real.sqrt 2) = y := by field_simp
    rw [he, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hy
  exact ⟨y / Real.sqrt 2, mul_pos (sq_pos_of_ne_zero hv) (Real.exp_pos _)⟩

 /-- The Gaussian-weighted square tends to zero at positive infinity, using
`Polynomial.tendsto_div_exp_atTop` and the normalization of the physicists’ polynomial. -/
theorem physicistsHermite_weighted_tendsto_atTop (k : ℕ) :
    Filter.Tendsto (fun x : ℝ => physicistsHermite k x ^ 2 * Real.exp (-x ^ 2))
      Filter.atTop (nhds 0) := by
  -- The square is a polynomial, and its quotient by the exponential decays.
  let p : Polynomial ℝ := C ((Real.sqrt 2) ^ k) *
    (((hermite k).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt 2) * X))
  have hp (x : ℝ) : p.eval x = physicistsHermite k x :=
    (physicists_hermite_polynomial_roots k).1 x
  have ht := (p ^ 2).tendsto_div_exp_atTop
  apply squeeze_zero' (Filter.Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))) _ ht
  -- For x ≥ 1 the Gaussian is bounded by exp(-x).
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hsq : x ≤ x ^ 2 := by nlinarith
  have he : Real.exp (-x ^ 2) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  simpa only [Polynomial.eval_pow, hp, Real.exp_neg, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left he (sq_nonneg (physicistsHermite k x))

/-- The squared physicists’ Hermite polynomial is even, by the coefficient
parity theorem `Polynomial.coeff_hermite_of_odd_add` and the accepted normalization. -/
theorem physicistsHermite_sq_neg (n : ℕ) (x : ℝ) :
    physicistsHermite n (-x) ^ 2 = physicistsHermite n x ^ 2 := by
  -- Coefficients of the wrong parity vanish, so evaluation has the expected sign.
  have he (y : ℝ) : aeval (-y) (hermite n) = (-1 : ℝ)^n * aeval y (hermite n) := by
    rw [aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum_def,
      Polynomial.sum_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hc : (hermite n).coeff i ≠ 0 := mem_support_iff.mp hi
    have hn : ¬ Odd (n + i) := fun h => hc (coeff_hermite_of_odd_add h)
    have hp : (-1 : ℝ)^i = (-1 : ℝ)^n := by
      rcases Nat.even_or_odd n with hne | hno <;>
        rcases Nat.even_or_odd i with hie | hio
      · rw [hie.neg_one_pow, hne.neg_one_pow]
      · exfalso; exact hn (hne.add_odd hio)
      · exfalso; exact hn (hno.add_even hie)
      · rw [hio.neg_one_pow, hno.neg_one_pow]
    rw [neg_pow, hp]
    ring
  -- Scaling preserves parity, and squaring removes the sign.
  rw [PathLaws.physicistsHermite_eq_scaled, PathLaws.physicistsHermite_eq_scaled]
  rw [show Real.sqrt 2 * -x = -(Real.sqrt 2 * x) by ring, he]
  rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow]

/-- At a positive global maximum of the Gaussian-weighted square, the
physicists’ Hermite polynomial obeys the critical equation in Krasikov (4). -/
theorem physicistsHermite_weighted_critical (k : ℕ) (ω : ℝ)
    (hmax : ∀ x : ℝ, physicistsHermite k x ^ 2 * Real.exp (-x ^ 2) ≤
      physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2))
    (hpos : 0 < physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2)) :
    deriv (physicistsHermite k) ω = ω * physicistsHermite k ω := by
  -- The accepted normalization makes the actual Hermite function differentiable.
  have hp : HasDerivAt (physicistsHermite k) (deriv (physicistsHermite k) ω) ω := by
    have h := ((hermite k).hasDerivAt_aeval (Real.sqrt 2 * ω)).comp ω
      ((hasDerivAt_id ω).const_mul (Real.sqrt 2))
    have h' := h.const_mul ((Real.sqrt 2)^k)
    have hf : physicistsHermite k = fun y => (Real.sqrt 2)^k *
        aeval (Real.sqrt 2 * y) (hermite k) := by
      funext y
      exact physicistsHermite_eq_scaled k y
    rw [hf]
    exact h'.differentiableAt.hasDerivAt
  -- Differentiate the square and Gaussian factor at the maximum.
  have hd := (hp.pow 2).mul (((hasDerivAt_id ω).pow 2).neg.exp)
  have hm : IsLocalMax (fun x : ℝ => physicistsHermite k x ^ 2 *
      Real.exp (-x ^ 2)) ω := by
    filter_upwards with x
    exact hmax x
  change HasDerivAt (fun x : ℝ => physicistsHermite k x ^ 2 * Real.exp (-x ^ 2)) _ ω at hd
  have hz := hm.deriv_eq_zero
  rw [hd.deriv] at hz
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.neg_apply, id_eq, mul_one] at
    hz
  -- Positivity rules out a zero Hermite value, so both factors cancel.
  have hn : physicistsHermite k ω ≠ 0 := by
    intro h
    simp [h] at hpos
  have he : Real.exp (-ω ^ 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hcancel : physicistsHermite k ω * Real.exp (-ω ^ 2) *
      (2 * (deriv (physicistsHermite k) ω - ω * physicistsHermite k ω)) = 0 := by
    nlinarith only [hz]
  rcases mul_eq_zero.mp hcancel with h | h
  · exact False.elim ((mul_ne_zero hn he) h)
  · linarith

/-- The Gaussian-weighted physicists’ Hermite square has a positive global
maximum at a nonnegative point, satisfying Krasikov (4). -/
theorem physicistsHermite_weighted_exists_maximizer (k : ℕ) :
    ∃ ω : ℝ, 0 ≤ ω ∧
      0 < physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2) ∧
      (∀ x : ℝ, physicistsHermite k x ^ 2 * Real.exp (-x ^ 2) ≤
        physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2)) ∧
      deriv (physicistsHermite k) ω = ω * physicistsHermite k ω := by
  let f : ℝ → ℝ := fun x => physicistsHermite k x ^ 2 * Real.exp (-x ^ 2)
  -- Parity moves a positive witness to the nonnegative half-line.
  have heven (x : ℝ) : f (-x) = f x := by
    simp only [f, physicistsHermite_sq_neg, neg_sq]
  have habs (x : ℝ) : f |x| = f x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven]
  obtain ⟨y, hy⟩ := physicistsHermite_weighted_exists_pos k
  have hypos : 0 < f |y| := by simpa only [habs, f] using hy
  -- Decay encloses every value at least as large as the witness in a compact interval.
  have ht : Filter.Tendsto f Filter.atTop (nhds 0) :=
    physicistsHermite_weighted_tendsto_atTop k
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (ht.eventually (eventually_lt_nhds hypos))
  let B := max |y| R
  have hyB : |y| ≤ B := le_max_left _ _
  have hf : Continuous f := by
    have hc : Continuous (physicistsHermite k) := by
      have heq : physicistsHermite k = fun x => (Real.sqrt 2)^k *
          aeval (Real.sqrt 2 * x) (hermite k) := by
        funext x
        exact physicistsHermite_eq_scaled k x
      rw [heq]
      exact continuous_const.mul (((hermite k).continuous_aeval).comp
        (continuous_const.mul continuous_id))
    exact (hc.pow 2).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)
  obtain ⟨ω, hω, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨|y|, abs_nonneg y, hyB⟩ hf.continuousOn
  have hpos : 0 < f ω := lt_of_lt_of_le hypos (hmax ⟨abs_nonneg y, hyB⟩)
  have hglobal (x : ℝ) : f x ≤ f ω := by
    rw [← habs x]
    by_cases hx : |x| ≤ B
    · exact hmax ⟨abs_nonneg x, hx⟩
    · have hxR : R ≤ |x| := le_trans (le_max_right _ _) (le_of_not_ge hx)
      exact le_trans (le_of_lt (hR |x| hxR)) (hmax ⟨abs_nonneg y, hyB⟩)
  -- The global extremum and its positive value give the critical equation.
  refine ⟨ω, hω.1, hpos, hglobal, ?_⟩
  exact physicistsHermite_weighted_critical k ω hglobal hpos

end PathLaws
