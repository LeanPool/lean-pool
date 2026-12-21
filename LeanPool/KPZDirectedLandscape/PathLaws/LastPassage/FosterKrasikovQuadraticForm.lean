/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel

/-! # Foster krasikov quadratic form -/

@[expose] public section

namespace PathLaws

/-- The quadratic form in Foster–Krasikov (3) and (4), after substituting
its differential equation and writing `y = 2 * k - x²`. -/
theorem fosterKrasikov_quadratic_form (k x u v : ℝ) (hy : 2 * k - x ^ 2 ≠ 0) :
    3 * (2 * x * v - 2 * k * u) ^ 2 -
      4 * v * ((2 - 2 * k + 4 * x ^ 2) * v - 4 * k * x * u) +
      u * (4 * x * (3 - 2 * k + 2 * x ^ 2) * v +
        2 * k * (2 * k - 4 - 4 * x ^ 2) * u) + 6 * v ^ 2 / (2 * k - x ^ 2) =
    8 * k * (2 * k - x ^ 2 - 1) * u ^ 2 -
      4 * x * (2 * (2 * k - x ^ 2) - 3) * v * u +
      2 * (2 * (2 * k - x ^ 2) ^ 2 - 4 * (2 * k - x ^ 2) + 3) /
        (2 * k - x ^ 2) * v ^ 2 := by
  -- Substitute the ODE expressions for the second through fourth derivatives.
  field_simp
  ring
/-- The square completion in the proof of Foster–Krasikov Theorem 1. -/
theorem fosterKrasikov_square_completion (k x y u v : ℝ)
    (hy : y = 2 * k - x ^ 2) (hy0 : y ≠ 0)
    (hq : 2 * y ^ 2 - 4 * y + 3 ≠ 0) :
    8 * k * (y - 1) * u ^ 2 - 4 * x * (2 * y - 3) * v * u +
      2 * (2 * y ^ 2 - 4 * y + 3) / y * v ^ 2 =
    2 * (x * y * (2 * y - 3) * u - (2 * y ^ 2 - 4 * y + 3) * v) ^ 2 /
      (y * (2 * y ^ 2 - 4 * y + 3)) +
      2 * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k) /
        (2 * y ^ 2 - 4 * y + 3) * u ^ 2 := by
  -- Clear the two denominators and use the relation defining y.
  have hq' : y * (y * 2 - 4) + 3 ≠ 0 := by
    convert hq using 1; ring
  field_simp [hy0, hq']
  rw [hy]
  ring

/-- The polynomial `g` in Foster–Krasikov Lemma 3 is positive in the
oscillatory domain, by displacement from `y = 3/2`. -/
theorem fosterKrasikov_g_pos (k y : ℝ) (hk : 0 ≤ k) (hy : 3 / 2 < y) :
    0 < 4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k := by
  -- The quartic is a square and the displaced k term is strictly positive.
  have ht : 0 ≤ k * (10 * y - 15) := mul_nonneg hk (by linarith)
  have hypos : 0 < y := by linarith
  have hsq : 0 < y ^ 2 * (2 * y - 3) ^ 2 :=
    mul_pos (sq_pos_of_pos hypos) (sq_pos_of_pos (by linarith))
  nlinarith


open Polynomial

/-- The normalized Hermite polynomial satisfies the differential equation used
in Foster–Krasikov (4). The derivative is taken in the physicists' variable. -/
theorem physicistsHermite_ode (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (physicistsHermite n))
      (2 * x * deriv (physicistsHermite n) x - 2 * n * physicistsHermite n x) x := by
  -- Differentiate the scaled probabilists' polynomial once.
  have hp (z : ℝ) : HasDerivAt (physicistsHermite n)
      ((Real.sqrt 2)^n * Real.sqrt 2 * aeval (Real.sqrt 2 * z) (hermite n).derivative) z := by
    have h := ((hermite n).hasDerivAt_aeval (Real.sqrt 2 * z)).comp z
      ((hasDerivAt_id z).const_mul (Real.sqrt 2))
    have h' := h.const_mul ((Real.sqrt 2)^n)
    convert h' using 1
    · funext y; exact physicistsHermite_eq_scaled n y
    · ring
  have heq : deriv (physicistsHermite n) = fun z =>
      (Real.sqrt 2)^n * Real.sqrt 2 * aeval (Real.sqrt 2 * z) (hermite n).derivative := by
    funext z
    exact (hp z).deriv
  -- Differentiate again and apply the Hermite recurrence.
  rw [heq, physicistsHermite_eq_scaled]
  have h := ((hermite n).derivative.hasDerivAt_aeval (Real.sqrt 2 * x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt 2))
  have h' := h.const_mul ((Real.sqrt 2)^n * Real.sqrt 2)
  convert h' using 1
  · rfl
  · have hh : (hermite n).derivative.derivative =
        X * (hermite n).derivative - C (n : ℤ) * hermite n := by
      cases n with
      | zero => simp [hermite_zero]
      | succ n =>
        rw [derivative_hermite_succ, derivative_mul, derivative_C, zero_mul, zero_add,
          hermite_succ]
        push_cast
        ring
    rw [hh]
    simp only [map_sub, map_mul, aeval_X, map_natCast]
    -- The two factors of sqrt 2 give the physicists' coefficients.
    have hs : (Real.sqrt 2)^2 = 2 := by norm_num
    simp only [mul_one]
    ring_nf
    have hs3 : (Real.sqrt 2)^3 = Real.sqrt 2 * 2 := by
      calc
        (Real.sqrt 2)^3 = Real.sqrt 2 * (Real.sqrt 2)^2 := by ring
        _ = Real.sqrt 2 * 2 := by rw [hs]
    rw [hs, hs3]
    ring


private theorem physicistsHermite_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (physicistsHermite n) (deriv (physicistsHermite n) x) x := by
  -- The scaled polynomial is differentiable at every point.
  have h := ((hermite n).hasDerivAt_aeval (Real.sqrt 2 * x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt 2))
  have h' := h.const_mul ((Real.sqrt 2)^n)
  have hf : physicistsHermite n = fun y => (Real.sqrt 2)^n *
      aeval (Real.sqrt 2 * y) (hermite n) := by
    funext y
    exact physicistsHermite_eq_scaled n y
  rw [hf]
  exact h'.differentiableAt.hasDerivAt

/-- The third derivative in Foster–Krasikov (4), obtained by differentiating
its Hermite differential equation. -/
theorem physicistsHermite_third (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => deriv (deriv (physicistsHermite n)) z)
      ((2 - 2 * n + 4 * x ^ 2) * deriv (physicistsHermite n) x -
        4 * n * x * physicistsHermite n x) x := by
  -- Rewrite the second derivative using the ODE, then apply the product rule.
  have heq : deriv (deriv (physicistsHermite n)) = fun z =>
      2 * z * deriv (physicistsHermite n) z - 2 * n * physicistsHermite n z := by
    funext z
    exact (physicistsHermite_ode n z).deriv
  rw [heq]
  have h := (((hasDerivAt_id x).const_mul 2).mul (physicistsHermite_ode n x)).sub
    ((physicistsHermite_hasDerivAt n x).const_mul (2 * (n : ℝ)))
  convert h using 1
  · rfl
  · dsimp; ring


/-- The fourth derivative obtained from the Hermite ODE in Foster–Krasikov (4).
The coefficient of the first derivative contains `2 * x²`; differentiating
also supplies the factor `x` in the third derivative's last term. -/
theorem physicistsHermite_fourth (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => deriv (deriv (deriv (physicistsHermite n))) z)
      (4 * x * (3 - 2 * n + 2 * x ^ 2) * deriv (physicistsHermite n) x +
        2 * n * (2 * n - 4 - 4 * x ^ 2) * physicistsHermite n x) x := by
  -- Differentiate the third derivative and substitute the ODE once more.
  have heq : deriv (deriv (deriv (physicistsHermite n))) = fun z =>
      (2 - 2 * n + 4 * z ^ 2) * deriv (physicistsHermite n) z -
        4 * n * z * physicistsHermite n z := by
    funext z
    exact (physicistsHermite_third n z).deriv
  rw [heq]
  have hc : HasDerivAt (fun z : ℝ => 2 - 2 * n + 4 * z ^ 2) (8 * x) x := by
    convert ((hasDerivAt_id x).pow 2 |>.const_mul 4).const_add (2 - 2 * (n : ℝ)) using 1
    · rfl
    · dsimp; ring
  have hd := ((hasDerivAt_id x).const_mul (4 * (n : ℝ))).mul
    (physicistsHermite_hasDerivAt n x)
  have h := (hc.mul (physicistsHermite_ode n x)).sub hd
  convert h using 1
  · rfl
  · dsimp; ring

/-- The derivative of the expanded quadratic form in Foster–Krasikov (4).
The coefficients agree with the printed derivative; the preceding printed third
derivative misses a factor `x`, and the fourth derivative needs `x²`. -/
theorem fosterKrasikov_expanded_hasDerivAt (n : ℕ) (x : ℝ) (hy : 2 * (n : ℝ) - x ^ 2 ≠ 0) :
    HasDerivAt (fun z : ℝ =>
      8 * n * (2 * n - z ^ 2 - 1) * physicistsHermite n z ^ 2 -
      4 * z * (2 * (2 * n - z ^ 2) - 3) * deriv (physicistsHermite n) z * physicistsHermite n z +
      2 * (2 * (2 * n - z ^ 2) ^ 2 - 4 * (2 * n - z ^ 2) + 3) /
        (2 * n - z ^ 2) * deriv (physicistsHermite n) z ^ 2)
      (8 * x * n * (2 * (2 * n - x ^ 2) - 5) * physicistsHermite n x ^ 2 -
       4 * x ^ 2 * (4 * (2 * n - x ^ 2) ^ 2 - 12 * (2 * n - x ^ 2) + 3) /
         (2 * n - x ^ 2) * deriv (physicistsHermite n) x * physicistsHermite n x +
       4 * x * (2 * (2 * n - x ^ 2) ^ 3 - 7 * (2 * n - x ^ 2) ^ 2 +
          6 * (2 * n - x ^ 2) + 3) / (2 * n - x ^ 2) ^ 2 *
          deriv (physicistsHermite n) x ^ 2) x := by
  -- Differentiate y, u, and v using the Hermite ODE.
  have hu := physicistsHermite_hasDerivAt n x
  have hv := physicistsHermite_ode n x
  have hx := hasDerivAt_id x
  have hY := (hasDerivAt_const x (2 * (n : ℝ))).sub (hx.pow 2)
  have hA := (((hY.sub_const 1).const_mul (8 * (n : ℝ))).mul (hu.pow 2))
  have hB := ((((hx.const_mul 4).mul ((hY.const_mul 2).sub_const 3)).mul hv).mul hu)
  have hC := (((((hY.pow 2).const_mul 2).sub (hY.const_mul 4)).add_const 3).const_mul 2).div hY hy
  have h := (hA.sub hB).add (hC.mul (hv.pow 2))
  -- Clear the y denominators, then substitute the defining relation for y.
  convert h using 1
  · rfl
  · dsimp
    generalize he : 2 * (n : ℝ) - x ^ 2 = y at *
    field_simp [hy]
    field_simp [hy]
    rw [← he]
    ring

/-- The derivative of `U₄(Hₙ) + 6(Hₙ')²/(2n-x²)` in Foster–Krasikov (3)–(4),
obtained by transferring the derivative of its expanded quadratic form. -/
theorem fosterKrasikov_V_hasDerivAt (n : ℕ) (x : ℝ) (hy : 2 * (n : ℝ) - x ^ 2 ≠ 0) :
    HasDerivAt (fun z : ℝ =>
      3 * (deriv (deriv (physicistsHermite n)) z) ^ 2 -
      4 * deriv (physicistsHermite n) z *
        deriv (deriv (deriv (physicistsHermite n))) z +
      physicistsHermite n z * deriv (deriv (deriv (deriv (physicistsHermite n)))) z +
      6 * deriv (physicistsHermite n) z ^ 2 / (2 * n - z ^ 2))
      (8 * x * n * (2 * (2 * n - x ^ 2) - 5) * physicistsHermite n x ^ 2 -
       4 * x ^ 2 * (4 * (2 * n - x ^ 2) ^ 2 - 12 * (2 * n - x ^ 2) + 3) /
         (2 * n - x ^ 2) * deriv (physicistsHermite n) x * physicistsHermite n x +
       4 * x * (2 * (2 * n - x ^ 2) ^ 3 - 7 * (2 * n - x ^ 2) ^ 2 +
          6 * (2 * n - x ^ 2) + 3) / (2 * n - x ^ 2) ^ 2 *
          deriv (physicistsHermite n) x ^ 2) x := by
  -- The denominator remains nonzero in a neighborhood of x.
  have hn : ∀ᶠ z in nhds x, 2 * (n : ℝ) - z ^ 2 ≠ 0 :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).eventually_ne hy
  apply (fosterKrasikov_expanded_hasDerivAt n x hy).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  -- Substitute the ODE and its two derivatives into the checked identity.
  rw [(physicistsHermite_ode n z).deriv, (physicistsHermite_third n z).deriv,
    (physicistsHermite_fourth n z).deriv]
  exact (fosterKrasikov_quadratic_form n z (physicistsHermite n z)
    (deriv (physicistsHermite n) z) hz)

end PathLaws
