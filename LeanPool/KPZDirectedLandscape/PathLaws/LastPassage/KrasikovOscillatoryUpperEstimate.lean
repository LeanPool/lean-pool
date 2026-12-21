/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Krasikov oscillatory upper estimate -/

@[expose] public section

namespace PathLaws

/-- Krasikov's substitution before Lemma 4 satisfies the displayed relation
between the sixth power of the parameter and the polynomial degree. -/
theorem krasikov_sixth_power_relation {k : ℝ} (hk : 0 ≤ k) :
    let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
    k = (27 * m ^ 12 - 1) / (54 * m ^ 6) := by
  dsimp only
  -- The sixth power recovers the positive expression under the root.
  have hr : 0 ≤ k + Real.sqrt (k ^ 2 + 1 / 27) := by positivity
  have hp : ((k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)) ^ 6 =
      k + Real.sqrt (k ^ 2 + 1 / 27) := by
    convert Real.rpow_inv_natCast_pow hr (show (6 : ℕ) ≠ 0 by norm_num) using 1
    norm_num
  have hs : (Real.sqrt (k ^ 2 + 1 / 27)) ^ 2 = k ^ 2 + 1 / 27 := by
    rw [Real.sq_sqrt (by positivity)]
  have hm : 0 < (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ) := by
    apply Real.rpow_pos_of_pos
    have : 0 < Real.sqrt (k ^ 2 + 1 / 27) := Real.sqrt_pos.2 (by positivity)
    linarith
  -- Squaring the square root gives the quadratic equation in m⁶.
  have hq : 27 * (((k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)) ^ 6) ^ 2 -
      54 * k * ((k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)) ^ 6 - 1 = 0 := by
    rw [hp]
    nlinarith [hs]
  apply (eq_div_iff (by positivity : (54 : ℝ) *
    ((k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)) ^ 6 ≠ 0)).2
  nlinarith [hq, pow_mul ((k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)) 6 2]

/-- The cube-root comparison used in Krasikov, Lemma 5, for the parameter
defined immediately before Lemma 4. -/
theorem krasikov_cube_root_lt_parameter_sq {k : ℝ} (hk : 0 ≤ k) :
    (2 * k) ^ (1 / 3 : ℝ) <
      ((k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)) ^ 2 := by
  -- The source's sixth root has sixth power k + sqrt(k² + 1/27).
  let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
  let c := (2 * k) ^ (1 / 3 : ℝ)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hm6 : m ^ 6 = k + Real.sqrt (k ^ 2 + 1 / 27) := by
    dsimp [m]
    convert Real.rpow_inv_natCast_pow (show 0 ≤ k + Real.sqrt (k ^ 2 + 1 / 27) by positivity)
      (show (6 : ℕ) ≠ 0 by norm_num) using 1
    norm_num
  have hc3 : c ^ 3 = 2 * k := by
    dsimp [c]
    convert Real.rpow_inv_natCast_pow (show 0 ≤ 2 * k by positivity)
      (show (3 : ℕ) ≠ 0 by norm_num) using 1
    norm_num
  -- Compare cubes after observing that the square root exceeds k.
  have hs0 : 0 ≤ Real.sqrt (k ^ 2 + 1 / 27) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (k ^ 2 + 1 / 27)) ^ 2 = k ^ 2 + 1 / 27 :=
    Real.sq_sqrt (by positivity)
  have hs : k < Real.sqrt (k ^ 2 + 1 / 27) := by nlinarith
  have hp : c ^ 3 < (m ^ 2) ^ 3 := by
    rw [← pow_mul]
    norm_num only
    linarith [hm6, hc3, hs]
  exact (pow_lt_pow_iff_left₀ hc (sq_nonneg m) (by norm_num : 3 ≠ 0)).1 hp

/-- The lower endpoint in Krasikov, Lemma 5, lies above two when the
parameter from Lemma 4 is greater than three halves. -/
theorem krasikov_lower_endpoint_gt_two {m : ℝ} (hm : 3 / 2 < m) :
    2 < m ^ 2 - 1 / (3 * m ^ 2) := by
  -- Clear the positive denominator and use the lower bound on m.
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
  have hbound : (9 : ℝ) / 4 < m ^ 2 := by nlinarith
  have hprod : 0 < (m ^ 2 - 9 / 4) * (m ^ 2 + 1) :=
    mul_pos (by linarith) (by positivity)
  have hden : 0 < 3 * m ^ 2 := by positivity
  rw [lt_sub_iff_add_lt]
  have hfrac : 1 / (3 * m ^ 2) < m ^ 2 - 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

/-- The rational identity for the exponential exponent at the lower endpoint
in Krasikov, Lemma 5, after substituting the relation from Lemma 4. -/
theorem krasikov_exponential_ratio_at_lower_endpoint {m : ℝ} (hm : 3 / 2 < m) :
    (2 * ((27 * m ^ 12 - 1) / (54 * m ^ 6)) -
      (m ^ 2 - 1 / (3 * m ^ 2))) /
      ((m ^ 2 - 1 / (3 * m ^ 2)) *
        (2 * (m ^ 2 - 1 / (3 * m ^ 2)) - 3) ^ 2) =
      (3 * m ^ 4 - 1) ^ 2 / (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 := by
  -- The endpoint and its shifted factor are positive on the stated range.
  have hm0 : m ≠ 0 := by linarith
  have hy : 0 < m ^ 2 - 1 / (3 * m ^ 2) :=
    lt_trans (by norm_num) (krasikov_lower_endpoint_gt_two hm)
  have hs : 0 < 2 * (m ^ 2 - 1 / (3 * m ^ 2)) - 3 := by
    have := krasikov_lower_endpoint_gt_two hm
    linarith
  have hp : 6 * m ^ 4 - 9 * m ^ 2 - 2 ≠ 0 := by
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos (by linarith)
    have heq : 6 * m ^ 4 - 9 * m ^ 2 - 2 =
        3 * m ^ 2 * (2 * (m ^ 2 - 1 / (3 * m ^ 2)) - 3) := by
      field_simp
      ring
    rw [heq]
    positivity
  -- Clear denominators and verify the polynomial identity.
  apply (div_eq_div_iff (mul_ne_zero (ne_of_gt hy) (pow_ne_zero _ (ne_of_gt hs))) (pow_ne_zero _
    hp)).2
  field_simp [hm0]
  ring

/-- The first upper bound for the exponential ratio in Krasikov, Lemma 5. -/
theorem krasikov_exponential_ratio_bound {m : ℝ} (hm : 3 / 2 < m) :
    (3 * m ^ 4 - 1) ^ 2 / (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 ≤
      (1 / 4) * (1 + 12 / (4 * m ^ 2 - 9)) := by
  -- Both denominators are positive in the range of Lemma 5.
  have hm2 : (9 : ℝ) / 4 < m ^ 2 := by nlinarith
  have hd : 0 < 4 * m ^ 2 - 9 := by linarith
  have hp : 0 < 6 * m ^ 4 - 9 * m ^ 2 - 2 := by
    have h := mul_pos (show 0 < m ^ 2 - 9 / 4 by linarith)
      (show 0 < 6 * m ^ 2 + 9 / 2 by nlinarith)
    nlinarith
  have hs : 0 < (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 := sq_pos_of_pos hp
  -- Clearing denominators leaves a polynomial with positive coefficients.
  have hpoly : 0 ≤ 48 + 108 * m ^ 2 + 99 * m ^ 4 := by positivity
  rw [div_le_iff₀ hs]
  have h : (3 * m ^ 4 - 1) ^ 2 * (4 * (4 * m ^ 2 - 9)) ≤
      (4 * m ^ 2 + 3) * (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 := by
    nlinarith only [hpoly]
  have heq : (1 / 4 : ℝ) * (1 + 12 / (4 * m ^ 2 - 9)) =
      (4 * m ^ 2 + 3) / (4 * (4 * m ^ 2 - 9)) := by
    field_simp
    ring
  rw [heq, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * (4 * m ^ 2 - 9))]
  exact h

private theorem krasikov_cube_root_lower {k : ℝ} (hk : 6 ≤ k) :
    (16 : ℝ) / 7 < (2 * k) ^ (1 / 3 : ℝ) := by
  -- Compare positive cubes using the minimum degree.
  have hk0 : 0 ≤ 2 * k := by linarith
  have hcube : ((2 * k) ^ (1 / 3 : ℝ)) ^ 3 = 2 * k := by
    convert Real.rpow_inv_natCast_pow hk0 (show (3 : ℕ) ≠ 0 by norm_num) using 1
    norm_num
  apply (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hk0 _) (by decide : 3 ≠ 0)).1
  rw [hcube]
  norm_num
  linarith

/-- The second exponential-ratio comparison in Krasikov, Lemma 5, with
the cube-root normalization written in terms of the degree. -/
theorem krasikov_exponential_ratio_cube_root_bound {k : ℝ} (hk : 6 ≤ k) :
    let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
    (3 * m ^ 4 - 1) ^ 2 / (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 <
      (1 / 4) * (1 + 12 / (4 * (2 * k) ^ (1 / 3 : ℝ) - 9)) := by
  dsimp only
  let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
  let c := (2 * k) ^ (1 / 3 : ℝ)
  have hk0 : 0 ≤ k := by linarith
  -- The earlier cube-root estimate implies the required 9/4 bound.
  have hc : (9 : ℝ) / 4 < c := lt_trans (by norm_num) (krasikov_cube_root_lower hk)
  have hcm : c < m ^ 2 := krasikov_cube_root_lt_parameter_sq hk0
  have hm0 : 0 ≤ m := Real.rpow_nonneg (by positivity) _
  have hm : 3 / 2 < m := by nlinarith
  have hden : 0 < 4 * c - 9 := by linarith
  -- Increase the positive reciprocal using the cube-root comparison.
  have hfrac : 12 / (4 * m ^ 2 - 9) < 12 / (4 * c - 9) := by
    exact div_lt_div_of_pos_left (by norm_num) hden (by linarith)
  exact lt_of_le_of_lt (krasikov_exponential_ratio_bound hm) (by linarith)

/-- The endpoint estimate for the rational factor in Krasikov, Lemma 5. -/
theorem krasikov_rational_factor_at_lower_endpoint {m : ℝ} (hm : 3 / 2 < m) :
    let y := m ^ 2 - 1 / (3 * m ^ 2)
    let k := (27 * m ^ 12 - 1) / (54 * m ^ 6)
    (2 * y ^ 2 - 4 * y + 3) /
      Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k)) <
      2 / (3 * m) := by
  dsimp only
  let t := m ^ 2
  let y := t - 1 / (3 * t)
  let k := (27 * t ^ 6 - 1) / (54 * t ^ 3)
  -- The endpoint, numerator, and square-root denominator are positive.
  have hm0 : 0 < m := by linarith
  have ht : (9 : ℝ) / 4 < t := by dsimp [t]; nlinarith
  have ht0 : 0 < t := by linarith
  have hy : 2 < y := krasikov_lower_endpoint_gt_two hm
  have hk : 0 < k := by
    dsimp [k]
    apply div_pos _ (by positivity)
    have : 1 < t := by linarith
    nlinarith [show 1 ≤ t ^ 6 by nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t ^ 3 - 1)]]
  have hd : 0 < 4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k := by
    have h1 : 0 ≤ y ^ 2 * (2 * y - 3) ^ 2 := by positivity
    have h2 : 0 < k * (10 * y - 12) := mul_pos hk (by linarith)
    nlinarith
  have hn : 0 < 2 * y ^ 2 - 4 * y + 3 := by nlinarith [sq_nonneg (y - 1)]
  have hp : 0 < y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k) := by positivity
  -- Clear the positive denominators and expand around the endpoint t = 9/4.
  have hcalc : 9 * t * (2 * y ^ 2 - 4 * y + 3) ^ 2 <
      4 * (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k)) := by
    let u := t - 9 / 4
    have hu : 0 < u := by dsimp [u]; linarith
    have he : t = u + 9 / 4 := by dsimp [u]; ring
    dsimp [y, k]
    rw [he]
    field_simp
    ring_nf
    nlinarith only [hu, sq_nonneg (u ^ 2), sq_nonneg (u ^ 3), sq_nonneg (u ^ 4),
      show 0 ≤ u ^ 3 by positivity, show 0 ≤ u ^ 5 by positivity,
      show 0 ≤ u ^ 7 by positivity, show 0 ≤ u ^ 9 by positivity]
  -- Compare squares and take the positive square root.
  have hs : 0 < Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k))
    := Real.sqrt_pos.2 hp
  have hs2 := Real.sq_sqrt (le_of_lt hp)
  have hmain : (3 * m * (2 * y ^ 2 - 4 * y + 3)) ^ 2 <
      (2 * Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k))) ^ 2 := by
    simp only [mul_pow, hs2]
    dsimp [t] at hcalc
    nlinarith only [hcalc]
  have hroot : 3 * m * (2 * y ^ 2 - 4 * y + 3) <
      2 * Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k)) :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hmain
  have hfinal : (2 * y ^ 2 - 4 * y + 3) / Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 *
    k * y - 12 * k)) < 2 / (3 * m) := by
    rw [div_lt_div_iff₀ hs (by positivity : 0 < 3 * m)]
    simpa only [mul_comm (2 * y ^ 2 - 4 * y + 3) (3 * m)] using hroot
  simpa only [y, k, t, ← pow_mul] using hfinal

/-- The sign of the cleared logarithmic derivative in Krasikov, Lemma 3.
Writing `N = 2y² - 4y + 3`, `D = yQ`, and `E = 2y(2y-3)²`,
the displayed numerator below is `a = -4y(2y-3) A(k,y)`, where `A`
is the polynomial in Lemma 3. Indeed, differentiating `v₁² = N²Gₖ²/D`
gives `Gₖ⁻²(v₁²)′ = N a / (D²E²)`, and `D²E² =
4y⁴(2y-3)⁴Q²`, yielding the printed rational expression. Since `v₁`
and `Gₖ²` are positive, the sign of this derivative is the sign of `v₁′`. -/
theorem krasikov_fg_log_derivative_numerator_neg {k y : ℝ}
    (hk : 2 ≤ k) (hy : 2 ≤ y) :
    let n := 2 * y^2 - 4 * y + 3
    let dn := 4 * y - 4
    let d := y * (4 * y^4 - 12 * y^3 + 9 * y^2 + 10 * k * y - 12 * k)
    let dd := 20 * y^4 - 48 * y^3 + 27 * y^2 + 20 * k * y - 12 * k
    let e := 2 * y * (2 * y - 3)^2
    let de := 2 * (2 * y - 3)^2 + 8 * y * (2 * y - 3)
    let p := 15 * (2 * k - y)
    2 * dn * d * e^2 - n * dd * e^2 + 2 * n * d * ((-15) * e - p * de) < 0 := by
  -- Shift k and y by two so that the negated numerator has positive coefficients.
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ k = u + 2 :=
    ⟨k - 2, sub_nonneg.mpr hk, by ring⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ y = v + 2 :=
    ⟨y - 2, sub_nonneg.mpr hy, by ring⟩
  dsimp only
  apply neg_pos.mp
  ring_nf
  positivity

private theorem krasikov_fg_hasDerivAt_neg {k y : ℝ} (hk : 2 ≤ k) (hy : 2 ≤ y) :
    ∃ a < 0, HasDerivAt (fun x : ℝ =>
      (2 * x ^ 2 - 4 * x + 3) /
        Real.sqrt (x * (4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 + 10 * k * x - 12 * k)) *
        Real.exp (15 * (2 * k - x) / (2 * x * (2 * x - 3) ^ 2))) a y := by
  let n (x : ℝ) := 2 * x ^ 2 - 4 * x + 3
  let d (x : ℝ) := x * (4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 + 10 * k * x - 12 * k)
  let e (x : ℝ) := 2 * x * (2 * x - 3) ^ 2
  let p (x : ℝ) := 15 * (2 * k - x)
  let dn := 4 * y - 4
  let dd := 20 * y ^ 4 - 48 * y ^ 3 + 27 * y ^ 2 + 20 * k * y - 12 * k
  let de := 2 * (2 * y - 3) ^ 2 + 8 * y * (2 * y - 3)
  -- The rational factors and their denominators are positive in the source range.
  have hy0 : 0 < y := by linarith
  have hy3 : 0 < 2 * y - 3 := by linarith
  have hn : 0 < n y := by dsimp [n]; nlinarith [sq_nonneg (y - 1)]
  have hd : 0 < d y := by
    apply mul_pos hy0
    have hp := mul_pos (show 0 < k by linarith) (show 0 < 10 * y - 12 by linarith)
    nlinarith [sq_nonneg (y * (2 * y - 3))]
  have he : 0 < e y := by dsimp [e]; positivity
  -- Differentiate the polynomials, then apply the quotient, square-root and exponential rules.
  have hi := hasDerivAt_id y
  have h2y := (hi.const_mul 2).sub_const 3
  have hdn : HasDerivAt n dn y := by
    convert (((hi.pow 2).const_mul 2).sub (hi.const_mul 4)).add_const 3 using 1
    · funext x
      simp only [n, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [dn, id_eq]
      ring
  have hdd : HasDerivAt d dd y := by
    convert hi.mul ((((((hi.pow 4).const_mul 4).sub ((hi.pow 3).const_mul 12)).add
      ((hi.pow 2).const_mul 9)).add (hi.const_mul (10 * k))).sub_const (12 * k)) using 1
    · rfl
    · simp only [dd, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
  have hde : HasDerivAt e de y := by
    convert (hi.const_mul 2).mul (h2y.pow 2) using 1
    · rfl
    · simp only [de, Pi.pow_apply, id_eq]
      ring
  have hdp : HasDerivAt p (-15) y := by
    convert (hi.const_sub (2 * k)).const_mul 15 using 1
    · rfl
    · norm_num
  have hderiv := ((hdn.div (hdd.sqrt hd.ne') (Real.sqrt_pos.2 hd).ne').mul
    ((hdp.div hde he.ne').exp))
  refine ⟨_, ?_, hderiv⟩
  -- Factor out the positive value of FₖGₖ and clear its logarithmic denominator.
  let s := Real.sqrt (d y)
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : s ^ 2 = d y := Real.sq_sqrt hd.le
  let a := 2 * dn * d y * (e y) ^ 2 - n y * dd * (e y) ^ 2 +
    2 * n y * d y * ((-15) * e y - p y * de)
  have ha : a < 0 := krasikov_fg_log_derivative_numerator_neg hk hy
  change (dn * s - n y * (dd / (2 * s))) / s ^ 2 * Real.exp (p y / e y) +
    n y / s * (Real.exp (p y / e y) * (((-15) * e y - p y * de) / (e y) ^ 2)) < 0
  have hfactor :
      (dn * s - n y * (dd / (2 * s))) / s ^ 2 * Real.exp (p y / e y) +
        n y / s * (Real.exp (p y / e y) * (((-15) * e y - p y * de) / (e y) ^ 2)) =
      (n y / s * Real.exp (p y / e y)) * (a / (2 * n y * d y * (e y) ^ 2)) := by
    dsimp only [a]
    rw [← hs2]
    field_simp [hs.ne', he.ne', hn.ne']
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos ha (by positivity))

/-- Krasikov, Lemma 3, gives strict decrease of the product on the ray
where both scalar factors have positive denominators. -/
theorem krasikov_fg_strictAntiOn {k : ℝ} (hk : 2 ≤ k) :
    StrictAntiOn (fun y : ℝ =>
      (2 * y ^ 2 - 4 * y + 3) /
        Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k)) *
        Real.exp (15 * (2 * k - y) / (2 * y * (2 * y - 3) ^ 2))) (Set.Ici 2) := by
  -- The derivative exists also at the endpoint, giving continuity on the closed ray.
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro y hy
    obtain ⟨_, _, h⟩ := krasikov_fg_hasDerivAt_neg hk hy
    exact h.continuousAt.continuousWithinAt
  · intro y hy
    obtain ⟨_, ha, h⟩ := krasikov_fg_hasDerivAt_neg hk (interior_subset hy)
    rwa [h.deriv]


/-- The scalar upper comparison from Krasikov's Theorem 1, using the detailed
calculation in Lemma 5. The display at the start of Lemma 5 gives a different
prefactor and correction numerator. The calculation uses the inverse sixth
root and numerator 12. -/
theorem krasikov_fg_upper_comparison {k y : ℝ} (hk : 6 ≤ k)
    (hy : let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
          m ^ 2 - 1 / (3 * m ^ 2) ≤ y) (hyk : y ≤ 2 * k) :
    (2 * y ^ 2 - 4 * y + 3) /
        Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k)) *
        Real.exp (15 * (2 * k - y) / (2 * y * (2 * y - 3) ^ 2)) <
      (2 / 3) * (2 * k) ^ (-1 / 6 : ℝ) *
        Real.exp ((15 / 8) * (1 + 12 / (4 * (2 * k) ^ (1 / 3 : ℝ) - 9))) := by
  let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
  let z := m ^ 2 - 1 / (3 * m ^ 2)
  let c := (2 * k) ^ (1 / 3 : ℝ)
  let b := (2 * k) ^ (1 / 6 : ℝ)
  let F (x : ℝ) := (2 * x ^ 2 - 4 * x + 3) /
    Real.sqrt (x * (4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 + 10 * k * x - 12 * k))
  let G (x : ℝ) := Real.exp (15 * (2 * k - x) / (2 * x * (2 * x - 3) ^ 2))
  have hk0 : 0 ≤ k := by linarith
  have hzy : z ≤ y := hy
  -- The cube-root comparison puts the endpoint above two and bounds the prefactor.
  have hc : (9 : ℝ) / 4 < c := lt_trans (by norm_num) (krasikov_cube_root_lower hk)
  have hcm : c < m ^ 2 := krasikov_cube_root_lt_parameter_sq hk0
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hm : 3 / 2 < m := by nlinarith
  have hz : 2 < z := krasikov_lower_endpoint_gt_two hm
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = c := by
    dsimp [b, c]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : 0 ≤ 2 * k)]
    norm_num
  have hbm : b < m := by nlinarith
  have hbinv : b⁻¹ = (2 * k) ^ (-1 / 6 : ℝ) := by
    rw [show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.rpow_neg (by positivity)]
  -- Substitute the sixth-power relation into the two printed endpoint estimates.
  have hkrel : k = (27 * m ^ 12 - 1) / (54 * m ^ 6) := krasikov_sixth_power_relation hk0
  have hF : F z < (2 / 3) * (2 * k) ^ (-1 / 6 : ℝ) := by
    have hFz : F z < 2 / (3 * m) := by
      dsimp only [F]
      rw [hkrel]
      exact krasikov_rational_factor_at_lower_endpoint hm
    rw [← hbinv, ← div_eq_mul_inv]
    refine hFz.trans ?_
    rw [div_lt_div_iff₀ (by positivity : 0 < 3 * m) hb]
    nlinarith
  have hG : G z < Real.exp ((15 / 8) * (1 + 12 / (4 * c - 9))) := by
    have hr : (2 * k - z) / (z * (2 * z - 3) ^ 2) =
        (3 * m ^ 4 - 1) ^ 2 / (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 := by
      conv_lhs => rw [hkrel]
      exact krasikov_exponential_ratio_at_lower_endpoint hm
    have hratio := krasikov_exponential_ratio_cube_root_bound hk
    change (3 * m ^ 4 - 1) ^ 2 / (6 * m ^ 4 - 9 * m ^ 2 - 2) ^ 2 <
      (1 / 4) * (1 + 12 / (4 * c - 9)) at hratio
    dsimp only [G]
    rw [Real.exp_lt_exp, show 15 * (2 * k - z) / (2 * z * (2 * z - 3) ^ 2) =
      (15 / 2) * ((2 * k - z) / (z * (2 * z - 3) ^ 2)) by
        rw [mul_assoc, div_mul_eq_div_div, mul_div_assoc]
        ring, hr]
    linarith
  -- Apply Lemma 3 on the interval from the endpoint to y.
  have hFy : F y * G y ≤ F z * G z := by
    have hzmem : z ∈ Set.Icc 2 (2 * k) := ⟨hz.le, hzy.trans hyk⟩
    have hymem : y ∈ Set.Icc 2 (2 * k) := ⟨hz.le.trans hzy, hyk⟩
    have hanti := (krasikov_fg_strictAntiOn (by linarith : 2 ≤ k)).antitoneOn.mono
      (show Set.Icc 2 (2 * k) ⊆ Set.Ici 2 from fun _ hx => hx.1)
    exact hanti hzmem hymem hzy
  exact hFy.trans_lt (mul_lt_mul hF hG.le (Real.exp_pos _) (by positivity))

/-- A universal bound for the normalized scalar envelope of Krasikov's
Theorem 1, on the range of Lemma 5. -/
theorem krasikov_fg_normalized_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ {k y : ℝ}, 6 ≤ k →
      (let m := (k + Real.sqrt (k ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
       m ^ 2 - 1 / (3 * m ^ 2) ≤ y) → y ≤ 2 * k →
      (2 * k) ^ (1 / 6 : ℝ) *
        ((2 * y ^ 2 - 4 * y + 3) /
          Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k)) *
          Real.exp (15 * (2 * k - y) / (2 * y * (2 * y - 3) ^ 2))) ≤ C := by
  refine ⟨(2 / 3) * Real.exp ((15 / 8) * 85), by positivity, ?_⟩
  intro k y hk hy hyk
  -- Multiply the explicit comparison by the sixth root and cancel its inverse.
  have hk0 : 0 ≤ 2 * k := by linarith
  have hb : 0 < (2 * k) ^ (1 / 6 : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (krasikov_fg_upper_comparison hk hy hyk).le hb.le
  rw [show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.rpow_neg hk0] at h
  conv at h =>
    rhs
    simp only [mul_assoc]
    rw [mul_left_comm ((2 * k) ^ (1 / 6 : ℝ)) (2 / 3),
      ← mul_assoc ((2 * k) ^ (1 / 6 : ℝ)) ((2 * k) ^ (1 / 6 : ℝ))⁻¹ (Real.exp _),
      mul_inv_cancel₀ hb.ne', one_mul]
  apply h.trans
  -- The degree lower bound keeps the cube-root denominator above 1/7.
  have hd : (1 : ℝ) / 7 < 4 * (2 * k) ^ (1 / 3 : ℝ) - 9 := by
    linarith [krasikov_cube_root_lower hk]
  have hfrac : 12 / (4 * (2 * k) ^ (1 / 3 : ℝ) - 9) < 84 := by
    rw [div_lt_iff₀ (by linarith : 0 < 4 * (2 * k) ^ (1 / 3 : ℝ) - 9)]
    linarith
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

end PathLaws
