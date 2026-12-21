/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FosterKrasikovLogRemainder
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FosterKrasikovQuadraticForm
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteRealSimpleRoots
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.LaguerreQuarticForm

/-! # The Foster–Krasikov oscillatory upper envelope -/

@[expose] public section

namespace PathLaws

open Polynomial MeasureTheory Set
open scoped Nat

private def oscillatoryG (k y : ℝ) : ℝ :=
  4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k

private def oscillatoryDelta (k y : ℝ) : ℝ :=
  8 * k - 60 * k * y + 18 * y ^ 2 + 50 * k * y ^ 2 - 16 * y ^ 3

private theorem hermite_quartic_and_simple (n : ℕ) (hn : 0 < n) (x : ℝ) :
    0 ≤ 3 * (deriv (deriv (physicistsHermite n)) x) ^ 2 -
      4 * deriv (physicistsHermite n) x * deriv (deriv (deriv (physicistsHermite n))) x +
      physicistsHermite n x * deriv (deriv (deriv (deriv (physicistsHermite n)))) x ∧
    (physicistsHermite n x = 0 → deriv (physicistsHermite n) x ≠ 0) := by
  classical
  let p : ℝ[X] := C ((Real.sqrt 2) ^ n) *
    (((hermite n).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt 2) * X))
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  obtain ⟨heval, hroots⟩ := physicists_hermite_polynomial_roots n
  change (∀ t : ℝ, p.eval t = physicistsHermite n t) at heval
  change p.roots = _ at hroots
  -- The scaled root list accounts for the degree and has no repetitions.
  have hdegree : p.natDegree = n := by
    dsimp [p]
    rw [natDegree_C_mul (pow_ne_zero _ hs), natDegree_comp, natDegree_C_mul_X _ hs,
      (hermite_monic n).natDegree_map, natDegree_hermite, mul_one]
  have hsplit : p.Splits := by
    rw [splits_iff_card_roots, hroots, hdegree]
    exact (physicists_hermite_real_roots_simple n).2.1
  have hnodup : p.roots.Nodup := hroots ▸ (physicists_hermite_real_roots_simple n).1
  -- Transfer the quartic inequality and the simple-root test through evaluation.
  have hfun : physicistsHermite n = p.eval := (funext heval).symm
  have hderiv (q : ℝ[X]) : deriv q.eval = q.derivative.eval :=
    funext fun t => (q.hasDerivAt t).deriv
  simp only [hfun, hderiv]
  refine ⟨laguerre_quartic_inequality p hsplit x, ?_⟩
  intro hu hv
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, natDegree_zero] at hdegree
    omega
  have hm := (Multiset.nodup_iff_count_le_one.mp hnodup) x
  rw [count_roots] at hm
  exact (not_lt_of_ge hm) ((one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hu, hv⟩)

private theorem physicistsHermite_derivative_succ (n : ℕ) (x : ℝ) :
    deriv (physicistsHermite (n + 1)) x = 2 * (n + 1) * physicistsHermite n x := by
  -- Differentiate the scaled polynomial and use the Hermite derivative recurrence.
  have hf : physicistsHermite (n + 1) = fun t => (Real.sqrt 2) ^ (n + 1) *
      aeval (Real.sqrt 2 * t) (hermite (n + 1)) :=
    funext (physicistsHermite_eq_scaled (n + 1))
  rw [hf, physicistsHermite_eq_scaled]
  have hd := (((hermite (n + 1)).hasDerivAt_aeval (Real.sqrt 2 * x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt 2))).const_mul ((Real.sqrt 2) ^ (n + 1))
  dsimp only [Function.comp_apply, id_eq] at hd
  rw [hd.deriv, derivative_hermite_succ, map_mul]
  simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one, pow_succ]
  have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  linear_combination ((Real.sqrt 2) ^ n * (↑n + 1) *
    aeval (Real.sqrt 2 * x) (hermite n)) * hs

private theorem hermite_aeval_neg (n : ℕ) (x : ℝ) :
    aeval (-x) (hermite n) = (-1 : ℝ) ^ n * aeval x (hermite n) := by
  -- Use the three-term recurrence, starting with the constant and linear polynomials.
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have hrec : hermite (n + 2) = X * hermite (n + 1) - C (n + 1 : ℤ) * hermite n := by
      rw [hermite_succ, derivative_hermite_succ]
      rfl
    rw [hrec]
    simp only [map_sub, map_mul, aeval_X, aeval_C, h0, h1, pow_succ]
    ring

private theorem physicistsHermite_neg (n : ℕ) (x : ℝ) :
    physicistsHermite n (-x) = (-1 : ℝ) ^ n * physicistsHermite n x := by
  -- Positive coordinate scaling preserves parity.
  rw [physicistsHermite_eq_scaled, physicistsHermite_eq_scaled, mul_neg, hermite_aeval_neg]
  ring

private theorem physicistsHermite_even_zero (m : ℕ) :
    physicistsHermite (2 * m) 0 = (-1 : ℝ) ^ m * (↑((2 * m)!) / ↑(m !)) := by
  -- The constant coefficient is an odd double factorial, converted to factorials.
  have hcoeff := coeff_hermite_explicit m 0
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hcoeff
  have hfac : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
    cases m with
    | zero => norm_num
    | succ m =>
      conv_lhs => rw [show 2 * (m + 1) = (2 * (m + 1) - 1) + 1 by omega,
        Nat.factorial_eq_mul_doubleFactorial]
      rw [show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul]
  have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  rw [physicistsHermite_eq_scaled, mul_zero, ← coeff_zero_eq_aeval_zero', hcoeff,
    pow_mul, hs, hfac]
  push_cast
  field_simp [show (↑(m !) : ℝ) ≠ 0 by positivity]

private theorem physicistsHermite_odd_zero (m : ℕ) : physicistsHermite (2 * m + 1) 0 = 0 := by
  -- The constant coefficient vanishes in odd degree.
  rw [physicistsHermite_eq_scaled, mul_zero, ← coeff_zero_eq_aeval_zero',
    coeff_hermite_of_odd_add (k := 0) (by exact ⟨m, by omega⟩)]
  simp

private theorem oscillatory_radical (k x y : ℝ) (hy : y = 2 * k - x ^ 2)
    (hg : 0 < oscillatoryG k y) (hy₁ : 3 / 2 < y) :
    0 ≤ 2 * k * oscillatoryDelta k y ∧
    (2 * y ^ 3 - 3 * y ^ 2 - 10 * k * y ^ 2 + 16 * k * y - 4 * k) ^ 2 +
      y * x ^ 2 * oscillatoryG k y =
      (y - 1) ^ 2 * (2 * k * oscillatoryDelta k y) := by
  -- Use the source's coefficient identity to certify the discriminant is real.
  have he :
      (2 * y ^ 3 - 3 * y ^ 2 - 10 * k * y ^ 2 + 16 * k * y - 4 * k) ^ 2 +
        y * x ^ 2 * oscillatoryG k y =
        (y - 1) ^ 2 * (2 * k * oscillatoryDelta k y) := by
    rw [show x ^ 2 = 2 * k - y by linarith only [hy]]
    unfold oscillatoryG oscillatoryDelta
    ring
  refine ⟨?_, he⟩
  by_contra! h
  have hpos := mul_nonneg (mul_nonneg (by linarith : 0 ≤ y) (sq_nonneg x)) hg.le
  have hstrict := mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith : 0 < y - 1)) h
  linarith [sq_nonneg (2 * y ^ 3 - 3 * y ^ 2 - 10 * k * y ^ 2 + 16 * k * y - 4 * k)]

private theorem oscillatory_W_nonpos (k x y u v : ℝ) (hk : 0 < k) (hx : 0 ≤ x)
    (hy : y = 2 * k - x ^ 2) (hy₁ : 3 / 2 < y) :
    let g := oscillatoryG k y
    let z₁ := 2 * x - 3 * x * (4 * k + 3 * y ^ 2 - 8 * y ^ 3 + 4 * y ^ 4) / (y * g) +
      3 * x * Real.sqrt (2 * k * oscillatoryDelta k y) / (y * g)
    (8 * x * k * (2 * y - 5) * u ^ 2 -
      4 * x ^ 2 * (4 * y ^ 2 - 12 * y + 3) / y * v * u +
      4 * x * (2 * y ^ 3 - 7 * y ^ 2 + 6 * y + 3) / y ^ 2 * v ^ 2) -
      z₁ * (8 * k * (y - 1) * u ^ 2 - 4 * x * (2 * y - 3) * v * u +
        2 * (2 * y ^ 2 - 4 * y + 3) / y * v ^ 2) ≤ 0 := by
  intro g z₁
  rcases hx.eq_or_lt with rfl | hx₀
  · simp [z₁]
  have hy₀ : 0 < y := by linarith
  have hg : 0 < g := fosterKrasikov_g_pos k y hk.le hy₁
  obtain ⟨hΔ, hcoeff⟩ := oscillatory_radical k x y hy hg hy₁
  let s := Real.sqrt (2 * k * oscillatoryDelta k y)
  let p := 2 * y ^ 3 - 3 * y ^ 2 - 10 * k * y ^ 2 + 16 * k * y - 4 * k
  have hs : s ^ 2 = 2 * k * oscillatoryDelta k y := Real.sq_sqrt hΔ
  -- Scale W by y²g and remove the common x factor from its coefficients.
  let Z := 2 * y * g - 3 * (4 * k + 3 * y ^ 2 - 8 * y ^ 3 + 4 * y ^ 4) + 3 * s
  let a := 8 * k * y * ((2 * y - 5) * y * g - (y - 1) * Z)
  let b := 4 * x * y * (-(4 * y ^ 2 - 12 * y + 3) * g + (2 * y - 3) * Z)
  let c := 4 * (2 * y ^ 3 - 7 * y ^ 2 + 6 * y + 3) * g - 2 * (2 * y ^ 2 - 4 * y + 3) * Z
  have ha : a = 24 * k * y * (p - (y - 1) * s) := by
    dsimp [a, Z, g, p, oscillatoryG]
    ring
  have hdisc : b ^ 2 - 4 * a * c = 0 := by
    -- The discriminant is a multiple of s² - 2kΔ for the chosen z₁.
    dsimp [a, b, c]
    rw [show (4 * x * y * (-(4 * y ^ 2 - 12 * y + 3) * g + (2 * y - 3) * Z)) ^ 2 =
      16 * x ^ 2 * y ^ 2 * (-(4 * y ^ 2 - 12 * y + 3) * g + (2 * y - 3) * Z) ^ 2 by ring,
      show x ^ 2 = 2 * k - y by linarith only [hy]]
    dsimp [Z, g, oscillatoryG] at ⊢
    unfold oscillatoryDelta at hs
    linear_combination (norm := (unfold oscillatoryG; ring)) (-144 * y * oscillatoryG k y) * hs
  -- The coefficient identity makes the u² coefficient strictly negative for x > 0.
  have hps : p ^ 2 < ((y - 1) * s) ^ 2 := by
    rw [mul_pow, hs]
    change p ^ 2 + y * x ^ 2 * g = _ at hcoeff
    linarith only [hcoeff, mul_pos (mul_pos hy₀ (sq_pos_of_pos hx₀)) hg]
  have haneg : a < 0 := by
    rw [ha]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr
      (abs_lt_of_sq_lt_sq' hps (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).2)
  -- A zero discriminant leaves a square with the sign of a.
  have hquad : a * u ^ 2 + b * u * v + c * v ^ 2 ≤ 0 := by
    have hsq : 4 * a * (a * u ^ 2 + b * u * v + c * v ^ 2) = (2 * a * u + b * v) ^ 2 := by
      linear_combination -v ^ 2 * hdisc
    by_contra! h
    exact (not_lt_of_ge (hsq ▸ sq_nonneg _)) (mul_neg_of_neg_of_pos (by linarith) h)
  -- Restore the positive scale in W.
  have hscale : 0 < y ^ 2 * g := by positivity
  apply nonpos_of_mul_nonpos_left _ hscale
  calc
    _ = x * (a * u ^ 2 + b * u * v + c * v ^ 2) := by
      dsimp [z₁, a, b, c, Z, s]
      field_simp [hy₀.ne', hg.ne']
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx₀.le hquad

private theorem oscillatory_remainder_le (k x y : ℝ) (hk : 0 < k) (hx : 0 ≤ x)
    (hy : 3 / 2 < y) :
    3 * x * Real.sqrt (2 * k * oscillatoryDelta k y) / (y * oscillatoryG k y) ≤
      30 * k * x / (y ^ 2 * (2 * y - 3) ^ 2) := by
  have hy₀ : 0 < y := by linarith
  have hz : 0 < 2 * y - 3 := by linarith
  have hg := fosterKrasikov_g_pos k y hk.le hy
  -- Bound Δ above by 50ky² and g below by its quartic square.
  have hΔ : oscillatoryDelta k y ≤ 50 * k * y ^ 2 := by
    unfold oscillatoryDelta
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hk.le (show 8 - 60 * y ≤ 0 by linarith)
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (show 18 - 16 * y ≤ 0 by linarith)
    linarith only [h₁, h₂]
  have hs : Real.sqrt (2 * k * oscillatoryDelta k y) ≤ 10 * k * y := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2 * k * (50 * k * y ^ 2) := mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = _ := by ring
  have hg₁ : y ^ 2 * (2 * y - 3) ^ 2 ≤ oscillatoryG k y := by
    unfold oscillatoryG
    linarith only [mul_nonneg hk.le (show 0 ≤ 10 * y - 12 by linarith)]
  calc
    _ ≤ 3 * x * (10 * k * y) / (y * oscillatoryG k y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hx))
        (mul_nonneg hy₀.le hg.le)
    _ = 30 * k * x / oscillatoryG k y := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hg₁

private theorem oscillatory_initial_value (n : ℕ) (hn : 6 ≤ n) :
    let k : ℝ := n
    let C := if n % 2 = 0 then
      2 * k * Real.sqrt (4 * k - 2) / Real.sqrt (8 * k ^ 2 - 8 * k + 3) *
        (↑(n !) ^ 2 / ↑((n / 2)!) ^ 2)
      else
        Real.sqrt (16 * k ^ 2 - 16 * k + 6) / Real.sqrt (2 * k - 1) *
          (↑(n !) * ↑((n - 1)!) / ↑(((n - 1) / 2)!) ^ 2)
    8 * k * (2 * k - 1) * physicistsHermite n 0 ^ 2 +
      2 * (2 * (2 * k) ^ 2 - 4 * (2 * k) + 3) / (2 * k) *
        deriv (physicistsHermite n) 0 ^ 2 =
      2 * Real.sqrt (2 * (2 * k - 1) * (8 * k ^ 2 - 8 * k + 3)) * C := by
  intro k C
  have hk : 6 ≤ k := by
    change (6 : ℝ) ≤ n
    exact_mod_cast hn
  have hk₀ : 0 < k := by linarith
  have hB : 0 < 8 * k ^ 2 - 8 * k + 3 := by nlinarith [sq_nonneg (2 * k - 1)]
  have h₁ : 0 < 2 * k - 1 := by linarith
  have h₂ : 0 < 4 * k - 2 := by linarith
  have h₃ : 0 < 16 * k ^ 2 - 16 * k + 6 := by linarith
  have hsign (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
    norm_num
  by_cases he : n % 2 = 0
  · -- In even degree only Hₙ(0) contributes.
    have hn₂ : 2 * (n / 2) = n := by omega
    have hn' : 2 * ((n - 1) / 2) + 1 + 1 = n := by omega
    have hu := physicistsHermite_even_zero (n / 2)
    rw [hn₂] at hu
    have hv := physicistsHermite_derivative_succ (2 * ((n - 1) / 2) + 1) 0
    rw [physicistsHermite_odd_zero, mul_zero, hn'] at hv
    dsimp only [C]
    simp only [ite_eq_left he, hu, hv, mul_pow, hsign, one_mul, div_pow,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have ha : 2 * (2 * k - 1) * (8 * k ^ 2 - 8 * k + 3) =
        (4 * k - 2) * (8 * k ^ 2 - 8 * k + 3) := by ring
    -- Cancel the normalizing square roots to recover the even constant.
    rw [ha, Real.sqrt_mul h₂.le]
    have hmul : 2 * (Real.sqrt (4 * k - 2) * Real.sqrt (8 * k ^ 2 - 8 * k + 3)) *
        (2 * k * Real.sqrt (4 * k - 2) / Real.sqrt (8 * k ^ 2 - 8 * k + 3)) =
        8 * k * (2 * k - 1) := by
      calc
        _ = 4 * k * Real.sqrt (4 * k - 2) ^ 2 := by
          generalize hr : Real.sqrt (8 * k ^ 2 - 8 * k + 3) = r
          have hr₀ : r ≠ 0 := hr ▸ (Real.sqrt_pos.2 hB).ne'
          field_simp
          ring
        _ = _ := by rw [Real.sq_sqrt h₂.le]; ring
    rw [← hmul]
    ring
  · -- In odd degree the derivative recurrence supplies the even factorial value.
    have hn₂ : 2 * ((n - 1) / 2) = n - 1 := by omega
    have hn' : 2 * ((n - 1) / 2) + 1 = n := by omega
    have hu := physicistsHermite_odd_zero ((n - 1) / 2)
    rw [hn'] at hu
    have hv := physicistsHermite_derivative_succ (2 * ((n - 1) / 2)) 0
    rw [physicistsHermite_even_zero, hn', hn₂] at hv
    have hv' : deriv (physicistsHermite n) 0 =
        2 * k * ((-1 : ℝ) ^ ((n - 1) / 2) * (↑((n - 1)!) / ↑(((n - 1) / 2)!))) := by
      rw [hv, show (↑(n - 1) : ℝ) + 1 = k by
        dsimp [k]; rw [Nat.cast_sub (by omega)]; norm_num]
    have hfac := congrArg (fun d : ℕ => (d : ℝ)) (Nat.factorial_succ (n - 1))
    rw [show n - 1 + 1 = n by omega, Nat.cast_mul] at hfac
    change (↑(n !) : ℝ) = k * ↑((n - 1)!) at hfac
    dsimp only [C]
    simp only [ite_eq_right he, hu, hv', mul_pow, hsign, one_mul, div_pow, hfac,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    have ha : 2 * (2 * k - 1) * (8 * k ^ 2 - 8 * k + 3) =
        (2 * k - 1) * (16 * k ^ 2 - 16 * k + 6) := by ring
    -- Cancel the normalizing square roots to recover the odd constant.
    rw [ha, Real.sqrt_mul h₁.le]
    have hmul : 2 * (Real.sqrt (2 * k - 1) * Real.sqrt (16 * k ^ 2 - 16 * k + 6)) *
        (Real.sqrt (16 * k ^ 2 - 16 * k + 6) / Real.sqrt (2 * k - 1)) =
        2 * (16 * k ^ 2 - 16 * k + 6) := by
      calc
        _ = 2 * Real.sqrt (16 * k ^ 2 - 16 * k + 6) ^ 2 := by
          generalize hr : Real.sqrt (2 * k - 1) = r
          have hr₀ : r ≠ 0 := hr ▸ (Real.sqrt_pos.2 h₁).ne'
          field_simp
        _ = _ := by rw [Real.sq_sqrt h₃.le]
    calc
      _ = 2 * (16 * k ^ 2 - 16 * k + 6) * (k * ↑((n - 1)!) * ↑((n - 1)!) /
          ↑(((n - 1) / 2)!) ^ 2) := by
        generalize hr : (↑(((n - 1) / 2)!) : ℝ) ^ 2 = r
        field_simp [hk₀.ne']
        ring
      _ = _ := by rw [← hmul]; ring

private theorem square_le_of_quadratic_form (u Q g V : ℝ) (hg : 0 < g) (hQ : 0 < Q)
    (h : 2 * g / Q * u ^ 2 ≤ V) : u ^ 2 ≤ Q / (2 * g) * V := by
  have hp : 0 < 2 * g / Q := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    2 * g / Q * u ^ 2 ≤ V := h
    _ = 2 * g / Q * (Q / (2 * g) * V) := by field_simp [hg.ne', hQ.ne']

private noncomputable def oscillatory_derivative (k : ℝ) (Y u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * t * k * (2 * Y t - 5) * u t ^ 2 -
    4 * t ^ 2 * (4 * (Y t) ^ 2 - 12 * Y t + 3) / Y t * v t * u t +
    4 * t * (2 * (Y t) ^ 3 - 7 * (Y t) ^ 2 + 6 * Y t + 3) / (Y t) ^ 2 * v t ^ 2

private theorem oscillatory_derivative_continuousOn (n : ℕ) (k : ℝ) {Y : ℝ → ℝ} {s : Set ℝ}
    (hY : Continuous Y) (hYne : ∀ t ∈ s, Y t ≠ 0) :
    ContinuousOn (oscillatory_derivative k Y (physicistsHermite n)
      (deriv (physicistsHermite n))) s := by
  have hu : Continuous (physicistsHermite n) := by
    have he : physicistsHermite n =
        fun t => (Real.sqrt 2) ^ n * aeval (Real.sqrt 2 * t) (hermite n) :=
      funext (physicistsHermite_eq_scaled n)
    rw [he]
    exact continuous_const.mul ((hermite n).continuous_aeval.comp
      (continuous_const.mul continuous_id))
  have hv : Continuous (deriv (physicistsHermite n)) := continuous_iff_continuousAt.mpr
    fun t => (physicistsHermite_ode n t).continuousAt
  have hYsqne (t : ℝ) (ht : t ∈ s) : Y t ^ 2 ≠ 0 := pow_ne_zero _ (hYne t ht)
  unfold oscillatory_derivative
  fun_prop (disch := assumption)

/-- The upper bound in Foster–Krasikov Theorem 1 with its parity-specific
constant, for the degrees used by Krasikov Lemma 5 through Theorem 2. -/
theorem foster_krasikov_oscillatory_envelope (n : ℕ) (hn : 6 ≤ n) (x : ℝ)
    (hx : x ^ 2 < 2 * (n : ℝ) - 3 / 2) :
    let k : ℝ := n
    let y := 2 * k - x ^ 2
    let C := if n % 2 = 0 then
      2 * k * Real.sqrt (4 * k - 2) / Real.sqrt (8 * k ^ 2 - 8 * k + 3) *
        (↑(n !) ^ 2 / ↑((n / 2)!) ^ 2)
      else
        Real.sqrt (16 * k ^ 2 - 16 * k + 6) / Real.sqrt (2 * k - 1) *
          (↑(n !) * ↑((n - 1)!) / ↑(((n - 1) / 2)!) ^ 2)
    physicistsHermite n x ^ 2 * Real.exp (-x ^ 2) ≤ C *
      ((2 * y ^ 2 - 4 * y + 3) /
        Real.sqrt (y * (4 * y ^ 4 - 12 * y ^ 3 + 9 * y ^ 2 + 10 * k * y - 12 * k))) *
      Real.exp (15 * (2 * k - y) / (2 * y * (2 * y - 3) ^ 2)) := by
  -- The squared polynomial and the envelope are invariant under reflection.
  wlog hx₀ : 0 ≤ x generalizing x with reflect
  · have hs : physicistsHermite n (-x) ^ 2 = physicistsHermite n x ^ 2 := by
      rw [physicistsHermite_neg, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    have h := reflect (-x) (by simpa only [neg_sq] using hx) (by linarith)
    simpa only [neg_sq, hs] using h
  intro k y C
  have hk : 6 ≤ k := by
    change (6 : ℝ) ≤ n
    exact_mod_cast hn
  have hk₀ : 0 < k := by linarith
  let Y (t : ℝ) := 2 * k - t ^ 2
  let g (t : ℝ) := oscillatoryG k (Y t)
  let u := physicistsHermite n
  let v := deriv u
  let Q (t : ℝ) := 2 * (Y t) ^ 2 - 4 * Y t + 3
  let V (t : ℝ) := 8 * k * (Y t - 1) * u t ^ 2 -
    4 * t * (2 * Y t - 3) * v t * u t + 2 * Q t / Y t * v t ^ 2
  let D := oscillatory_derivative k Y u v
  have hY (t : ℝ) (ht : t ∈ Icc 0 x) : 3 / 2 < Y t := by
    have hsq : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.1, ht.2]
    linarith only [show Y t = 2 * k - t ^ 2 from rfl, hx, hsq]
  have hY₀ (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < Y t := by linarith [hY t ht]
  have hg (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < g t :=
    fosterKrasikov_g_pos k (Y t) hk₀.le (hY t ht)
  have hQ (t : ℝ) : 0 < Q t := by dsimp [Q]; nlinarith [sq_nonneg (Y t - 1)]
  have hVform (t : ℝ) (ht : 3 / 2 < Y t) :
      V t = 2 * (t * Y t * (2 * Y t - 3) * u t - Q t * v t) ^ 2 / (Y t * Q t) +
        2 * g t / Q t * u t ^ 2 := by
    have hyPos : 0 < Y t := by linarith
    exact fosterKrasikov_square_completion k t (Y t) (u t) (v t) rfl hyPos.ne' (hQ t).ne'
  have hVpos (t : ℝ) (ht : 3 / 2 < Y t) : 0 < V t := by
    obtain ⟨hU, hsimple⟩ := hermite_quartic_and_simple n (by omega) t
    have hyPos : 0 < Y t := by linarith
    have hgPos : 0 < g t := fosterKrasikov_g_pos k (Y t) hk₀.le ht
    have hqPos := hQ t
    -- The Laguerre form and its correction are nonnegative.
    have hVge : 0 ≤ V t := by
      dsimp only [V, Y, Q]
      rw [← fosterKrasikov_quadratic_form k t (u t) (v t) hyPos.ne']
      dsimp only [u, v, k]
      rw [← (physicistsHermite_ode n t).deriv, ← (physicistsHermite_third n t).deriv,
        ← (physicistsHermite_fourth n t).deriv]
      exact add_nonneg hU (by positivity : 0 ≤ 6 * v t ^ 2 / Y t)
    -- Both squares would vanish at a zero of V, contradicting simplicity.
    apply lt_of_le_of_ne hVge
    intro hzero
    rw [hVform t ht] at hzero
    have hsquare : 0 ≤ 2 * (t * Y t * (2 * Y t - 3) * u t - Q t * v t) ^ 2 /
        (Y t * Q t) := by positivity
    have hu : u t = 0 := by
      by_contra h
      have hpos : 0 < 2 * g t / Q t * u t ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero h)
      linarith only [hzero, hsquare, hpos]
    simp only [hu, mul_zero, zero_sub, neg_sq, zero_pow (by decide : 2 ≠ 0), add_zero] at hzero
    have hv : v t ≠ 0 := hsimple hu
    have hpos : 0 < 2 * (Q t * v t) ^ 2 / (Y t * Q t) :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hqPos.ne' hv)))
        (mul_pos hyPos hqPos)
    exact hpos.ne' hzero.symm
  have hV (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < V t := hVpos t (hY t ht)
  have hVD (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt V (D t) t :=
    fosterKrasikov_expanded_hasDerivAt n t (hY₀ t ht).ne'
  -- Subtract the elementary primitive from log V, leaving the exact radical remainder.
  let E (t : ℝ) := Real.log (V t) - t ^ 2 - (Real.log (g t) - Real.log (Y t)) / 2
  let P (t : ℝ) := 4 * k + 3 * (Y t) ^ 2 - 8 * (Y t) ^ 3 + 4 * (Y t) ^ 4
  let L (t : ℝ) := D t / V t - (2 * t - 3 * t * P t / (Y t * g t))
  let R (t : ℝ) := 3 * t * Real.sqrt (2 * k * oscillatoryDelta k (Y t)) / (Y t * g t)
  have hE (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt E (L t) t := by
    have ht₁ : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · rfl
      · norm_num [id_eq]
    have hY' : HasDerivAt Y (-2 * t) t := by
      convert (hasDerivAt_const t (2 * k)).sub ht₁ using 1
      ring
    let G' := 16 * (Y t) ^ 3 - 36 * (Y t) ^ 2 + 18 * Y t + 10 * k
    have hg' : HasDerivAt g (G' * (-2 * t)) t := by
      convert ((((hY'.pow 4).const_mul 4).sub ((hY'.pow 3).const_mul 12)).add
        ((hY'.pow 2).const_mul 9)).add (hY'.const_mul (10 * k)) |>.sub_const (12 * k) using 1
      · rfl
      · dsimp [G']; ring
    have hnum : Y t * G' - g t = 3 * P t := by
      dsimp [G', g, P, oscillatoryG]
      ring
    have hfraction : (G' * (-2 * t) / g t - (-2 * t) / Y t) / 2 =
        -3 * t * P t / (Y t * g t) := by
      calc
        _ = -t * (Y t * G' - g t) / (Y t * g t) := by
          field_simp [(hY₀ t ht).ne', (hg t ht).ne']
          ring
        _ = _ := by rw [hnum]; ring
    have hlog := (hg'.log (hg t ht).ne').sub (hY'.log (hY₀ t ht).ne')
    have hd := (((hVD t ht).log (hV t ht).ne').sub ht₁).sub (hlog.div_const 2)
    convert hd using 1
    change D t / V t - (2 * t - 3 * t * P t / (Y t * g t)) =
      D t / V t - 2 * t - (G' * (-2 * t) / g t - (-2 * t) / Y t) / 2
    rw [hfraction]
    ring
  have hLR (t : ℝ) (ht : t ∈ Icc 0 x) : L t ≤ R t := by
    -- Apply the sign of W and divide by the strictly positive V.
    have hw := oscillatory_W_nonpos k t (Y t) (u t) (v t) hk₀ ht.1 rfl (hY t ht)
    change D t - (2 * t - 3 * t * P t / (Y t * g t) + R t) * V t ≤ 0 at hw
    have hb := (div_le_iff₀ (hV t ht)).mpr (sub_nonpos.mp hw)
    dsimp only [L]
    linarith only [hb]
  have hcontV : ContinuousOn V (Icc 0 x) := fun t ht => (hVD t ht).continuousAt.continuousWithinAt
  have hYcont : Continuous Y := by dsimp [Y]; fun_prop
  have hgcont : Continuous g := by dsimp only [g, oscillatoryG]; fun_prop
  have hYne (t : ℝ) (ht : t ∈ Icc 0 x) : Y t ≠ 0 := (hY₀ t ht).ne'
  have hgne (t : ℝ) (ht : t ∈ Icc 0 x) : g t ≠ 0 := (hg t ht).ne'
  have hVne (t : ℝ) (ht : t ∈ Icc 0 x) : V t ≠ 0 := (hV t ht).ne'
  have hprodne (t : ℝ) (ht : t ∈ Icc 0 x) : Y t * g t ≠ 0 :=
    mul_ne_zero (hYne t ht) (hgne t ht)
  -- Continuity on the closed interval supplies integrability of the two exact integrands.
  have hL : IntervalIntegrable L volume 0 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx₀
    have hDcont : ContinuousOn D (Icc 0 x) :=
      oscillatory_derivative_continuousOn n k hYcont hYne
    have hPcont : Continuous P := by dsimp only [P]; fun_prop
    exact (hDcont.div hcontV hVne).sub
      ((continuous_const.mul continuous_id).continuousOn.sub
        (((continuous_const.mul continuous_id).mul hPcont).continuousOn.div
          (hYcont.mul hgcont).continuousOn hprodne))
  have hR : IntervalIntegrable R volume 0 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx₀
    dsimp only [R, oscillatoryDelta]
    apply ContinuousOn.div (by fun_prop) (by fun_prop) hprodne
  -- Integrate the exact bound, then apply the checked rational-log estimate of its majorant.
  obtain ⟨hM, hMbound⟩ := LastPassage.foster_krasikov_remainder_bound hk hx₀ hx
  have hfirst := intervalIntegral.integral_mono_on hx₀ hL hR hLR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [uIcc_of_le hx₀] using hE) hL]
    at hfirst
  have hsecond := intervalIntegral.integral_mono_on hx₀ hR hM fun t ht =>
    oscillatory_remainder_le k t (Y t) hk₀ ht.1 (hY t ht)
  have hlog := hfirst.trans (hsecond.trans hMbound)
  -- Compute the two initial values and exponentiate at the positive endpoints.
  let A := 2 * (2 * k - 1) * (8 * k ^ 2 - 8 * k + 3)
  let M := 15 * x ^ 2 / (2 * y * (2 * y - 3) ^ 2)
  have h0 : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx₀⟩
  have hxx : x ∈ Icc 0 x := ⟨hx₀, le_rfl⟩
  have hA : g 0 / Y 0 = A := by
    dsimp [g, Y, oscillatoryG, A]
    field_simp [hk₀.ne']
    ring
  have hApos : 0 < A := hA ▸ div_pos (hg 0 h0) (hY₀ 0 h0)
  have hV0 : V 0 = 2 * Real.sqrt A * C := by
    simpa only [V, Y, Q, u, v, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_mul, mul_zero] using
      (oscillatory_initial_value n hn)
  have hlog' : Real.log (V x / V 0) - x ^ 2 ≤
      Real.log ((g x / Y x) / A) / 2 + M := by
    rw [Real.log_div (hV x hxx).ne' (hV 0 h0).ne',
      Real.log_div (div_pos (hg x hxx) (hY₀ x hxx)).ne' hApos.ne']
    change E x - E 0 ≤ M at hlog
    dsimp only [E] at hlog
    rw [← Real.log_div (hg x hxx).ne' (hY₀ x hxx).ne',
      ← Real.log_div (hg 0 h0).ne' (hY₀ 0 h0).ne', hA,
      zero_pow (by decide : 2 ≠ 0), sub_zero] at hlog
    linarith only [hlog]
  have hexp := Real.exp_le_exp.mpr hlog'
  rw [Real.exp_sub, Real.exp_log (div_pos (hV x hxx) (hV 0 h0)), div_eq_mul_inv, ← Real.exp_neg,
    Real.exp_add, Real.exp_half, Real.exp_log (div_pos (div_pos (hg x hxx) (hY₀ x hxx)) hApos)]
    at hexp
  have hVbound : V x * Real.exp (-x ^ 2) ≤ 2 * C * Real.sqrt (g x / Y x) * Real.exp M := by
    rw [Real.sqrt_div (div_pos (hg x hxx) (hY₀ x hxx)).le] at hexp
    rw [div_mul_eq_mul_div₀] at hexp
    refine ((div_le_iff₀ (hV 0 h0)).mp hexp).trans_eq ?_
    rw [hV0]
    generalize hr : Real.sqrt A = r
    have hr₀ : r ≠ 0 := hr ▸ (Real.sqrt_pos.2 hApos).ne'
    field_simp
  -- The square completion isolates the Hermite square and produces the printed envelope.
  have hyPos := hY₀ x hxx
  have hgPos := hg x hxx
  have hqPos := hQ x
  have hsq : 2 * g x / Q x * u x ^ 2 ≤ V x := by
    rw [hVform x (hY x hxx)]
    exact le_add_of_nonneg_left (by positivity)
  have hH := square_le_of_quadratic_form (u x) (Q x) (g x) (V x) hgPos hqPos hsq
  change u x ^ 2 * Real.exp (-x ^ 2) ≤ C *
    (Q x / Real.sqrt (y * g x)) * Real.exp (15 * (2 * k - y) / (2 * y * (2 * y - 3) ^ 2))
  rw [show 2 * k - y = x ^ 2 by dsimp [y]; ring]
  calc
    _ ≤ Q x / (2 * g x) * (V x * Real.exp (-x ^ 2)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hH (Real.exp_nonneg _)
    _ ≤ Q x / (2 * g x) * (2 * C * Real.sqrt (g x / Y x) * Real.exp M) :=
      mul_le_mul_of_nonneg_left hVbound (by positivity)
    _ = C * Q x * (Real.sqrt (g x / Y x) / g x) * Real.exp M := by ring
    _ = _ := by
      change _ = C * (Q x / Real.sqrt (Y x * g x)) * Real.exp M
      have hs : Real.sqrt (g x / Y x) / g x = 1 / Real.sqrt (Y x * g x) := by
        rw [Real.sqrt_div hgPos.le, Real.sqrt_mul hyPos.le, div_div]
        apply (div_eq_div_iff (by positivity) (by positivity)).mpr
        rw [one_mul, ← mul_assoc, mul_comm (Real.sqrt (g x)) (Real.sqrt (Y x)), mul_assoc,
          ← sq, Real.sq_sqrt hgPos.le]
      rw [hs]
      ring

end PathLaws
