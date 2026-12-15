/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.TrigArithmetic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rigorous Fixed-Point Trigonometric Bounds & Second-Order Linear Envelopes

Elementary, pure-kernel fixed-point bounds (`2^-36` scale, ~10 digits of precision) for
`Real.sin` and `Real.cos` via alternating Taylor polynomials and quadrant reduction, together
with the second-order linear interpolation envelope $|W(t) - L_{a,b}(t)| \le B_2(b-a)^2/8$
used to bound $\int_{-2}^2 \max(W(t), 0)\,dt$ in Regime II.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36.TrigBounds

/-! ### Alternating Taylor Bounds for `Real.sin` and `Real.cos` on $y \ge 0$ -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf t).deriv]
        exact hf' t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact h0.trans (hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy)

private lemma hasDerivAt_pow_div_fact (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ))
      (t ^ k / ((Nat.factorial k : ℕ) : ℝ)) t := by
  have h := (HasDerivAt.pow (hasDerivAt_id' t) (k + 1)).div_const ((Nat.factorial (k + 1) : ℕ) : ℝ)
  have hfact : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℕ) :
    ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hval : ((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1) * 1 / ((Nat.factorial (k + 1) : ℕ) : ℝ) =
      t ^ k / ((Nat.factorial k : ℕ) : ℝ) := by
    rw [hfact, Nat.add_sub_cancel]
    field_simp
  rwa [hval] at h

private lemma sin_taylor_upper_nine :
    ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := by
  have h0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ => sub_nonneg.mpr (Real.cos_le_one t)
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => x - Real.sin x) (f' := fun x => 1 - Real.cos x)
      (fun x => (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_sin x)) (by simp) h0 ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2)) (f' := fun x => x -
      Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).fun_sub ((hasDerivAt_const x (1 : ℝ)).fun_sub
          ((HasDerivAt.pow (hasDerivAt_id' x) 2).div_const 2))
        have hval : -Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2) = x - Real.sin x := by
          push_cast; ring
        rwa [hval] at hd)
      (by simp) h1 ht
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6))
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_sub
          ((HasDerivAt.pow (hasDerivAt_id' x) 3).div_const 6))
        have hval : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6) =
            Real.cos x - (1 - x ^ 2 / 2) := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h2 ht
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6))
      (fun x => by
        have hd := (((hasDerivAt_const x (1 : ℝ)).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x)
          2).div_const 2)).fun_add
          ((HasDerivAt.pow (hasDerivAt_id' x) 4).div_const 24)).fun_sub (Real.hasDerivAt_cos x)
        have hval : 0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1) * 1 / 24
          - (-Real.sin x) =
            Real.sin x - (x - x ^ 3 / 6) := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h3 ht
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => by
        have hd := (((hasDerivAt_id' x).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x) 3).div_const
          6)).fun_add
          ((HasDerivAt.pow (hasDerivAt_id' x) 5).div_const 120)).fun_sub (Real.hasDerivAt_sin x)
        have hval : 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) * 1 / 120
          - Real.cos x =
            (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h4 ht
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).fun_sub
          ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x) 2).div_const
            2)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 4).div_const 24)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 6).div_const 720))
        have hval : -Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 +
            ((4 : ℕ) : ℝ) * x ^ (4 - 1) * 1 / 24 - ((6 : ℕ) : ℝ) * x ^ (6 - 1) * 1 / 720) =
            (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h5 ht
  have h7 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht
    =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).fun_sub
          ((((hasDerivAt_id' x).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x) 3).div_const 6)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 5).div_const 120)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 7).div_const 5040))
        have hval : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6 +
            ((5 : ℕ) : ℝ) * x ^ (5 - 1) * 1 / 120 - ((7 : ℕ) : ℝ) * x ^ (7 - 1) * 1 / 5040) =
            Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h6 ht
  have h8 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos
    t :=
    fun t ht => nonneg_of_hasDerivAt_nonneg
      (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x => by
        have hd := (((((hasDerivAt_const x (1 : ℝ)).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x)
          2).div_const 2)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 4).div_const 24)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 6).div_const 720)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 8).div_const 40320)).fun_sub (Real.hasDerivAt_cos x)
        have hval : 0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1) * 1 / 24 -
            ((6 : ℕ) : ℝ) * x ^ (6 - 1) * 1 / 720 + ((8 : ℕ) : ℝ) * x ^ (8 - 1) * 1 / 40320 -
              (-Real.sin x) =
            Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h7 ht
  have h9 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) -
    Real.sin t :=
    fun t ht => nonneg_of_hasDerivAt_nonneg
      (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (fun x => by
        have hd := (((((hasDerivAt_id' x).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x) 3).div_const
          6)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 5).div_const 120)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 7).div_const 5040)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 9).div_const 362880)).fun_sub (Real.hasDerivAt_sin
              x)
        have hval : 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) * 1 / 120
          -
            ((7 : ℕ) : ℝ) * x ^ (7 - 1) * 1 / 5040 + ((9 : ℕ) : ℝ) * x ^ (9 - 1) * 1 / 362880 -
              Real.cos x =
            (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := by
              push_cast; ring
        rwa [hval] at hd)
      (by simp) h8 ht
  exact h9

/-- Alternating Taylor polynomial remainder sign for `Real.sin` and `Real.cos` on $y \ge 0$. -/
lemma sin_cos_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800 ≤ Real.sin y ∧
    Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800 +
      y ^ 13 / 6227020800 ∧
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 ≤ Real.cos y ∧
    Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 +
      y ^ 12 / 479001600 := by
  have h9 := sin_taylor_upper_nine
  have h10 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t -
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) :=
    fun t ht => nonneg_of_hasDerivAt_nonneg
      (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^
        10 / 3628800))
      (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
      (fun x => by
        have hd := (Real.hasDerivAt_cos x).fun_sub
          ((((((hasDerivAt_const x (1 : ℝ)).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x)
            2).div_const 2)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 4).div_const 24)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 6).div_const 720)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 8).div_const 40320)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 10).div_const 3628800))
        have hval : -Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 +
            ((4 : ℕ) : ℝ) * x ^ (4 - 1) * 1 / 24 - ((6 : ℕ) : ℝ) * x ^ (6 - 1) * 1 / 720 +
            ((8 : ℕ) : ℝ) * x ^ (8 - 1) * 1 / 40320 - ((10 : ℕ) : ℝ) * x ^ (10 - 1) * 1 / 3628800) =
            (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x := by
              push_cast; ring
        rwa [hval] at hd)
      (by simp) h9 ht
  have h11 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t -
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800) :=
    fun t ht => nonneg_of_hasDerivAt_nonneg
      (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x
        ^ 11 / 39916800))
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^
        10 / 3628800))
      (fun x => by
        have hd := (Real.hasDerivAt_sin x).fun_sub
          ((((((hasDerivAt_id' x).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x) 3).div_const
            6)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 5).div_const 120)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 7).div_const 5040)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 9).div_const 362880)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 11).div_const 39916800))
        have hval : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6 +
            ((5 : ℕ) : ℝ) * x ^ (5 - 1) * 1 / 120 - ((7 : ℕ) : ℝ) * x ^ (7 - 1) * 1 / 5040 +
            ((9 : ℕ) : ℝ) * x ^ (9 - 1) * 1 / 362880 - ((11 : ℕ) : ℝ) * x ^ (11 - 1) * 1 /
              39916800) =
            Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 /
              3628800) := by
          push_cast; ring
        rwa [hval] at hd)
      (by simp) h10 ht
  have h12 : ∀ t, 0 ≤ t → 0 ≤
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 + t ^ 12 /
        479001600) -
      Real.cos t :=
    fun t ht => nonneg_of_hasDerivAt_nonneg
      (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
          x ^ 10 / 3628800 + x ^ 12 / 479001600) - Real.cos x)
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 +
          x ^ 9 / 362880 - x ^ 11 / 39916800))
      (fun x => by
        have hd := (((((((hasDerivAt_const x (1 : ℝ)).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x)
          2).div_const 2)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 4).div_const 24)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 6).div_const 720)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 8).div_const 40320)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 10).div_const 3628800)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 12).div_const 479001600)).fun_sub
              (Real.hasDerivAt_cos x)
        have hval : 0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 +
            ((4 : ℕ) : ℝ) * x ^ (4 - 1) * 1 / 24 - ((6 : ℕ) : ℝ) * x ^ (6 - 1) * 1 / 720 +
            ((8 : ℕ) : ℝ) * x ^ (8 - 1) * 1 / 40320 - ((10 : ℕ) : ℝ) * x ^ (10 - 1) * 1 / 3628800 +
            ((12 : ℕ) : ℝ) * x ^ (12 - 1) * 1 / 479001600 - (-Real.sin x) =
            Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 +
            x ^ 9 / 362880 - x ^ 11 / 39916800) := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h11 ht
  have h13 : ∀ t, 0 ≤ t → 0 ≤
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 + t ^ 13 /
        6227020800) -
      Real.sin t :=
    fun t ht => nonneg_of_hasDerivAt_nonneg
      (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
          x ^ 11 / 39916800 + x ^ 13 / 6227020800) - Real.sin x)
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
          x ^ 10 / 3628800 + x ^ 12 / 479001600) - Real.cos x)
      (fun x => by
        have hd := (((((((hasDerivAt_id' x).fun_sub ((HasDerivAt.pow (hasDerivAt_id' x)
          3).div_const 6)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 5).div_const 120)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 7).div_const 5040)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 9).div_const 362880)).fun_sub
            ((HasDerivAt.pow (hasDerivAt_id' x) 11).div_const 39916800)).fun_add
            ((HasDerivAt.pow (hasDerivAt_id' x) 13).div_const 6227020800)).fun_sub
              (Real.hasDerivAt_sin x)
        have hval : 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6 +
            ((5 : ℕ) : ℝ) * x ^ (5 - 1) * 1 / 120 - ((7 : ℕ) : ℝ) * x ^ (7 - 1) * 1 / 5040 +
            ((9 : ℕ) : ℝ) * x ^ (9 - 1) * 1 / 362880 - ((11 : ℕ) : ℝ) * x ^ (11 - 1) * 1 / 39916800
              +
            ((13 : ℕ) : ℝ) * x ^ (13 - 1) * 1 / 6227020800 - Real.cos x =
            (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
            x ^ 10 / 3628800 + x ^ 12 / 479001600) - Real.cos x := by push_cast; ring
        rwa [hval] at hd)
      (by simp) h12 ht
  exact ⟨sub_nonneg.mp (h11 y hy), sub_nonneg.mp (h13 y hy),
    sub_nonneg.mp (h10 y hy), sub_nonneg.mp (h12 y hy)⟩

/-! ### Fixed-Point `2^36` Arithmetic for `π`, `sin`, and `cos` -/

lemma pi_bounds_36 :
    (piLo36 : ℝ) / (TS : ℝ) < Real.pi ∧ Real.pi < (piHi36 : ℝ) / (TS : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold piLo36 piHi36 TS
  constructor <;> (push_cast; linarith)

lemma pi_div_two_bounds_36 :
    (piHalfLo36 : ℝ) / (TS : ℝ) < Real.pi / 2 ∧ Real.pi / 2 < (piHalfHi36 : ℝ) / (TS : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold piHalfLo36 piHalfHi36 TS
  constructor <;> (push_cast; linarith)

lemma ediv_bounds_real (a b : Int) (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < ((a / b : Int) : ℝ) + 1 := by
  have hmod_nn : (0 : Int) ≤ a % b := Int.emod_nonneg a (by omega)
  have hmod_lt : a % b < b := Int.emod_lt_of_pos a hb
  have hdiv : b * (a / b) + a % b = a := by linarith [Int.emod_add_mul_ediv a b]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv_r : (b : ℝ) * ((a / b : Int) : ℝ) + ((a % b : Int) : ℝ) = (a : ℝ) := by exact_mod_cast
    hdiv
  have hnn_r : (0 : ℝ) ≤ ((a % b : Int) : ℝ) := by exact_mod_cast hmod_nn
  have hlt_r : ((a % b : Int) : ℝ) < (b : ℝ) := by exact_mod_cast hmod_lt
  constructor
  · rw [le_div_iff₀ hb_pos]; linarith
  · rw [div_lt_iff₀ hb_pos]; linarith

lemma pow36_bounds {y : Int} (hy0 : 0 ≤ y) (hy1 : y ≤ TS) (k : Nat) :
    0 ≤ pow36 y k ∧ pow36 y k ≤ TS ∧
    ((y : ℝ) / (TS : ℝ)) ^ k - (k : ℝ) / (TS : ℝ) ≤ (pow36 y k : ℝ) / (TS : ℝ) ∧
    (pow36 y k : ℝ) / (TS : ℝ) ≤ ((y : ℝ) / (TS : ℝ)) ^ k := by
  have hTS : (0 : ℝ) < (TS : ℝ) := by unfold TS; norm_num
  have hTS_int : (0 : Int) < TS := by decide
  have hyr0 : 0 ≤ (y : ℝ) / (TS : ℝ) := div_nonneg (by exact_mod_cast hy0) hTS.le
  have hyr1 : (y : ℝ) / (TS : ℝ) ≤ 1 := (div_le_one hTS).mpr (by exact_mod_cast hy1)
  induction k with
  | zero =>
    unfold pow36
    have : (TS : ℝ) / (TS : ℝ) = 1 := div_self hTS.ne'
    refine ⟨by decide, le_rfl, ?_, ?_⟩ <;> simp [this]
  | succ m ih =>
    rcases ih with ⟨h0, h1, hlo, hhi⟩
    unfold pow36
    have hprod0 : 0 ≤ pow36 y m * y := mul_nonneg h0 hy0
    have hprod1 : pow36 y m * y ≤ TS * TS := mul_le_mul h1 hy1 hy0 (by decide)
    have hp0 : 0 ≤ (pow36 y m * y) / TS := Int.ediv_nonneg hprod0 (by decide)
    have hp1 : (pow36 y m * y) / TS ≤ TS := by
      have := Int.ediv_le_ediv (by decide : (0 : Int) < TS) hprod1
      simpa [Int.mul_ediv_cancel _ (by decide : TS ≠ 0)] using this
    obtain ⟨hed_le, hed_lt⟩ := ediv_bounds_real (pow36 y m * y) TS hTS_int
    have hcast : ((pow36 y m * y : Int) : ℝ) / (TS : ℝ) =
        ((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) * (TS : ℝ) := by
      push_cast; field_simp
    have hdiv_le : (((pow36 y m * y) / TS : Int) : ℝ) / (TS : ℝ) ≤
        ((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) := by
      rw [div_le_iff₀ hTS]
      linarith [hed_le, hcast]
    have hdiv_ge : ((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) - 1 / (TS : ℝ) ≤
        (((pow36 y m * y) / TS : Int) : ℝ) / (TS : ℝ) := by
      have : ((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) * (TS : ℝ) - 1 <
          (((pow36 y m * y) / TS : Int) : ℝ) := by linarith [hed_lt, hcast]
      have hdiv := (div_lt_div_iff_of_pos_right hTS).mpr this
      have hrhs : (((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) * (TS : ℝ) - 1) / (TS : ℝ) =
          ((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) - 1 / (TS : ℝ) := by
        field_simp
      linarith
    refine ⟨hp0, hp1, ?_, ?_⟩
    · rw [pow_succ]
      have hmul : (((y : ℝ) / (TS : ℝ)) ^ m - (m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) ≤
          ((pow36 y m : ℝ) / (TS : ℝ)) * ((y : ℝ) / (TS : ℝ)) :=
        mul_le_mul_of_nonneg_right hlo hyr0
      have hm_le : (m : ℝ) / (TS : ℝ) * ((y : ℝ) / (TS : ℝ)) ≤ (m : ℝ) / (TS : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg m) hTS.le) hyr1
      push_cast
      have hadd : ((m : ℝ) + 1) / (TS : ℝ) = (m : ℝ) / (TS : ℝ) + 1 / (TS : ℝ) := by ring
      linarith
    · rw [pow_succ]
      exact hdiv_le.trans (mul_le_mul_of_nonneg_right hhi hyr0)

private lemma term_div_bounds {y : Int} (hy0 : 0 ≤ y) (hy1 : y ≤ TS) (k : Nat) (d : Int) (hd : 0 <
  d) :
    ((y : ℝ) / (TS : ℝ)) ^ k / (d : ℝ) - ((k : ℝ) / (d : ℝ) + 1) / (TS : ℝ) ≤
      ((pow36 y k / d : Int) : ℝ) / (TS : ℝ) ∧
    ((pow36 y k / d : Int) : ℝ) / (TS : ℝ) ≤ ((y : ℝ) / (TS : ℝ)) ^ k / (d : ℝ) := by
  have hTS : (0 : ℝ) < (TS : ℝ) := by unfold TS; norm_num
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨_, _, hlo, hhi⟩ := pow36_bounds hy0 hy1 k
  obtain ⟨hed_le, hed_lt⟩ := ediv_bounds_real (pow36 y k) d hd
  have h1 : ((pow36 y k / d : Int) : ℝ) / (TS : ℝ) ≤ ((pow36 y k : ℝ) / (TS : ℝ)) / (d : ℝ) := by
    have := (div_le_div_iff_of_pos_right hTS).mpr hed_le
    rwa [div_right_comm] at this
  have h2 : ((pow36 y k : ℝ) / (TS : ℝ)) / (d : ℝ) - 1 / (TS : ℝ) ≤
      ((pow36 y k / d : Int) : ℝ) / (TS : ℝ) := by
    have : (pow36 y k : ℝ) / (d : ℝ) - 1 < ((pow36 y k / d : Int) : ℝ) := by linarith
    have hdiv := (div_lt_div_iff_of_pos_right hTS).mpr this
    rw [sub_div, div_right_comm] at hdiv
    linarith
  have hlo' : (((y : ℝ) / (TS : ℝ)) ^ k - (k : ℝ) / (TS : ℝ)) / (d : ℝ) ≤
      ((pow36 y k : ℝ) / (TS : ℝ)) / (d : ℝ) := (div_le_div_iff_of_pos_right hd_r).mpr hlo
  have hhi' : ((pow36 y k : ℝ) / (TS : ℝ)) / (d : ℝ) ≤ ((y : ℝ) / (TS : ℝ)) ^ k / (d : ℝ) :=
    (div_le_div_iff_of_pos_right hd_r).mpr hhi
  constructor
  · have heq : (((y : ℝ) / (TS : ℝ)) ^ k - (k : ℝ) / (TS : ℝ)) / (d : ℝ) - 1 / (TS : ℝ) =
        ((y : ℝ) / (TS : ℝ)) ^ k / (d : ℝ) - ((k : ℝ) / (d : ℝ) + 1) / (TS : ℝ) := by
      field_simp; ring
    linarith
  · exact h1.trans hhi'

lemma sinCosSmall_sound {y : Int} (hy0 : 0 ≤ y) (hy1 : y ≤ yMax36) :
    let sc := sinCosSmall y
    |Real.sin ((y : ℝ) / (TS : ℝ)) - (sc.1 : ℝ) / (TS : ℝ)| ≤ 20 / (TS : ℝ) ∧
    |Real.cos ((y : ℝ) / (TS : ℝ)) - (sc.2 : ℝ) / (TS : ℝ)| ≤ 20 / (TS : ℝ) := by
  have hTS : (0 : ℝ) < (TS : ℝ) := by unfold TS; norm_num
  have hyTS : y ≤ TS := hy1.trans (by decide)
  have hyr0 : 0 ≤ (y : ℝ) / (TS : ℝ) := div_nonneg (by exact_mod_cast hy0) hTS.le
  have hyr8 : (y : ℝ) / (TS : ℝ) ≤ 4 / 5 := by
    have : (y : ℝ) ≤ (yMax36 : ℝ) := by exact_mod_cast hy1
    unfold yMax36 at this; unfold TS; push_cast at this ⊢
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 68719476736)]
    linarith
  obtain ⟨hs_lo, hs_hi, hc_lo, hc_hi⟩ := sin_cos_taylor_bounds hyr0
  -- Connect sinCosSmall terms to pow36 y k
  have hp1 : pow36 y 1 = y := by
    change (TS * y) / TS = y
    exact Int.mul_ediv_cancel_left y (by decide)
  have hsc_eq : sinCosSmall y =
      (pow36 y 1 - pow36 y 3 / 6 + pow36 y 5 / 120 - pow36 y 7 / 5040 +
          pow36 y 9 / 362880 - pow36 y 11 / 39916800,
       TS - pow36 y 2 / 2 + pow36 y 4 / 24 - pow36 y 6 / 720 +
          pow36 y 8 / 40320 - pow36 y 10 / 3628800) := by
    have h2 : pow36 y 2 = (y * y) / TS := by change (pow36 y 1 * y) / TS = _; rw [hp1]
    have h3 : pow36 y 3 = (pow36 y 2 * y) / TS := rfl
    have h4 : pow36 y 4 = (pow36 y 3 * y) / TS := rfl
    have h5 : pow36 y 5 = (pow36 y 4 * y) / TS := rfl
    have h6 : pow36 y 6 = (pow36 y 5 * y) / TS := rfl
    have h7 : pow36 y 7 = (pow36 y 6 * y) / TS := rfl
    have h8 : pow36 y 8 = (pow36 y 7 * y) / TS := rfl
    have h9 : pow36 y 9 = (pow36 y 8 * y) / TS := rfl
    have h10 : pow36 y 10 = (pow36 y 9 * y) / TS := rfl
    have h11 : pow36 y 11 = (pow36 y 10 * y) / TS := rfl
    unfold sinCosSmall
    rw [hp1, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
  have ht2 := term_div_bounds hy0 hyTS 2 2 (by decide)
  have ht3 := term_div_bounds hy0 hyTS 3 6 (by decide)
  have ht4 := term_div_bounds hy0 hyTS 4 24 (by decide)
  have ht5 := term_div_bounds hy0 hyTS 5 120 (by decide)
  have ht6 := term_div_bounds hy0 hyTS 6 720 (by decide)
  have ht7 := term_div_bounds hy0 hyTS 7 5040 (by decide)
  have ht8 := term_div_bounds hy0 hyTS 8 40320 (by decide)
  have ht9 := term_div_bounds hy0 hyTS 9 362880 (by decide)
  have ht10 := term_div_bounds hy0 hyTS 10 3628800 (by decide)
  have ht11 := term_div_bounds hy0 hyTS 11 39916800 (by decide)
  have hrem12 : ((y : ℝ) / (TS : ℝ)) ^ 12 / 479001600 ≤ 10 / (TS : ℝ) := by
    have hp : ((y : ℝ) / (TS : ℝ)) ^ 12 ≤ (4 / 5 : ℝ) ^ 12 := pow_le_pow_left₀ hyr0 hyr8 12
    unfold TS at hp ⊢; push_cast at hp ⊢; linarith
  have hrem13 : ((y : ℝ) / (TS : ℝ)) ^ 13 / 6227020800 ≤ 1 / (TS : ℝ) := by
    have hp : ((y : ℝ) / (TS : ℝ)) ^ 13 ≤ (4 / 5 : ℝ) ^ 13 := pow_le_pow_left₀ hyr0 hyr8 13
    unfold TS at hp ⊢; push_cast at hp ⊢; linarith
  rw [hsc_eq]
  dsimp only
  have hts_div : (TS : ℝ) / (TS : ℝ) = 1 := div_self hTS.ne'
  have h1_cast : (pow36 y 1 : ℝ) / (TS : ℝ) = (y : ℝ) / (TS : ℝ) := by rw [hp1]
  have hTS_inv : (0 : ℝ) < (TS : ℝ)⁻¹ := inv_pos.mpr hTS
  constructor
  · rw [abs_le]
    push_cast
    rw [sub_div, add_div, sub_div, add_div, sub_div, h1_cast]
    norm_num at ht3 ht5 ht7 ht9 ht11
    simp only [div_eq_mul_inv] at ht3 ht5 ht7 ht9 ht11 hs_lo hs_hi hrem13 ⊢
    constructor <;> linarith [ht3.1, ht3.2, ht5.1, ht5.2, ht7.1, ht7.2, ht9.1, ht9.2, ht11.1,
      ht11.2,
      hs_lo, hs_hi, hrem13, hTS_inv]
  · rw [abs_le]
    push_cast
    rw [sub_div, add_div, sub_div, add_div, sub_div, hts_div]
    norm_num at ht2 ht4 ht6 ht8 ht10
    simp only [div_eq_mul_inv] at ht2 ht4 ht6 ht8 ht10 hc_lo hc_hi hrem12 ⊢
    constructor <;> linarith [ht2.1, ht2.2, ht4.1, ht4.2, ht6.1, ht6.2, ht8.1, ht8.2, ht10.1,
      ht10.2,
      hc_lo, hc_hi, hrem12, hTS_inv]

private lemma sin_cos_add_int_mul_pi_div_two (q : Int) (r : ℝ) :
    (q % 4 = 0 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = Real.sin r ∧
                 Real.cos (r + (q : ℝ) * (Real.pi / 2)) = Real.cos r) ∧
    (q % 4 = 1 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = Real.cos r ∧
                 Real.cos (r + (q : ℝ) * (Real.pi / 2)) = -Real.sin r) ∧
    (q % 4 = 2 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = -Real.sin r ∧
                 Real.cos (r + (q : ℝ) * (Real.pi / 2)) = -Real.cos r) ∧
    (q % 4 = 3 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = -Real.cos r ∧
                 Real.cos (r + (q : ℝ) * (Real.pi / 2)) = Real.sin r) := by
  have hdiv : q = 4 * (q / 4) + q % 4 := by omega
  have hper : ∀ m : Int, ∀ u : ℝ,
      Real.sin (u + (m : ℝ) * (2 * Real.pi)) = Real.sin u ∧
      Real.cos (u + (m : ℝ) * (2 * Real.pi)) = Real.cos u := fun m u =>
    ⟨Real.sin_add_int_mul_two_pi u m, Real.cos_add_int_mul_two_pi u m⟩
  have hrew : r + (q : ℝ) * (Real.pi / 2) =
      (r + ((q % 4 : Int) : ℝ) * (Real.pi / 2)) + ((q / 4 : Int) : ℝ) * (2 * Real.pi) := by
    have hqr : (q : ℝ) = 4 * ((q / 4 : Int) : ℝ) + ((q % 4 : Int) : ℝ) := by exact_mod_cast hdiv
    rw [hqr]; ring
  rw [hrew, (hper (q / 4) _).1, (hper (q / 4) _).2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h]; simp
  · rw [h]; simp [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  · rw [h]
    have e : r + ((2 : Int) : ℝ) * (Real.pi / 2) = r + Real.pi := by push_cast; ring
    rw [e, Real.sin_add_pi, Real.cos_add_pi]
    exact ⟨rfl, rfl⟩
  · rw [h]
    have e : r + ((3 : Int) : ℝ) * (Real.pi / 2) = (r + Real.pi) + Real.pi / 2 := by push_cast; ring
    rw [e, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi]
    exact ⟨rfl, by ring⟩

/-- Unconditional soundness of `sinCosInt` for ANY real angle `x ∈ [xLo/2^36, xHi/2^36]`. -/
theorem sinCosInt_sound {x : ℝ} {xLo xHi : Int}
    (hlo : (xLo : ℝ) / (TS : ℝ) ≤ x) (hhi : x ≤ (xHi : ℝ) / (TS : ℝ)) :
    let res := sinCosInt xLo xHi
    |Real.sin x - (res.1 : ℝ) / (TS : ℝ)| ≤ (res.2.2 : ℝ) / (TS : ℝ) ∧
    |Real.cos x - (res.2.1 : ℝ) / (TS : ℝ)| ≤ (res.2.2 : ℝ) / (TS : ℝ) := by
  have hTS : (0 : ℝ) < (TS : ℝ) := by unfold TS; norm_num
  unfold sinCosInt
  dsimp only
  set xMid : Int := (xLo + xHi) / 2
  set xRad : Int := (xHi - xLo + 1) / 2
  set q : Int := (2 * xMid + piHalfLo36) / (2 * piHalfLo36)
  set rMid : Int := xMid - q * piHalfLo36
  set y : Int := (Int.natAbs rMid : Int)
  by_cases hy : y ≤ yMax36
  · simp only [hy, ↓reduceIte]
    have hy0 : 0 ≤ y := Int.natCast_nonneg _
    obtain ⟨hs_sm, hc_sm⟩ := sinCosSmall_sound hy0 hy
    set sc := sinCosSmall y
    set sr := if rMid < 0 then -sc.1 else sc.1
    set r : ℝ := x - (q : ℝ) * (Real.pi / 2)
    have hxMid_err : |x - (xMid : ℝ) / (TS : ℝ)| ≤ (xRad : ℝ) / (TS : ℝ) := by
      have h1 : xMid - xRad ≤ xLo := by omega
      have h2 : xHi ≤ xMid + xRad := by omega
      have h1r : ((xMid : ℝ) - (xRad : ℝ)) / (TS : ℝ) ≤ (xLo : ℝ) / (TS : ℝ) := by
        gcongr; exact_mod_cast h1
      have h2r : (xHi : ℝ) / (TS : ℝ) ≤ ((xMid : ℝ) + (xRad : ℝ)) / (TS : ℝ) := by
        gcongr; exact_mod_cast h2
      rw [sub_div] at h1r
      rw [add_div] at h2r
      rw [abs_le]
      constructor <;> linarith
    have hq_err : |(q : ℝ) * (Real.pi / 2) - (q : ℝ) * (piHalfLo36 : ℝ) / (TS : ℝ)| ≤
        ((Int.natAbs q : Int) : ℝ) / (TS : ℝ) := by
      obtain ⟨hpl, hph⟩ := pi_div_two_bounds_36
      have hdiff_nn : 0 ≤ Real.pi / 2 - (piHalfLo36 : ℝ) / (TS : ℝ) := by linarith
      have hdiff_le : Real.pi / 2 - (piHalfLo36 : ℝ) / (TS : ℝ) ≤ 1 / (TS : ℝ) := by
        have : (piHalfHi36 : ℝ) = (piHalfLo36 : ℝ) + 1 := by unfold piHalfHi36 piHalfLo36; norm_num
        rw [this, add_div] at hph; linarith
      have hfac : (q : ℝ) * (Real.pi / 2) - (q : ℝ) * (piHalfLo36 : ℝ) / (TS : ℝ) =
          (q : ℝ) * (Real.pi / 2 - (piHalfLo36 : ℝ) / (TS : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hdiff_nn]
      have hqabs : |(q : ℝ)| = ((Int.natAbs q : Int) : ℝ) := by
        rcases le_or_gt 0 q with hnn | hneg
        · rw [abs_of_nonneg (by exact_mod_cast hnn)]; exact_mod_cast (Int.natAbs_of_nonneg hnn).symm
        · rw [abs_of_neg (by exact_mod_cast hneg)]
          have : (Int.natAbs q : Int) = -q := by omega
          exact_mod_cast this.symm
      rw [hqabs]
      calc ((Int.natAbs q : Int) : ℝ) * (Real.pi / 2 - (piHalfLo36 : ℝ) / (TS : ℝ))
          ≤ ((Int.natAbs q : Int) : ℝ) * (1 / (TS : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = ((Int.natAbs q : Int) : ℝ) / (TS : ℝ) := by ring
    have hr_err : |r - (rMid : ℝ) / (TS : ℝ)| ≤ ((xRad : ℝ) + ((Int.natAbs q : Int) : ℝ)) / (TS :
      ℝ) := by
      have hrew : r - (rMid : ℝ) / (TS : ℝ) =
          (x - (xMid : ℝ) / (TS : ℝ)) - ((q : ℝ) * (Real.pi / 2) - (q : ℝ) * (piHalfLo36 : ℝ) / (TS
            : ℝ)) := by
        dsimp only [r, rMid]; push_cast; ring
      rw [hrew]
      calc |(x - (xMid : ℝ) / (TS : ℝ)) - ((q : ℝ) * (Real.pi / 2) - (q : ℝ) * (piHalfLo36 : ℝ) /
        (TS : ℝ))|
          ≤ |x - (xMid : ℝ) / (TS : ℝ)| + |(q : ℝ) * (Real.pi / 2) - (q : ℝ) * (piHalfLo36 : ℝ) /
            (TS : ℝ)| :=
            abs_sub _ _
        _ ≤ (xRad : ℝ) / (TS : ℝ) + ((Int.natAbs q : Int) : ℝ) / (TS : ℝ) := add_le_add hxMid_err
          hq_err
        _ = ((xRad : ℝ) + ((Int.natAbs q : Int) : ℝ)) / (TS : ℝ) := by ring
    have hsin_r : |Real.sin r - (sr : ℝ) / (TS : ℝ)| ≤
        ((20 + xRad + Int.natAbs q : Int) : ℝ) / (TS : ℝ) := by
      have hmid : |Real.sin ((rMid : ℝ) / (TS : ℝ)) - (sr : ℝ) / (TS : ℝ)| ≤ 20 / (TS : ℝ) := by
        dsimp only [sr, y] at hs_sm ⊢
        split_ifs with hneg
        · have hyr : (rMid : ℝ) = -((Int.natAbs rMid : Int) : ℝ) := by
            have : (Int.natAbs rMid : Int) = -rMid := by omega
            exact_mod_cast (show rMid = -(Int.natAbs rMid : Int) by omega)
          rw [hyr, neg_div, Real.sin_neg]
          simp only [Int.cast_neg]
          rw [neg_div, show -Real.sin (((Int.natAbs rMid : Int) : ℝ) / (TS : ℝ)) - -((sc.1 : ℝ) /
            (TS : ℝ)) =
              -(Real.sin (((Int.natAbs rMid : Int) : ℝ) / (TS : ℝ)) - (sc.1 : ℝ) / (TS : ℝ)) by
                ring, abs_neg]
          exact hs_sm
        · have hyr : (rMid : ℝ) = ((Int.natAbs rMid : Int) : ℝ) := by
            exact_mod_cast (Int.natAbs_of_nonneg (by omega : 0 ≤ rMid)).symm
          rw [hyr]; exact hs_sm
      have hlip := Real.abs_sin_sub_sin_le r ((rMid : ℝ) / (TS : ℝ))
      have htri : |Real.sin r - (sr : ℝ) / (TS : ℝ)| ≤
          |Real.sin r - Real.sin ((rMid : ℝ) / (TS : ℝ))| +
          |Real.sin ((rMid : ℝ) / (TS : ℝ)) - (sr : ℝ) / (TS : ℝ)| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (Real.sin r - Real.sin ((rMid : ℝ) / (TS : ℝ)))
          (Real.sin ((rMid : ℝ) / (TS : ℝ)) - (sr : ℝ) / (TS : ℝ))
      simp only [Int.cast_add, Int.cast_ofNat]
      have hsum : ((20 : ℝ) + (xRad : ℝ) + ((Int.natAbs q : Int) : ℝ)) / (TS : ℝ) =
          ((xRad : ℝ) + ((Int.natAbs q : Int) : ℝ)) / (TS : ℝ) + 20 / (TS : ℝ) := by ring
      linarith
    have hcos_r : |Real.cos r - (sc.2 : ℝ) / (TS : ℝ)| ≤
        ((20 + xRad + Int.natAbs q : Int) : ℝ) / (TS : ℝ) := by
      have hmid : |Real.cos ((rMid : ℝ) / (TS : ℝ)) - (sc.2 : ℝ) / (TS : ℝ)| ≤ 20 / (TS : ℝ) := by
        dsimp only [y] at hc_sm
        by_cases hneg : rMid < 0
        · have hyr : (rMid : ℝ) = -((Int.natAbs rMid : Int) : ℝ) := by
            exact_mod_cast (show rMid = -(Int.natAbs rMid : Int) by omega)
          rw [hyr, neg_div, Real.cos_neg]; exact hc_sm
        · have hyr : (rMid : ℝ) = ((Int.natAbs rMid : Int) : ℝ) := by
            exact_mod_cast (Int.natAbs_of_nonneg (by omega : 0 ≤ rMid)).symm
          rw [hyr]; exact hc_sm
      have hlip := Real.abs_cos_sub_cos_le r ((rMid : ℝ) / (TS : ℝ))
      have htri : |Real.cos r - (sc.2 : ℝ) / (TS : ℝ)| ≤
          |Real.cos r - Real.cos ((rMid : ℝ) / (TS : ℝ))| +
          |Real.cos ((rMid : ℝ) / (TS : ℝ)) - (sc.2 : ℝ) / (TS : ℝ)| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (Real.cos r - Real.cos ((rMid : ℝ) / (TS : ℝ)))
          (Real.cos ((rMid : ℝ) / (TS : ℝ)) - (sc.2 : ℝ) / (TS : ℝ))
      simp only [Int.cast_add, Int.cast_ofNat]
      have hsum : ((20 : ℝ) + (xRad : ℝ) + ((Int.natAbs q : Int) : ℝ)) / (TS : ℝ) =
          ((xRad : ℝ) + ((Int.natAbs q : Int) : ℝ)) / (TS : ℝ) + 20 / (TS : ℝ) := by ring
      linarith
    have hx_eq : x = r + (q : ℝ) * (Real.pi / 2) := by dsimp only [r]; ring
    obtain ⟨hq0, hq1, hq2, hq3⟩ := sin_cos_add_int_mul_pi_div_two q r
    have hqmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rw [hx_eq]
    rcases hqmod with hm | hm | hm | hm
    · simp only [hm]
      rw [(hq0 hm).1, (hq0 hm).2]
      exact ⟨hsin_r, hcos_r⟩
    · simp only [hm]
      rw [(hq1 hm).1, (hq1 hm).2]
      refine ⟨hcos_r, ?_⟩
      simp only [Int.cast_neg]
      rw [neg_div, show -Real.sin r - -((sr : ℝ) / (TS : ℝ)) = -(Real.sin r - (sr : ℝ) / (TS : ℝ))
        by ring, abs_neg]
      exact hsin_r
    · simp only [hm]
      rw [(hq2 hm).1, (hq2 hm).2]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_neg]
        rw [neg_div, show -Real.sin r - -((sr : ℝ) / (TS : ℝ)) = -(Real.sin r - (sr : ℝ) / (TS :
          ℝ)) by ring, abs_neg]
        exact hsin_r
      · simp only [Int.cast_neg]
        rw [neg_div, show -Real.cos r - -((sc.2 : ℝ) / (TS : ℝ)) = -(Real.cos r - (sc.2 : ℝ) / (TS
          : ℝ)) by ring, abs_neg]
        exact hcos_r
    · simp only [hm]
      rw [(hq3 hm).1, (hq3 hm).2]
      refine ⟨?_, hsin_r⟩
      simp only [Int.cast_neg]
      rw [neg_div, show -Real.cos r - -((sc.2 : ℝ) / (TS : ℝ)) = -(Real.cos r - (sc.2 : ℝ) / (TS :
        ℝ)) by ring, abs_neg]
      exact hcos_r
  · simp only [hy, ↓reduceIte]
    have h1 : (TS : ℝ) / (TS : ℝ) = 1 := div_self hTS.ne'
    change |Real.sin x - ((0 : Int) : ℝ) / (TS : ℝ)| ≤ (TS : ℝ) / (TS : ℝ) ∧
           |Real.cos x - ((0 : Int) : ℝ) / (TS : ℝ)| ≤ (TS : ℝ) / (TS : ℝ)
    simp only [Int.cast_zero, zero_div, sub_zero, h1]
    exact ⟨Real.abs_sin_le_one x, Real.abs_cos_le_one x⟩

/-! ### Second-Order Linear Interpolation Envelope & Positive-Part Integrals -/

private lemma nonpos_of_endpoints_zero_and_deriv2_nonneg {g g' g'' : ℝ → ℝ} {a b : ℝ}
    (hga : g a = 0) (hgb : g b = 0)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g'' t) {t : ℝ} (ht : t ∈ Set.Icc a b) : g t ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hat : a < t := lt_of_le_of_ne ht.1 (fun h => by subst h; linarith)
  have htb : t < b := lt_of_le_of_ne ht.2 (fun h => by subst h; linarith)
  have hg_cont1 : ContinuousOn g (Set.Icc a t) := fun x hx =>
    (hg x ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt
  have hg_cont2 : ContinuousOn g (Set.Icc t b) := fun x hx =>
    (hg x ⟨ht.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x1, hx1, hgx1⟩ := exists_hasDerivAt_eq_slope g g' hat hg_cont1
    (fun x hx => hg x ⟨hx.1.le, hx.2.le.trans ht.2⟩)
  obtain ⟨x2, hx2, hgx2⟩ := exists_hasDerivAt_eq_slope g g' htb hg_cont2
    (fun x hx => hg x ⟨ht.1.trans hx.1.le, hx.2.le⟩)
  have h1_pos : 0 < g' x1 := by rw [hgx1, hga, sub_zero]; exact div_pos hpos (sub_pos.mpr hat)
  have h2_neg : g' x2 < 0 := by
    rw [hgx2, hgb, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (sub_pos.mpr htb)
  have hx12 : x1 < x2 := lt_trans hx1.2 hx2.1
  have hg'_cont : ContinuousOn g' (Set.Icc x1 x2) := fun x hx =>
    (hg' x ⟨hx1.1.le.trans hx.1, hx.2.trans hx2.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨x3, hx3, hgx3⟩ := exists_hasDerivAt_eq_slope g' g'' hx12 hg'_cont
    (fun x hx => hg' x ⟨hx1.1.le.trans hx.1.le, hx.2.le.trans hx2.2.le⟩)
  have h3_neg : g'' x3 < 0 := by
    rw [hgx3]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx12)
  have h3_nn := hnn x3 ⟨hx1.1.le.trans hx3.1.le, hx3.2.le.trans hx2.2.le⟩
  linarith

/-- **Second-Order Linear Interpolation Envelope**:
if $|W''(t)| \le B_2$ on $[a, b]$, then $|W(t) - L_{a,b}(t)| \le B_2(b-a)^2/8$ on $[a, b]$. -/
theorem linear_envelope_abs_le {W W' W'' : ℝ → ℝ} {a b B2 : ℝ} (hab : a < b)
    (hW : ∀ t ∈ Set.Icc a b, HasDerivAt W (W' t) t)
    (hW' : ∀ t ∈ Set.Icc a b, HasDerivAt W' (W'' t) t)
    (hB2 : ∀ t ∈ Set.Icc a b, |W'' t| ≤ B2)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |W t - (((b - t) * W a + (t - a) * W b) / (b - a))| ≤ B2 * (b - a) ^ 2 / 8 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set s := (W b - W a) / (b - a)
  have hL_eq : ∀ u, ((b - u) * W a + (u - a) * W b) / (b - a) = W a + s * (u - a) := by
    intro u; dsimp only [s]; field_simp; ring
  have hquad_le : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * t - a - b)]
  have hB2_nn : 0 ≤ B2 := (abs_nonneg (W'' a)).trans (hB2 a ⟨le_rfl, hab.le⟩)
  -- Upper bound via g1(u) = W u - (W a + s(u - a)) - (B2/2)(u - a)(b - u)
  let g1 : ℝ → ℝ := fun u => W u - (W a + s * (u - a)) - (B2 / 2) * (u - a) * (b - u)
  let g1' : ℝ → ℝ := fun u => W' u - s - (B2 / 2) * (a + b - 2 * u)
  let g1'' : ℝ → ℝ := fun u => W'' u + B2
  have hg1 : ∀ u ∈ Set.Icc a b, HasDerivAt g1 (g1' u) u := by
    intro u hu
    have hL : HasDerivAt (fun u => W a + s * (u - a)) s u := by
      have := (hasDerivAt_const u (W a)).fun_add (((hasDerivAt_id' u).sub_const a).const_mul s)
      simpa using this
    have hQ : HasDerivAt (fun u => (B2 / 2) * (u - a) * (b - u)) ((B2 / 2) * (a + b - 2 * u)) u :=
      by
      have h1 : HasDerivAt (fun u => (B2 / 2) * (u - a)) (B2 / 2) u := by
        simpa using ((hasDerivAt_id' u).sub_const a).const_mul (B2 / 2)
      have h2 : HasDerivAt (fun u => b - u) (-1) u := by
        simpa using (hasDerivAt_const u b).fun_sub (hasDerivAt_id' u)
      have h3 := h1.fun_mul h2
      have hval : B2 / 2 * (b - u) + B2 / 2 * (u - a) * -1 = B2 / 2 * (a + b - 2 * u) := by ring
      rwa [hval] at h3
    exact ((hW u hu).fun_sub hL).fun_sub hQ
  have hg1' : ∀ u ∈ Set.Icc a b, HasDerivAt g1' (g1'' u) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => W' u - s) (W'' u) u := (hW' u hu).sub_const s
    have h2 : HasDerivAt (fun u => (B2 / 2) * (a + b - 2 * u)) (-B2) u := by
      have ha : HasDerivAt (fun u => a + b - 2 * u) (-2) u := by
        have := (hasDerivAt_const u (a + b)).fun_sub ((hasDerivAt_id' u).const_mul 2)
        have hval : 0 - 2 * 1 = (-2 : ℝ) := by norm_num
        rwa [hval] at this
      have hb := ha.const_mul (B2 / 2)
      have hval : B2 / 2 * -2 = -B2 := by ring
      rwa [hval] at hb
    have h3 := h1.fun_sub h2
    have hval : W'' u - -B2 = W'' u + B2 := by ring
    rwa [hval] at h3
  have hg1_le : g1 t ≤ 0 := nonpos_of_endpoints_zero_and_deriv2_nonneg
    (by dsimp only [g1]; ring)
    (by dsimp only [g1, s]; field_simp; ring)
    hg1 hg1' (fun u hu => by linarith [(abs_le.mp (hB2 u hu)).1]) ht
  -- Lower bound via g2(u) = (W a + s(u - a)) - W u - (B2/2)(u - a)(b - u)
  let g2 : ℝ → ℝ := fun u => (W a + s * (u - a)) - W u - (B2 / 2) * (u - a) * (b - u)
  let g2' : ℝ → ℝ := fun u => s - W' u - (B2 / 2) * (a + b - 2 * u)
  let g2'' : ℝ → ℝ := fun u => -W'' u + B2
  have hg2 : ∀ u ∈ Set.Icc a b, HasDerivAt g2 (g2' u) u := by
    intro u hu
    have hL : HasDerivAt (fun u => W a + s * (u - a)) s u := by
      have := (hasDerivAt_const u (W a)).fun_add (((hasDerivAt_id' u).sub_const a).const_mul s)
      simpa using this
    have hQ : HasDerivAt (fun u => (B2 / 2) * (u - a) * (b - u)) ((B2 / 2) * (a + b - 2 * u)) u :=
      by
      have h1 : HasDerivAt (fun u => (B2 / 2) * (u - a)) (B2 / 2) u := by
        simpa using ((hasDerivAt_id' u).sub_const a).const_mul (B2 / 2)
      have h2 : HasDerivAt (fun u => b - u) (-1) u := by
        simpa using (hasDerivAt_const u b).fun_sub (hasDerivAt_id' u)
      have h3 := h1.fun_mul h2
      have hval : B2 / 2 * (b - u) + B2 / 2 * (u - a) * -1 = B2 / 2 * (a + b - 2 * u) := by ring
      rwa [hval] at h3
    exact (hL.fun_sub (hW u hu)).fun_sub hQ
  have hg2' : ∀ u ∈ Set.Icc a b, HasDerivAt g2' (g2'' u) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => s - W' u) (-W'' u) u := by
      have := (hasDerivAt_const u s).fun_sub (hW' u hu)
      simpa using this
    have h2 : HasDerivAt (fun u => (B2 / 2) * (a + b - 2 * u)) (-B2) u := by
      have ha : HasDerivAt (fun u => a + b - 2 * u) (-2) u := by
        have := (hasDerivAt_const u (a + b)).fun_sub ((hasDerivAt_id' u).const_mul 2)
        have hval : 0 - 2 * 1 = (-2 : ℝ) := by norm_num
        rwa [hval] at this
      have hb := ha.const_mul (B2 / 2)
      have hval : B2 / 2 * -2 = -B2 := by ring
      rwa [hval] at hb
    have h3 := h1.fun_sub h2
    have hval : -W'' u - -B2 = -W'' u + B2 := by ring
    rwa [hval] at h3
  have hg2_le : g2 t ≤ 0 := nonpos_of_endpoints_zero_and_deriv2_nonneg
    (by dsimp only [g2]; ring)
    (by dsimp only [g2, s]; field_simp; ring)
    hg2 hg2' (fun u hu => by linarith [(abs_le.mp (hB2 u hu)).2]) ht
  rw [hL_eq t, abs_le]
  dsimp only [g1, g2] at hg1_le hg2_le
  have hq : (B2 / 2) * (t - a) * (b - t) ≤ B2 * (b - a) ^ 2 / 8 := by
    have : (B2 / 2) * ((t - a) * (b - t)) ≤ (B2 / 2) * ((b - a) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hquad_le (by linarith)
    linarith
  constructor <;> linarith

/-- Segment integral upper bound (3 cases: negative, positive via antiderivative, or trapezoid). -/
lemma integral_max_zero_le_of_envelope {W W' W'' F : ℝ → ℝ} {a b B2 waLo waHi wbLo wbHi : ℝ}
    (hab : a < b) (hW_cont : Continuous W)
    (hF : ∀ t, HasDerivAt F (W t) t)
    (hW : ∀ t ∈ Set.Icc a b, HasDerivAt W (W' t) t)
    (hW' : ∀ t ∈ Set.Icc a b, HasDerivAt W' (W'' t) t)
    (hB2 : ∀ t ∈ Set.Icc a b, |W'' t| ≤ B2)
    (hwa : waLo ≤ W a ∧ W a ≤ waHi) (hwb : wbLo ≤ W b ∧ W b ≤ wbHi) :
    let eps := B2 * (b - a) ^ 2 / 8
    (waHi + eps ≤ 0 ∧ wbHi + eps ≤ 0 → ∫ t in a..b, max (W t) 0 = 0) ∧
    (0 ≤ waLo - eps ∧ 0 ≤ wbLo - eps → ∫ t in a..b, max (W t) 0 = F b - F a) ∧
    ∫ t in a..b, max (W t) 0 ≤ (b - a) * (max (waHi + eps) 0 + max (wbHi + eps) 0) / 2 := by
  dsimp only
  set eps := B2 * (b - a) ^ 2 / 8
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hL_upper : ∀ t ∈ Set.Icc a b,
      W t ≤ ((b - t) * waHi + (t - a) * wbHi) / (b - a) + eps := by
    intro t ht
    have henv := (abs_le.mp (linear_envelope_abs_le hab hW hW' hB2 ht)).2
    have hnum : (b - t) * W a + (t - a) * W b ≤ (b - t) * waHi + (t - a) * wbHi :=
      add_le_add (mul_le_mul_of_nonneg_left hwa.2 (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left hwb.2 (by linarith [ht.1]))
    have hdiv : ((b - t) * W a + (t - a) * W b) / (b - a) ≤
        ((b - t) * waHi + (t - a) * wbHi) / (b - a) := (div_le_div_iff_of_pos_right hba_pos).mpr
          hnum
    dsimp only [eps]; linarith
  have hL_lower : ∀ t ∈ Set.Icc a b,
      ((b - t) * waLo + (t - a) * wbLo) / (b - a) - eps ≤ W t := by
    intro t ht
    have henv := (abs_le.mp (linear_envelope_abs_le hab hW hW' hB2 ht)).1
    have hnum : (b - t) * waLo + (t - a) * wbLo ≤ (b - t) * W a + (t - a) * W b :=
      add_le_add (mul_le_mul_of_nonneg_left hwa.1 (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left hwb.1 (by linarith [ht.1]))
    have hdiv : ((b - t) * waLo + (t - a) * wbLo) / (b - a) ≤
        ((b - t) * W a + (t - a) * W b) / (b - a) := (div_le_div_iff_of_pos_right hba_pos).mpr hnum
    dsimp only [eps]; linarith
  refine ⟨fun hneg => ?_, fun hpos => ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hab.le] at ht
      have h1 := hL_upper t ht
      have h2 : ((b - t) * waHi + (t - a) * wbHi) / (b - a) + eps =
          ((b - t) * (waHi + eps) + (t - a) * (wbHi + eps)) / (b - a) := by
        field_simp; ring
      have h3 : (b - t) * (waHi + eps) + (t - a) * (wbHi + eps) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hneg.1)
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hneg.2)
      have h4 : W t ≤ 0 := by
        have := div_nonpos_of_nonpos_of_nonneg h3 hba_pos.le
        linarith
      exact max_eq_right h4
  · rw [intervalIntegral.integral_congr (g := W)]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (hW_cont.intervalIntegrable a b)
    · intro t ht
      rw [Set.uIcc_of_le hab.le] at ht
      have h1 := hL_lower t ht
      have h2 : ((b - t) * waLo + (t - a) * wbLo) / (b - a) - eps =
          ((b - t) * (waLo - eps) + (t - a) * (wbLo - eps)) / (b - a) := by
        field_simp; ring
      have h3 : 0 ≤ (b - t) * (waLo - eps) + (t - a) * (wbLo - eps) :=
        add_nonneg (mul_nonneg (by linarith [ht.2]) hpos.1)
          (mul_nonneg (by linarith [ht.1]) hpos.2)
      have h4 : 0 ≤ W t := by
        have := div_nonneg h3 hba_pos.le
        linarith
      exact max_eq_left h4
  · set ua := max (waHi + eps) 0
    set ub := max (wbHi + eps) 0
    let L : ℝ → ℝ := fun t => ((b - t) * ua + (t - a) * ub) / (b - a)
    have hpt : ∀ t ∈ Set.Icc a b, max (W t) 0 ≤ L t := by
      intro t ht
      have h1 := hL_upper t ht
      have h2 : ((b - t) * waHi + (t - a) * wbHi) / (b - a) + eps =
          ((b - t) * (waHi + eps) + (t - a) * (wbHi + eps)) / (b - a) := by
        field_simp; ring
      have hle_L : W t ≤ L t := by
        dsimp only [L]
        have hnum : (b - t) * (waHi + eps) + (t - a) * (wbHi + eps) ≤
            (b - t) * ua + (t - a) * ub :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht.2]))
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht.1]))
        have := (div_le_div_iff_of_pos_right hba_pos).mpr hnum
        linarith
      have h0_L : 0 ≤ L t := by
        dsimp only [L]
        exact div_nonneg (add_nonneg (mul_nonneg (by linarith [ht.2]) (le_max_right _ _))
          (mul_nonneg (by linarith [ht.1]) (le_max_right _ _))) hba_pos.le
      exact max_le hle_L h0_L
    have hL_cont : Continuous L := by dsimp only [L]; fun_prop
    have hmax_cont : Continuous (fun t => max (W t) 0) := by fun_prop
    have hineq : ∫ t in a..b, max (W t) 0 ≤ ∫ t in a..b, L t :=
      intervalIntegral.integral_mono_on hab.le
        (hmax_cont.intervalIntegrable a b) (hL_cont.intervalIntegrable a b) hpt
    have hL_int : ∫ t in a..b, L t = (b - a) * (ua + ub) / 2 := by
      have hd : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun t => (-(b - t) ^ 2 / 2 * ua + (t - a) ^ 2 / 2 * ub) / (b - a)) (L t) t :=
            by
        intro t _
        have h1 : HasDerivAt (fun t => b - t) (-1) t := by
          simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)
        have h2 : HasDerivAt (fun t => t - a) 1 t := (hasDerivAt_id' t).sub_const a
        have ha := (((HasDerivAt.pow h1 2).fun_neg).div_const 2).mul_const ua
        have hb := ((HasDerivAt.pow h2 2).div_const 2).mul_const ub
        have hc := (ha.fun_add hb).div_const (b - a)
        have hval : (-(((2 : ℕ) : ℝ) * (b - t) ^ (2 - 1) * -1) / 2 * ua +
            ((2 : ℕ) : ℝ) * (t - a) ^ (2 - 1) * 1 / 2 * ub) / (b - a) = L t := by
          dsimp only [L]; push_cast; ring
        rwa [hval] at hc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hL_cont.intervalIntegrable a b)]
      have hne : b - a ≠ 0 := hba_pos.ne'
      field_simp
      ring
    linarith

end Erdos36.TrigBounds
