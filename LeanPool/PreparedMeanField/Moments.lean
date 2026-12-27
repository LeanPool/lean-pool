/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedMeanField.Basic

/-!
# Deviation moments and the exact energy moment law

Candidate only. Claims only what is proved below.

The compensated site energy `compF` is a degree-six
polynomial, so the local energy of a scaled-deviation
profile is an exact polynomial in the scale `s` whose
coefficients are the deviation moments of the original
profile. That identity is the engine of this package:
mean-field iteration only rescales deviations, so the
whole energy trajectory is read off the initial moments.
No approximation, no truncation, no added number: the
coefficients are the Taylor coefficients of the merged
`compF` at the mean, with `c2 = compFpp m / 2` tying the
quadratic term to the merged convexity threshold.
-/

namespace LeanPool.PreparedMeanField

public section

open LeanPool.PreparedStability

/-- Linear Taylor coefficient of `compF` at `m`. -/
@[expose] def mfC1 (m : Rat) : Rat :=
  3 * (m - 361) ^ 5 / (2 * 19 ^ 8) - m / 2

/-- Quadratic Taylor coefficient: `compFpp m / 2`. -/
@[expose] def mfC2 (m : Rat) : Rat :=
  (15 / 4) * (m - 361) ^ 4 / 19 ^ 8 - 1 / 4

/-- Cubic Taylor coefficient of `compF` at `m`. -/
@[expose] def mfC3 (m : Rat) : Rat :=
  5 * (m - 361) ^ 3 / 19 ^ 8

/-- Quartic Taylor coefficient of `compF` at `m`. -/
@[expose] def mfC4 (m : Rat) : Rat :=
  15 * (m - 361) ^ 2 / (4 * 19 ^ 8)

/-- Quintic Taylor coefficient of `compF` at `m`. -/
@[expose] def mfC5 (m : Rat) : Rat :=
  3 * (m - 361) / (2 * 19 ^ 8)

/-- Sextic Taylor coefficient of `compF`, independent
of `m`. -/
@[expose] def mfC6 : Rat :=
  1 / (4 * 19 ^ 8)

theorem mfC2_eq (m : Rat) : mfC2 m = compFpp m / 2 := by
  unfold mfC2 compFpp DensityGradient.compFpp
  grind

theorem mfC4_nonneg (m : Rat) : 0 ≤ mfC4 m := by
  unfold mfC4
  have h : 0 ≤ (m - 361) ^ 2 := by
    have := sq_nonneg' (m - 361); grind
  grind

theorem mfC6_pos : 0 < mfC6 := by
  unfold mfC6; grind

/-- Pointwise Taylor expansion of the merged site energy
about a reference density. Exact polynomial identity. -/
theorem compF_expand (S0 m d : Rat) :
    compF S0 (m + d)
      = compF S0 m + mfC1 m * d + mfC2 m * d ^ 2
        + mfC3 m * d ^ 3 + mfC4 m * d ^ 4
        + mfC5 m * d ^ 5 + mfC6 * d ^ 6 := by
  unfold compF DensityGradient.compF mfC1 mfC2 mfC3 mfC4 mfC5 mfC6
  grind

theorem mul_pow' (s d : Rat) :
    ∀ k : Nat, (s * d) ^ k = s ^ k * d ^ k
  | 0 => by grind
  | k + 1 => by
      have ih := mul_pow' s d k
      grind

theorem geomPow_eq_pow (r : Rat) :
    ∀ n : Nat, geomPow r n = r ^ n
  | 0 => by simp [geomPow_zero]
  | n + 1 => by
      rw [geomPow_succ, geomPow_eq_pow r n]
      grind

/-- Moments scale exactly under deviation scaling. -/
theorem mfMoment_map_deviation (k : Nat) (m s : Rat) :
    ∀ xs : List Rat,
      mfMoment k m
          (xs.map (fun x => m + s * (x - m)))
        = s ^ k * mfMoment k m xs
  | [] => by show (0 : Rat) = s ^ k * 0; grind
  | x :: xs => by
      have ih := mfMoment_map_deviation k m s xs
      simp only [List.map_cons]
      show (m + s * (x - m) - m) ^ k
            + mfMoment k m
              (xs.map (fun x => m + s * (x - m)))
          = s ^ k * ((x - m) ^ k + mfMoment k m xs)
      rw [ih, show m + s * (x - m) - m = s * (x - m) by grind,
        mul_pow']
      grind

/-- First moment about a reference is sum minus length
times reference: the merged deviation sum. -/
theorem mfMoment_one_eq (m : Rat) :
    ∀ xs : List Rat,
      mfMoment 1 m xs = stabSum xs - (xs.length : Rat) * m
  | [] => by show (0 : Rat) = 0 - ((0 : Nat) : Rat) * m; grind
  | x :: xs => by
      have ih := mfMoment_one_eq m xs
      simp only [List.length_cons]
      show (x - m) ^ 1 + mfMoment 1 m xs
          = (x + stabSum xs)
            - ((xs.length + 1 : Nat) : Rat) * m
      rw [ih]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

/-- First moment about the mean vanishes, empty profile
included. -/
theorem mfMoment_one_mean (xs : List Rat) :
    mfMoment 1 (mfMean xs) xs = 0 := by
  rw [mfMoment_one_eq]
  by_cases h : xs = []
  · subst h
    show stabSum ([] : List Rat)
        - (([] : List Rat).length : Rat) * mfMean [] = 0
    rw [mfMean_nil]
    show (0 : Rat) - ((0 : Nat) : Rat) * 0 = 0
    grind
  · have hlen : (xs.length : Rat) ≠ 0 := by
      have := length_pos_of_ne_nil' h
      grind
    have hmean : (xs.length : Rat) * mfMean xs = stabSum xs := by
      unfold mfMean; grind
    grind

/-- Second moment is nonnegative. -/
theorem mfMoment_two_nonneg (m : Rat) :
    ∀ xs : List Rat, 0 ≤ mfMoment 2 m xs
  | [] => by show (0 : Rat) ≤ 0; grind
  | x :: xs => by
      have ih := mfMoment_two_nonneg m xs
      show 0 ≤ (x - m) ^ 2 + mfMoment 2 m xs
      have h : 0 ≤ (x - m) ^ 2 := by
        have := sq_nonneg' (x - m); grind
      grind

/-- Second moment vanishes exactly on the uniform
profile at the reference density. -/
theorem mfMoment_two_eq_zero_iff (m : Rat) :
    ∀ xs : List Rat,
      mfMoment 2 m xs = 0 ↔ ∀ x ∈ xs, x = m
  | [] => by
      constructor
      · intro _ x hx; cases hx
      · intro _; rfl
  | x :: xs => by
      have ih := mfMoment_two_eq_zero_iff m xs
      constructor
      · intro h y hy
        have hnn := mfMoment_two_nonneg m xs
        have hsq : 0 ≤ (x - m) ^ 2 := by
          have := sq_nonneg' (x - m); grind
        have hsum : (x - m) ^ 2 + mfMoment 2 m xs = 0 := h
        have hx : (x - m) ^ 2 = 0 := by grind
        have htail : mfMoment 2 m xs = 0 := by grind
        have hxm : x = m := by grind
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxm
        · exact ih.mp htail y hy'
      · intro h
        have hx : x = m := h x List.mem_cons_self
        have htail : mfMoment 2 m xs = 0 :=
          ih.mpr (fun y hy => h y (List.mem_cons_of_mem x hy))
        show (x - m) ^ 2 + mfMoment 2 m xs = 0
        rw [hx, htail]; grind

/-- General exact energy moment law about any reference,
first moment included. -/
theorem stabLocal_map_deviation (S0 m s : Rat) :
    ∀ xs : List Rat,
      stabLocal S0 (xs.map (fun x => m + s * (x - m)))
        = (xs.length : Rat) * compF S0 m
          + mfC1 m * s * mfMoment 1 m xs
          + mfC2 m * s ^ 2 * mfMoment 2 m xs
          + mfC3 m * s ^ 3 * mfMoment 3 m xs
          + mfC4 m * s ^ 4 * mfMoment 4 m xs
          + mfC5 m * s ^ 5 * mfMoment 5 m xs
          + mfC6 * s ^ 6 * mfMoment 6 m xs
  | [] => by
      show (0 : Rat)
          = ((0 : Nat) : Rat) * compF S0 m
            + mfC1 m * s * 0 + mfC2 m * s ^ 2 * 0
            + mfC3 m * s ^ 3 * 0 + mfC4 m * s ^ 4 * 0
            + mfC5 m * s ^ 5 * 0 + mfC6 * s ^ 6 * 0
      grind
  | x :: xs => by
      have ih := stabLocal_map_deviation S0 m s xs
      simp only [List.map_cons, List.length_cons]
      show compF S0 (m + s * (x - m))
            + stabLocal S0 (xs.map (fun x => m + s * (x - m)))
          = ((xs.length + 1 : Nat) : Rat) * compF S0 m
            + mfC1 m * s * ((x - m) ^ 1 + mfMoment 1 m xs)
            + mfC2 m * s ^ 2 * ((x - m) ^ 2 + mfMoment 2 m xs)
            + mfC3 m * s ^ 3 * ((x - m) ^ 3 + mfMoment 3 m xs)
            + mfC4 m * s ^ 4 * ((x - m) ^ 4 + mfMoment 4 m xs)
            + mfC5 m * s ^ 5 * ((x - m) ^ 5 + mfMoment 5 m xs)
            + mfC6 * s ^ 6 * ((x - m) ^ 6 + mfMoment 6 m xs)
      rw [ih, compF_expand S0 m (s * (x - m))]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]
      grind

/-- Main 4: moment scaling. Every deviation moment of
the iterate is the initial moment times the exact power
of the deviation scale; first moment about the mean is
zero at every step; second moment is nonnegative and
vanishes exactly on the uniform profile. -/
theorem moment_scaling (t : Rat) (xs : List Rat) (n k : Nat) :
    mfMoment k (mfMean xs) (mfIter t n xs)
        = geomPow (1 - t) n ^ k * mfMoment k (mfMean xs) xs
      ∧ mfMoment 1 (mfMean xs) (mfIter t n xs) = 0
      ∧ 0 ≤ mfMoment 2 (mfMean xs) xs
      ∧ (mfMoment 2 (mfMean xs) xs = 0
          ↔ ∀ x ∈ xs, x = mfMean xs) := by
  refine ⟨?_, ?_, mfMoment_two_nonneg _ xs,
    mfMoment_two_eq_zero_iff _ xs⟩
  · rw [mfIter_closed_form, mfMoment_map_deviation]
  · have h := mfMoment_one_mean (mfIter t n xs)
    rwa [mfIter_mean] at h

/-- Main 5: exact energy moment law. The local energy of
every iterate is the uniform energy plus the moment
polynomial in the deviation scale `(1 - t)^n`, with
quadratic coefficient `compFpp (mean) / 2`. No linear
term: the first moment about the mean vanishes. -/
theorem energy_moment_law (S0 t : Rat) (xs : List Rat) (n : Nat) :
    stabLocal S0 (mfIter t n xs)
        = (xs.length : Rat) * compF S0 (mfMean xs)
          + mfC2 (mfMean xs) * geomPow (1 - t) n ^ 2
            * mfMoment 2 (mfMean xs) xs
          + mfC3 (mfMean xs) * geomPow (1 - t) n ^ 3
            * mfMoment 3 (mfMean xs) xs
          + mfC4 (mfMean xs) * geomPow (1 - t) n ^ 4
            * mfMoment 4 (mfMean xs) xs
          + mfC5 (mfMean xs) * geomPow (1 - t) n ^ 5
            * mfMoment 5 (mfMean xs) xs
          + mfC6 * geomPow (1 - t) n ^ 6
            * mfMoment 6 (mfMean xs) xs
      ∧ mfC2 (mfMean xs) = compFpp (mfMean xs) / 2 := by
  refine ⟨?_, mfC2_eq _⟩
  rw [mfIter_closed_form, stabLocal_map_deviation,
    mfMoment_one_mean]
  grind

end
end LeanPool.PreparedMeanField
