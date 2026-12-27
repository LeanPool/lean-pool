/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedMeanField.Moments

/-!
# Chain energy law and the symmetric threshold

Candidate only. Claims only what is proved below.

Mean-field iteration rescales every deviation by the same
factor, so adjacent jumps rescale by that factor and the
merged bond coupling rescales by its square. The full
chain energy of every iterate is therefore the uniform
energy plus an exact polynomial in the deviation scale,
whose quadratic coefficient is half the second derivative
at the mean times the second deviation moment, plus half the
coupling times the sum of squared adjacent jumps.

For symmetric profiles (the third and fifth deviation moments
vanish) the energy change factors exactly: scale squared minus
one, times a bracket built from the even moments. The sign of
the bracket gives the exact local-energy trichotomy when the
squared deviation scale is strictly below one. In the convex
region the bracket is nonnegative and averaging dissipates,
with strict decrease under positive curvature and positive
second moment. Inside the concave band, the displayed
fourth- and sixth-moment bound makes the bracket negative and
averaging strictly raises the local energy relative to the
initial profile.
At rates `0 < t ≤ 1` and times `n ≥ 1`, the pair at mean `361`
has greater local energy than its initial value, and the pair
at mean `177` has lower local energy than its initial value.
The closed-form orbit tends to the uniform mean in both cases,
and reaches it in one step at unit rate. At unit rate and from
step one onward, local and chain energies equal the uniform
baseline, coupling energy is zero, and the second moment is zero.
-/

namespace LeanPool.PreparedMeanField

public section

open LeanPool.PreparedStability

/-- Sum of squared adjacent jumps. -/
@[expose] def mfJumpSq : List Rat → Rat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * (b - a) + mfJumpSq (b :: rest)

/-- Symmetric profile: odd deviation moments about the
mean vanish. -/
@[expose] def mfSymmetric (xs : List Rat) : Prop :=
  mfMoment 3 (mfMean xs) xs = 0
    ∧ mfMoment 5 (mfMean xs) xs = 0

theorem mul_pos_iff_of_pos {a b : Rat} (ha : 0 < a) :
    0 < a * b ↔ 0 < b := by
  constructor
  · intro h
    by_cases hb : 0 < b
    · exact hb
    · have hnn : 0 ≤ a * (-b) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
  · intro hb
    exact Rat.mul_pos ha hb

theorem mul_eq_zero_iff_of_pos {a b : Rat} (ha : 0 < a) :
    a * b = 0 ↔ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · exact hb
    · by_cases hb2 : 0 < b
      · have := Rat.mul_pos ha hb2
        grind
      · have hnn : 0 < a * (-b) :=
          Rat.mul_pos ha (by grind)
        grind
  · intro hb
    rw [hb]; grind

theorem mfJumpSq_nonneg :
    ∀ xs : List Rat, 0 ≤ mfJumpSq xs
  | [] => by show (0 : Rat) ≤ 0; grind
  | [_] => by show (0 : Rat) ≤ 0; grind
  | a :: b :: rest => by
      have ih := mfJumpSq_nonneg (b :: rest)
      show 0 ≤ (b - a) * (b - a) + mfJumpSq (b :: rest)
      have h := sq_nonneg' (b - a)
      grind

/-- Merged coupling is half the coupling constant times
the squared-jump sum. -/
theorem stabCoupling_eq (kappa : Rat) :
    ∀ xs : List Rat,
      stabCoupling kappa xs = kappa / 2 * mfJumpSq xs
  | [] => by show (0 : Rat) = kappa / 2 * 0; grind
  | [_] => by show (0 : Rat) = kappa / 2 * 0; grind
  | a :: b :: rest => by
      have ih := stabCoupling_eq kappa (b :: rest)
      show kappa / 2 * ((b - a) * (b - a))
            + stabCoupling kappa (b :: rest)
          = kappa / 2
            * ((b - a) * (b - a) + mfJumpSq (b :: rest))
      rw [ih]; grind

/-- Squared jumps scale by the square of the deviation
scale, about any reference. -/
theorem mfJumpSq_map_deviation (m s : Rat) :
    ∀ xs : List Rat,
      mfJumpSq (xs.map (fun x => m + s * (x - m)))
        = s * s * mfJumpSq xs
  | [] => by show (0 : Rat) = s * s * 0; grind
  | [_] => by
      simp only [List.map_cons, List.map_nil]
      show (0 : Rat) = s * s * 0; grind
  | a :: b :: rest => by
      have ih := mfJumpSq_map_deviation m s (b :: rest)
      simp only [List.map_cons]
      show ((m + s * (b - m)) - (m + s * (a - m)))
            * ((m + s * (b - m)) - (m + s * (a - m)))
          + mfJumpSq ((b :: rest).map (fun x => m + s * (x - m)))
        = s * s * ((b - a) * (b - a) + mfJumpSq (b :: rest))
      rw [ih]; grind

theorem mfMoment_four_nonneg (m : Rat) :
    ∀ xs : List Rat, 0 ≤ mfMoment 4 m xs
  | [] => by show (0 : Rat) ≤ 0; grind
  | x :: xs => by
      have ih := mfMoment_four_nonneg m xs
      show 0 ≤ (x - m) ^ 4 + mfMoment 4 m xs
      have h : 0 ≤ (x - m) ^ 4 := by
        have h1 := sq_nonneg' ((x - m) * (x - m))
        grind
      grind

theorem mfMoment_six_nonneg (m : Rat) :
    ∀ xs : List Rat, 0 ≤ mfMoment 6 m xs
  | [] => by show (0 : Rat) ≤ 0; grind
  | x :: xs => by
      have ih := mfMoment_six_nonneg m xs
      show 0 ≤ (x - m) ^ 6 + mfMoment 6 m xs
      have h : 0 ≤ (x - m) ^ 6 := by
        have h1 := sq_nonneg' ((x - m) ^ 3)
        grind
      grind

/-- Deviation scale squared is below one inside the
contraction regime, from the first step on. -/
theorem geomPow_sq_lt_one {t : Rat} (h0 : 0 < t) (h1 : t ≤ 1)
    {n : Nat} (hn : 1 ≤ n) :
    geomPow (1 - t) n * geomPow (1 - t) n < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [geomPow_succ]
  have hr0 : (0 : Rat) ≤ 1 - t := by grind
  have hr1 : 1 - t < 1 := by grind
  have hg0 : 0 ≤ geomPow (1 - t) k :=
    geomPow_nonneg hr0 k
  have hg1 : geomPow (1 - t) k ≤ 1 :=
    geomPow_le_one hr0 (by grind) k
  have hle : (1 - t) * geomPow (1 - t) k ≤ 1 - t := by
    have := Rat.mul_le_mul_of_nonneg_left hg1 hr0
    grind
  have hnn : 0 ≤ (1 - t) * geomPow (1 - t) k :=
    Rat.mul_nonneg hr0 hg0
  have hsq : (1 - t) * geomPow (1 - t) k
        * ((1 - t) * geomPow (1 - t) k)
      ≤ (1 - t) * geomPow (1 - t) k * 1 :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hnn
  grind

/-- Symmetric energy difference, factored exactly. -/
theorem symmetric_energy_diff (S0 t : Rat) (xs : List Rat)
    (n : Nat) (hsym : mfSymmetric xs) :
    stabLocal S0 (mfIter t n xs) - stabLocal S0 xs
      = (geomPow (1 - t) n * geomPow (1 - t) n - 1)
        * (mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1)) := by
  have hn := (energy_moment_law S0 t xs n).1
  have h0 := (energy_moment_law S0 t xs 0).1
  rw [mfIter_zero, geomPow_zero] at h0
  obtain ⟨h3, h5⟩ := hsym
  rw [hn, h0, h3, h5]
  grind

private theorem coupling_scaling_eq (kappa t : Rat) (xs : List Rat)
    (n : Nat) :
    stabCoupling kappa (mfIter t n xs)
        = geomPow (1 - t) n * geomPow (1 - t) n
          * stabCoupling kappa xs := by
  rw [mfIter_closed_form, stabCoupling_eq,
    mfJumpSq_map_deviation, stabCoupling_eq]
  grind


/-- The quadratic coefficient of the chain energy is half the second derivative at the mean
times the second deviation moment plus half the coupling times the sum of squared jumps. -/
theorem chain_energy_moment_law (S0 kappa t : Rat)
    (xs : List Rat) (n : Nat) :
    stabChainEnergy S0 kappa (mfIter t n xs)
        = (xs.length : Rat) * compF S0 (mfMean xs)
          + (mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
              + kappa / 2 * mfJumpSq xs)
            * geomPow (1 - t) n ^ 2
          + mfC3 (mfMean xs) * geomPow (1 - t) n ^ 3
            * mfMoment 3 (mfMean xs) xs
          + mfC4 (mfMean xs) * geomPow (1 - t) n ^ 4
            * mfMoment 4 (mfMean xs) xs
          + mfC5 (mfMean xs) * geomPow (1 - t) n ^ 5
            * mfMoment 5 (mfMean xs) xs
          + mfC6 * geomPow (1 - t) n ^ 6
            * mfMoment 6 (mfMean xs) xs := by
  have hlocal := (energy_moment_law S0 t xs n).1
  have hcoup : stabCoupling kappa (mfIter t n xs)
      = kappa / 2 * (geomPow (1 - t) n * geomPow (1 - t) n
          * mfJumpSq xs) := by
    rw [coupling_scaling_eq, stabCoupling_eq]
    grind
  unfold stabChainEnergy
  rw [hlocal, hcoup]
  grind

/-- Main 7: coupling scaling. Bond energy of the iterate
is the initial bond energy times the squared deviation
scale, at every coupling sign; at nonnegative coupling
inside the contraction regime it does not increase. -/
theorem coupling_scaling (kappa t : Rat) (xs : List Rat)
    (n : Nat) :
    stabCoupling kappa (mfIter t n xs)
        = geomPow (1 - t) n * geomPow (1 - t) n
          * stabCoupling kappa xs
      ∧ (0 ≤ kappa → 0 < t → t ≤ 1 → 1 ≤ n →
          stabCoupling kappa (mfIter t n xs)
            ≤ stabCoupling kappa xs) := by
  constructor
  · exact coupling_scaling_eq kappa t xs n
  · intro hk h0 h1 hn
    have hscale := geomPow_sq_lt_one h0 h1 hn
    have hcoup : 0 ≤ stabCoupling kappa xs := by
      rw [stabCoupling_eq]
      have hj := mfJumpSq_nonneg xs
      have hk2 : (0 : Rat) ≤ kappa / 2 := by grind
      exact Rat.mul_nonneg hk2 hj
    rw [coupling_scaling_eq]
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (by grind : geomPow (1 - t) n * geomPow (1 - t) n ≤ 1)
      hcoup
    grind

/-- For a symmetric profile and squared deviation scale below one, the sign of the
even-moment bracket gives the exact local energy comparison with the initial profile. -/
theorem symmetric_threshold (S0 t : Rat) (xs : List Rat)
    (n : Nat) (hsym : mfSymmetric xs)
    (hu : geomPow (1 - t) n * geomPow (1 - t) n < 1) :
    (stabLocal S0 (mfIter t n xs) < stabLocal S0 xs
        ↔ 0 < mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1))
      ∧ (stabLocal S0 (mfIter t n xs) = stabLocal S0 xs
        ↔ mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1) = 0)
      ∧ (stabLocal S0 xs < stabLocal S0 (mfIter t n xs)
        ↔ mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1) < 0) := by
  have hdiff := symmetric_energy_diff S0 t xs n hsym
  have hpos : (0 : Rat)
      < 1 - geomPow (1 - t) n * geomPow (1 - t) n := by
    grind
  have hdiff' : stabLocal S0 xs - stabLocal S0 (mfIter t n xs)
      = (1 - geomPow (1 - t) n * geomPow (1 - t) n)
        * (mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1)) := by
    grind
  have hsign := mul_pos_iff_of_pos hpos
    (b := mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1))
  have heq := mul_eq_zero_iff_of_pos hpos
    (b := mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1))
  constructor
  · constructor
    · intro h
      apply hsign.mp
      grind
    · intro h
      have := hsign.mpr h
      grind
  constructor
  · constructor
    · intro h
      apply heq.mp
      grind
    · intro h
      have := heq.mpr h
      grind
  · constructor
    · intro h
      by_cases hb : mfC2 (mfMean xs)
            * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1) < 0
      · exact hb
      · have hnn : 0 ≤ (1 - geomPow (1 - t) n
              * geomPow (1 - t) n)
            * (mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1)) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
    · intro h
      have hneg : 0 < (1 - geomPow (1 - t) n
              * geomPow (1 - t) n)
            * (- (mfC2 (mfMean xs) * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1))) :=
        Rat.mul_pos hpos (by grind)
      grind

/-- Main 9: convex dissipation. Symmetric profile with
mean in the convex region (`compFpp mean ≥ 0`, in
particular mean at most `177` or at least `545` by the
merged bounds): averaging does not raise local energy,
and strictly lowers it when the mean is strictly convex,
the profile is nonuniform, and the scale has contracted. -/
theorem convex_dissipation (S0 t : Rat) (xs : List Rat)
    (n : Nat) (hsym : mfSymmetric xs)
    (hconv : 0 ≤ compFpp (mfMean xs))
    (hu : geomPow (1 - t) n * geomPow (1 - t) n < 1) :
    stabLocal S0 (mfIter t n xs) ≤ stabLocal S0 xs
      ∧ (0 < compFpp (mfMean xs)
          → 0 < mfMoment 2 (mfMean xs) xs
          → stabLocal S0 (mfIter t n xs)
            < stabLocal S0 xs) := by
  have hc2 : 0 ≤ mfC2 (mfMean xs) := by
    rw [mfC2_eq]; grind
  have hm2 := mfMoment_two_nonneg (mfMean xs) xs
  have hm4 := mfMoment_four_nonneg (mfMean xs) xs
  have hm6 := mfMoment_six_nonneg (mfMean xs) xs
  have hc4 := mfC4_nonneg (mfMean xs)
  have hc6 := mfC6_pos
  have hu0 : 0 ≤ geomPow (1 - t) n * geomPow (1 - t) n :=
    sq_nonneg' _
  have hu4 : 0 ≤ geomPow (1 - t) n * geomPow (1 - t) n
      * (geomPow (1 - t) n * geomPow (1 - t) n) :=
    sq_nonneg' _
  have h2 : 0 ≤ mfC4 (mfMean xs)
      * mfMoment 4 (mfMean xs) xs
      * (geomPow (1 - t) n * geomPow (1 - t) n + 1) := by
    apply Rat.mul_nonneg _ (by grind)
    exact Rat.mul_nonneg hc4 hm4
  have h3 : 0 ≤ mfC6 * mfMoment 6 (mfMean xs) xs
      * (geomPow (1 - t) n * geomPow (1 - t) n
          * (geomPow (1 - t) n * geomPow (1 - t) n)
        + geomPow (1 - t) n * geomPow (1 - t) n + 1) := by
    apply Rat.mul_nonneg _ (by grind)
    exact Rat.mul_nonneg (by grind) hm6
  have hbracket : 0 ≤ mfC2 (mfMean xs)
        * mfMoment 2 (mfMean xs) xs
      + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
        * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
      + mfC6 * mfMoment 6 (mfMean xs) xs
        * (geomPow (1 - t) n * geomPow (1 - t) n
            * (geomPow (1 - t) n * geomPow (1 - t) n)
          + geomPow (1 - t) n * geomPow (1 - t) n + 1) := by
    have h1 : 0 ≤ mfC2 (mfMean xs)
        * mfMoment 2 (mfMean xs) xs :=
      Rat.mul_nonneg hc2 hm2
    grind
  have hthresh := symmetric_threshold S0 t xs n hsym hu
  constructor
  · by_cases hlt : stabLocal S0 (mfIter t n xs)
        < stabLocal S0 xs
    · grind
    · have heq := hthresh.2.1
      have hnot : ¬ (mfC2 (mfMean xs)
            * mfMoment 2 (mfMean xs) xs
          + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
          + mfC6 * mfMoment 6 (mfMean xs) xs
            * (geomPow (1 - t) n * geomPow (1 - t) n
                * (geomPow (1 - t) n * geomPow (1 - t) n)
              + geomPow (1 - t) n * geomPow (1 - t) n + 1)
            < 0) := by grind
      have hnot' : ¬ stabLocal S0 xs
          < stabLocal S0 (mfIter t n xs) := by
        intro hcontra
        exact hnot (hthresh.2.2.mp hcontra)
      grind
  · intro hstrict hm2pos
    apply hthresh.1.mpr
    have hc2pos : 0 < mfC2 (mfMean xs) := by
      rw [mfC2_eq]; grind
    have h1 : 0 < mfC2 (mfMean xs)
        * mfMoment 2 (mfMean xs) xs :=
      Rat.mul_pos hc2pos hm2pos
    grind

/-- Main 10: spinodal anti-dissipation. Symmetric
profile whose even-moment bracket is dominated by the
negative quadratic term: averaging strictly raises the
local energy. The stated smallness condition is exact
sufficient, with the scale factors bounded by their
values at scale one. -/
theorem spinodal_antidissipation (S0 t : Rat) (xs : List Rat)
    (n : Nat) (hsym : mfSymmetric xs)
    (hu : geomPow (1 - t) n * geomPow (1 - t) n < 1)
    (hsmall : 2 * (mfC4 (mfMean xs)
          * mfMoment 4 (mfMean xs) xs)
        + 3 * (mfC6 * mfMoment 6 (mfMean xs) xs)
      < - (mfC2 (mfMean xs)
          * mfMoment 2 (mfMean xs) xs)) :
    stabLocal S0 xs < stabLocal S0 (mfIter t n xs) := by
  have hm4 := mfMoment_four_nonneg (mfMean xs) xs
  have hm6 := mfMoment_six_nonneg (mfMean xs) xs
  have hc4 := mfC4_nonneg (mfMean xs)
  have hc6 := mfC6_pos
  have hu0 : 0 ≤ geomPow (1 - t) n * geomPow (1 - t) n :=
    sq_nonneg' _
  have hu4 : 0 ≤ geomPow (1 - t) n * geomPow (1 - t) n
      * (geomPow (1 - t) n * geomPow (1 - t) n) :=
    sq_nonneg' _
  have h2 : 0 ≤ mfC4 (mfMean xs)
      * mfMoment 4 (mfMean xs) xs
      * (geomPow (1 - t) n * geomPow (1 - t) n + 1) := by
    apply Rat.mul_nonneg _ (by grind)
    exact Rat.mul_nonneg hc4 hm4
  have h3 : 0 ≤ mfC6 * mfMoment 6 (mfMean xs) xs
      * (geomPow (1 - t) n * geomPow (1 - t) n
          * (geomPow (1 - t) n * geomPow (1 - t) n)
        + geomPow (1 - t) n * geomPow (1 - t) n + 1) := by
    apply Rat.mul_nonneg _ (by grind)
    exact Rat.mul_nonneg (by grind) hm6
  have hbracket : mfC2 (mfMean xs)
        * mfMoment 2 (mfMean xs) xs
      + mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
        * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
      + mfC6 * mfMoment 6 (mfMean xs) xs
        * (geomPow (1 - t) n * geomPow (1 - t) n
            * (geomPow (1 - t) n * geomPow (1 - t) n)
          + geomPow (1 - t) n * geomPow (1 - t) n + 1) < 0 := by
    have h4nn : 0 ≤ mfC4 (mfMean xs)
        * mfMoment 4 (mfMean xs) xs :=
      Rat.mul_nonneg hc4 hm4
    have h6nn : 0 ≤ mfC6 * mfMoment 6 (mfMean xs) xs :=
      Rat.mul_nonneg (by grind) hm6
    have hb4 : mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs
          * (geomPow (1 - t) n * geomPow (1 - t) n + 1)
        ≤ mfC4 (mfMean xs) * mfMoment 4 (mfMean xs) xs * 2 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) h4nn
    have hu2 : geomPow (1 - t) n * geomPow (1 - t) n
          * (geomPow (1 - t) n * geomPow (1 - t) n) ≤ 1 := by
      have hmul := Rat.mul_le_mul_of_nonneg_left
        (by grind : geomPow (1 - t) n * geomPow (1 - t) n ≤ 1)
        hu0
      grind
    have hb6 : mfC6 * mfMoment 6 (mfMean xs) xs
          * (geomPow (1 - t) n * geomPow (1 - t) n
              * (geomPow (1 - t) n * geomPow (1 - t) n)
            + geomPow (1 - t) n * geomPow (1 - t) n + 1)
        ≤ mfC6 * mfMoment 6 (mfMean xs) xs * 3 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) h6nn
    grind
  exact (symmetric_threshold S0 t xs n hsym hu).2.2.mpr
    hbracket

theorem mfSymmetric_pair_361 : mfSymmetric [362, 360] := by
  have hmean : mfMean [362, 360] = 361 := by
    show (362 + (360 + 0)) / ((2 : Nat) : Rat) = 361
    grind
  unfold mfSymmetric
  rw [hmean]
  constructor
  · show (362 - 361) ^ 3 + ((360 - 361) ^ 3 + 0) = 0
    grind
  · show (362 - 361) ^ 5 + ((360 - 361) ^ 5 + 0) = 0
    grind

theorem mfSymmetric_pair_177 : mfSymmetric [178, 176] := by
  have hmean : mfMean [178, 176] = 177 := by
    show (178 + (176 + 0)) / ((2 : Nat) : Rat) = 177
    grind
  unfold mfSymmetric
  rw [hmean]
  constructor
  · show (178 - 177) ^ 3 + ((176 - 177) ^ 3 + 0) = 0
    grind
  · show (178 - 177) ^ 5 + ((176 - 177) ^ 5 + 0) = 0
    grind

/-- For `0 < t ≤ 1` and `n ≥ 1`, the pair at concave mean `361` has greater local energy
than its initial value. Its orbit tends to the uniform mean. -/
theorem witness_361_antidissipates (S0 t : Rat) (n : Nat)
    (h0 : 0 < t) (h1 : t ≤ 1) (hn : 1 ≤ n) :
    stabLocal S0 [362, 360]
      < stabLocal S0 (mfIter t n [362, 360]) := by
  apply spinodal_antidissipation S0 t [362, 360] n
    mfSymmetric_pair_361 (geomPow_sq_lt_one h0 h1 hn)
  have hmean : mfMean [362, 360] = 361 := by
    show (362 + (360 + 0)) / ((2 : Nat) : Rat) = 361
    grind
  rw [hmean]
  have hm2 : mfMoment 2 361 [362, 360] = 2 := by
    show (362 - 361) ^ 2 + ((360 - 361) ^ 2 + 0) = 2
    grind
  have hm4 : mfMoment 4 361 [362, 360] = 2 := by
    show (362 - 361) ^ 4 + ((360 - 361) ^ 4 + 0) = 2
    grind
  have hm6 : mfMoment 6 361 [362, 360] = 2 := by
    show (362 - 361) ^ 6 + ((360 - 361) ^ 6 + 0) = 2
    grind
  rw [hm2, hm4, hm6]
  unfold mfC2 mfC4 mfC6
  grind

/-- For `0 < t ≤ 1` and `n ≥ 1`, the pair at convex mean `177` has lower local energy
than its initial value. -/
theorem witness_177_dissipates (S0 t : Rat) (n : Nat)
    (h0 : 0 < t) (h1 : t ≤ 1) (hn : 1 ≤ n) :
    stabLocal S0 (mfIter t n [178, 176])
      < stabLocal S0 [178, 176] := by
  have hmean : mfMean [178, 176] = 177 := by
    show (178 + (176 + 0)) / ((2 : Nat) : Rat) = 177
    grind
  have hconv : 0 < compFpp (mfMean [178, 176]) := by
    rw [hmean]; exact compFpp_pos_177
  have hm2 : 0 < mfMoment 2 (mfMean [178, 176]) [178, 176] := by
    rw [hmean]
    show 0 < (178 - 177) ^ 2 + ((176 - 177) ^ 2 + 0)
    grind
  exact (convex_dissipation S0 t [178, 176] n
    mfSymmetric_pair_177 (by grind)
    (geomPow_sq_lt_one h0 h1 hn)).2 hconv hm2

end
end LeanPool.PreparedMeanField
