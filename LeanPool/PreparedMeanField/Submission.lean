/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PreparedMeanField.Falsification

open LeanPool.PreparedMeanField LeanPool.PreparedStability

challenge_pair

/-! Exercises for the public energy-moment and averaging theorems. -/

public theorem exercise_mean_field_profile :
    ∀ (t : Rat) (xs : List Rat) (n : Nat),
      (mfStep t xs).length = xs.length
            ∧ stabSum (mfStep t xs) = stabSum xs
            ∧ mfMean (mfStep t xs) = mfMean xs
            ∧ (mfIter t n xs).length = xs.length
            ∧ stabSum (mfIter t n xs) = stabSum xs
            ∧ mfMean (mfIter t n xs) = mfMean xs
            ∧ mfStep t [] = []
            ∧ (∀ x : Rat, mfStep t [x] = [x])
            ∧ (xs ≠ [] →
                (xs.length : Rat) * mfMean xs = stabSum xs) :=
  mean_field_profile

public theorem exercise_pair_reduction :
    ∀ (t a b : Rat) (n : Nat),
      mfStep t [a, b]
              = [(relaxStep t a b).1, (relaxStep t a b).2]
            ∧ mfIter t n [a, b]
              = [(relaxIter t n (a, b)).1, (relaxIter t n (a, b)).2] :=
  pair_reduction

public theorem exercise_iterate_closed_form :
    ∀ (t : Rat) (xs : List Rat) (n : Nat),
      mfIter t n xs
              = xs.map (fun x =>
                  mfMean xs + geomPow (1 - t) n * (x - mfMean xs))
            ∧ mfStep 1 xs
              = xs.map (fun _ => mfMean xs)
            ∧ mfStep 0 xs = xs :=
  iterate_closed_form

public theorem exercise_moment_scaling :
    ∀ (t : Rat) (xs : List Rat) (n k : Nat),
      mfMoment k (mfMean xs) (mfIter t n xs)
              = geomPow (1 - t) n ^ k * mfMoment k (mfMean xs) xs
            ∧ mfMoment 1 (mfMean xs) (mfIter t n xs) = 0
            ∧ 0 ≤ mfMoment 2 (mfMean xs) xs
            ∧ (mfMoment 2 (mfMean xs) xs = 0
                ↔ ∀ x ∈ xs, x = mfMean xs) :=
  moment_scaling

public theorem exercise_energy_moment_law :
    ∀ (S0 t : Rat) (xs : List Rat) (n : Nat),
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
            ∧ mfC2 (mfMean xs) = compFpp (mfMean xs) / 2 :=
  energy_moment_law

public theorem exercise_chain_energy_moment_law :
    ∀ (S0 kappa t : Rat)
    (xs : List Rat) (n : Nat),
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
                  * mfMoment 6 (mfMean xs) xs :=
  chain_energy_moment_law

public theorem exercise_coupling_scaling :
    ∀ (kappa t : Rat) (xs : List Rat)
    (n : Nat),
      stabCoupling kappa (mfIter t n xs)
              = geomPow (1 - t) n * geomPow (1 - t) n
                * stabCoupling kappa xs
            ∧ (0 ≤ kappa → 0 < t → t ≤ 1 → 1 ≤ n →
                stabCoupling kappa (mfIter t n xs)
                  ≤ stabCoupling kappa xs) :=
  coupling_scaling

public theorem exercise_symmetric_threshold :
    ∀ (S0 t : Rat) (xs : List Rat)
    (n : Nat) (_hsym : mfSymmetric xs)
    (_hu : geomPow (1 - t) n * geomPow (1 - t) n < 1),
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
                    + geomPow (1 - t) n * geomPow (1 - t) n + 1) < 0) :=
  symmetric_threshold

public theorem exercise_convex_dissipation :
    ∀ (S0 t : Rat) (xs : List Rat)
    (n : Nat) (_hsym : mfSymmetric xs)
    (_hconv : 0 ≤ compFpp (mfMean xs))
    (_hu : geomPow (1 - t) n * geomPow (1 - t) n < 1),
      stabLocal S0 (mfIter t n xs) ≤ stabLocal S0 xs
            ∧ (0 < compFpp (mfMean xs)
                → 0 < mfMoment 2 (mfMean xs) xs
                → stabLocal S0 (mfIter t n xs)
                  < stabLocal S0 xs) :=
  convex_dissipation

public theorem exercise_spinodal_antidissipation :
    ∀ (S0 t : Rat) (xs : List Rat)
    (n : Nat) (_hsym : mfSymmetric xs)
    (_hu : geomPow (1 - t) n * geomPow (1 - t) n < 1)
    (_hsmall : 2 * (mfC4 (mfMean xs)
          * mfMoment 4 (mfMean xs) xs)
        + 3 * (mfC6 * mfMoment 6 (mfMean xs) xs)
      < - (mfC2 (mfMean xs)
          * mfMoment 2 (mfMean xs) xs)),
      stabLocal S0 xs < stabLocal S0 (mfIter t n xs) :=
  spinodal_antidissipation

public theorem exercise_witness_361_antidissipates :
    ∀ (S0 t : Rat) (n : Nat)
    (_h0 : 0 < t) (_h1 : t ≤ 1) (_hn : 1 ≤ n),
      stabLocal S0 [362, 360]
            < stabLocal S0 (mfIter t n [362, 360]) :=
  witness_361_antidissipates

public theorem exercise_witness_177_dissipates :
    ∀ (S0 t : Rat) (n : Nat)
    (_h0 : 0 < t) (_h1 : t ≤ 1) (_hn : 1 ≤ n),
      stabLocal S0 (mfIter t n [178, 176])
            < stabLocal S0 [178, 176] :=
  witness_177_dissipates

public theorem exercise_fixed_point_iff :
    ∀ (t : Rat) (xs : List Rat),
      mfStep t xs = xs
            ↔ t = 0 ∨ ∀ x ∈ xs, x = mfMean xs :=
  fixed_point_iff

public theorem exercise_contraction_tolerance :
    ∀ {t : Rat} (_h0 : 0 < t)
    (_h1 : t ≤ 1) (xs : List Rat) {eps : Rat} (_heps : 0 < eps),
      ∃ n : Nat,
            mfMoment 2 (mfMean xs) (mfIter t n xs) < eps
              ∧ mfMoment 2 (mfMean xs) (mfIter t n xs)
                = geomPow (1 - t) n * geomPow (1 - t) n
                  * mfMoment 2 (mfMean xs) xs :=
  contraction_tolerance

public theorem exercise_finite_arrival_t_one :
    ∀ (S0 kappa : Rat) (xs : List Rat)
    (n : Nat) (_hn : 1 ≤ n),
      mfIter 1 n xs = xs.map (fun _ => mfMean xs)
            ∧ stabLocal S0 (mfIter 1 n xs)
              = (xs.length : Rat) * compF S0 (mfMean xs)
            ∧ stabCoupling kappa (mfIter 1 n xs) = 0
            ∧ mfMoment 2 (mfMean xs) (mfIter 1 n xs) = 0 :=
  finite_arrival_t_one

public theorem exercise_reflection_t_two :
    ∀ (kappa : Rat) (xs : List Rat)
    (n : Nat),
      mfIter 2 (n + 2) xs = mfIter 2 n xs
            ∧ mfMoment 2 (mfMean xs) (mfIter 2 n xs)
              = mfMoment 2 (mfMean xs) xs
            ∧ stabCoupling kappa (mfIter 2 n xs)
              = stabCoupling kappa xs
            ∧ mfStep 2 xs = xs.map (fun x => 2 * mfMean xs - x) :=
  reflection_t_two

public theorem exercise_expansion_obstruction :
    ∀ {t : Rat}
    (_ht : t < 0 ∨ 2 < t) (xs : List Rat)
    (_hm2 : 0 < mfMoment 2 (mfMean xs) xs) (n : Nat),
      mfMoment 2 (mfMean xs) xs
              ≤ mfMoment 2 (mfMean xs) (mfIter t n xs)
            ∧ mfMoment 2 (mfMean xs) (mfIter t n xs)
              < mfMoment 2 (mfMean xs) (mfIter t (n + 1) xs)
            ∧ 0 < mfMoment 2 (mfMean xs) (mfIter t n xs) :=
  expansion_obstruction

public theorem exercise_admissible_regimes :
    ∀ (t : Rat) (xs : List Rat)
    (_hm2 : 0 < mfMoment 2 (mfMean xs) xs),
      ((1 - t) * (1 - t) < 1 ↔ 0 < t ∧ t < 2)
            ∧ ((1 - t) * (1 - t) = 1 ↔ t = 0 ∨ t = 2)
            ∧ (1 < (1 - t) * (1 - t) ↔ t < 0 ∨ 2 < t)
            ∧ (0 < t → t < 2 →
                mfMoment 2 (mfMean xs) (mfStep t xs)
                  < mfMoment 2 (mfMean xs) xs)
            ∧ (t = 0 ∨ t = 2 →
                mfMoment 2 (mfMean xs) (mfStep t xs)
                  = mfMoment 2 (mfMean xs) xs)
            ∧ (t < 0 ∨ 2 < t →
                mfMoment 2 (mfMean xs) xs
                  < mfMoment 2 (mfMean xs) (mfStep t xs)) :=
  admissible_regimes

public theorem exercise_falsification_criteria :
    (∀ (t : Rat) (xs : List Rat),
            mfStep t xs = xs → t ≠ 0
              → ∀ x ∈ xs, x = mfMean xs)
          ∧ (∀ (t : Rat) (xs : List Rat) (n : Nat),
              mfMean (mfIter t n xs) = mfMean xs
                ∧ stabSum (mfIter t n xs) = stabSum xs)
          ∧ (∀ (t : Rat) (xs : List Rat),
              0 < mfMoment 2 (mfMean xs) xs
                → mfMoment 2 (mfMean xs) (mfStep t xs)
                  < mfMoment 2 (mfMean xs) xs
                → 0 < t ∧ t < 2)
          ∧ (∀ (S0 t : Rat) (xs : List Rat) (n : Nat),
              mfSymmetric xs → 0 < compFpp (mfMean xs)
                → 0 < mfMoment 2 (mfMean xs) xs
                → geomPow (1 - t) n * geomPow (1 - t) n < 1
                → stabLocal S0 (mfIter t n xs)
                  < stabLocal S0 xs)
          ∧ (∀ (S0 t : Rat) (n : Nat),
              0 < t → t ≤ 1 → 1 ≤ n
                → stabLocal S0 [362, 360]
                  < stabLocal S0 (mfIter t n [362, 360]))
          ∧ (∀ (t : Rat) (xs : List Rat) (n : Nat),
              t < 0 ∨ 2 < t → 1 ≤ n
                → mfMoment 2 (mfMean xs) (mfIter t n xs)
                  ≤ mfMoment 2 (mfMean xs) xs
                → mfMoment 2 (mfMean xs) xs = 0) :=
  falsification_criteria

public theorem exercise_capstone_prepared_mean_field :
    (∀ (t : Rat) (xs : List Rat) (n : Nat),
            mfMean (mfIter t n xs) = mfMean xs
              ∧ mfIter t n xs
                = xs.map (fun x => mfMean xs
                    + geomPow (1 - t) n * (x - mfMean xs)))
          ∧ (∀ (S0 kappa t : Rat) (xs : List Rat) (n : Nat),
              stabChainEnergy S0 kappa (mfIter t n xs)
                = (xs.length : Rat) * compF S0 (mfMean xs)
                  + (mfC2 (mfMean xs)
                      * mfMoment 2 (mfMean xs) xs
                      + kappa / 2 * mfJumpSq xs)
                    * geomPow (1 - t) n ^ 2
                  + mfC3 (mfMean xs) * geomPow (1 - t) n ^ 3
                    * mfMoment 3 (mfMean xs) xs
                  + mfC4 (mfMean xs) * geomPow (1 - t) n ^ 4
                    * mfMoment 4 (mfMean xs) xs
                  + mfC5 (mfMean xs) * geomPow (1 - t) n ^ 5
                    * mfMoment 5 (mfMean xs) xs
                  + mfC6 * geomPow (1 - t) n ^ 6
                    * mfMoment 6 (mfMean xs) xs)
          ∧ (∀ (S0 t : Rat) (n : Nat),
              0 < t → t ≤ 1 → 1 ≤ n
                → stabLocal S0 [362, 360]
                    < stabLocal S0 (mfIter t n [362, 360])
                  ∧ stabLocal S0 (mfIter t n [178, 176])
                    < stabLocal S0 [178, 176])
          ∧ (∀ (t : Rat) (xs : List Rat),
              mfStep t xs = xs
                ↔ t = 0 ∨ ∀ x ∈ xs, x = mfMean xs)
          ∧ (∀ (t : Rat) (xs : List Rat) (eps : Rat),
              0 < t → t ≤ 1 → 0 < eps
                → ∃ n : Nat,
                    mfMoment 2 (mfMean xs) (mfIter t n xs)
                      < eps)
          ∧ (∀ (kappa : Rat) (xs : List Rat) (n : Nat),
              mfIter 2 (n + 2) xs = mfIter 2 n xs
                ∧ stabCoupling kappa (mfIter 2 n xs)
                  = stabCoupling kappa xs)
          ∧ (∀ (t : Rat) (xs : List Rat) (n : Nat),
              t < 0 ∨ 2 < t
                → 0 < mfMoment 2 (mfMean xs) xs
                → mfMoment 2 (mfMean xs) xs
                  ≤ mfMoment 2 (mfMean xs) (mfIter t n xs)) :=
  capstone_prepared_mean_field
