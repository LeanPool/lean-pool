/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedMeanField.Regimes

/-!
# Kill criteria and capstone

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Falsification criteria are exact contrapositives of the
proved laws: a nonuniform profile fixed at nonzero rate,
a changed mean, a contracting second moment outside the
rate interval, a convex symmetric profile gaining energy
under contraction, the band witness failing to gain, or
an expanding rate approaching uniformity would each kill
the declared mean-field model as stated. Mismatch kills;
there is no refit parameter in the package.
-/

namespace LeanPool.PreparedMeanField

public section

open LeanPool.PreparedStability

/-- Main 19: falsification kill criteria, as exact
contrapositive implications. -/
theorem falsification_criteria :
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
            → mfMoment 2 (mfMean xs) xs = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t xs hfixed ht
    rcases (fixed_point_iff t xs).mp hfixed with h | h
    · exact absurd h ht
    · exact h
  · intro t xs n
    exact ⟨mfIter_mean t xs n, mfIter_sum t xs n⟩
  · intro t xs hm2 hlt
    have hreg := admissible_regimes t xs hm2
    by_cases h : 0 < t ∧ t < 2
    · exact h
    · have hscale : ¬ (1 - t) * (1 - t) < 1 := by
        intro hs
        exact h (hreg.1.mp hs)
      have hstep : mfMoment 2 (mfMean xs) (mfStep t xs)
          = (1 - t) * (1 - t)
            * mfMoment 2 (mfMean xs) xs := by
        have h1 := moment_two_iter t xs 1
        rw [mfIter_succ, mfIter_zero] at h1
        have hg : geomPow (1 - t) 1 = 1 - t :=
          geomPow_one _
        rw [hg] at h1
        exact h1
      have hmul := Rat.mul_le_mul_of_nonneg_right
        (by grind : (1 : Rat) ≤ (1 - t) * (1 - t))
        (by grind : (0 : Rat)
          ≤ mfMoment 2 (mfMean xs) xs)
      grind
  · intro S0 t xs n hsym hconv hm2 hu
    exact (convex_dissipation S0 t xs n hsym
      (by grind) hu).2 hconv hm2
  · intro S0 t n h0 h1 hn
    exact witness_361_antidissipates S0 t n h0 h1 hn
  · intro t xs n ht hn hle
    by_cases hm2 : mfMoment 2 (mfMean xs) xs = 0
    · exact hm2
    · have hm2pos : 0 < mfMoment 2 (mfMean xs) xs := by
        have := mfMoment_two_nonneg (mfMean xs) xs
        grind
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hmean1 : mfMean (mfIter t 1 xs) = mfMean xs :=
        mfIter_mean t xs 1
      have hm2one : mfMoment 2 (mfMean xs) xs
          < mfMoment 2 (mfMean (mfIter t 1 xs))
            (mfIter t 1 xs) := by
        rw [hmean1]
        have h := (expansion_obstruction ht xs hm2pos 0).2.1
        simpa [mfIter_zero] using h
      have hm2pos1 : 0 < mfMoment 2 (mfMean (mfIter t 1 xs))
          (mfIter t 1 xs) := by grind
      have hge := (expansion_obstruction ht (mfIter t 1 xs)
        hm2pos1 k).1
      have hiter : mfIter t (k + 1) xs
          = mfIter t k (mfIter t 1 xs) := by
        have h := mfIter_add t xs 1 k
        rwa [show k + 1 = k + 1 from rfl] at h
      rw [hiter] at hle
      rw [hmean1] at hge hm2one
      grind

/-- Main 20: capstone conjunction. Conservation and
closed form, exact moment and chain energy laws,
symmetric threshold with both witnesses, fixed points,
tolerance attainment, finite arrival, reflection, and
expansion obstruction, stated together. -/
theorem capstone_prepared_mean_field :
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
              ≤ mfMoment 2 (mfMean xs) (mfIter t n xs)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t xs n
    exact ⟨mfIter_mean t xs n, mfIter_closed_form t xs n⟩
  · intro S0 kappa t xs n
    exact chain_energy_moment_law S0 kappa t xs n
  · intro S0 t n h0 h1 hn
    exact ⟨witness_361_antidissipates S0 t n h0 h1 hn,
      witness_177_dissipates S0 t n h0 h1 hn⟩
  · intro t xs
    exact fixed_point_iff t xs
  · intro t xs eps h0 h1 heps
    obtain ⟨n, hn, -⟩ := contraction_tolerance h0 h1 xs heps
    exact ⟨n, hn⟩
  · intro kappa xs n
    have h := reflection_t_two kappa xs n
    exact ⟨h.1, h.2.2.1⟩
  · intro t xs n ht hm2
    exact (expansion_obstruction ht xs hm2 n).1

end
end LeanPool.PreparedMeanField
