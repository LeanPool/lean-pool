/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Regimes

/-! # Falsification thresholds and the capstone

Original finite-core companion designed, directed, and reviewed by
Joe Bolle, formalized with Kai (AI assistant), licensed Apache-2.0. Companion to the original
proposal by Fierthraix (LeanPool issue #1543; Fierthraix/triangular-
resistor-hankel, OpenAI Codex for Fierthraix): no code copied, the original
Hankel determinant theorem for triangular resistor grids is not reproved or
claimed, and Fierthraix is credited as original proposer.  Joe Bolle and Kai
author this companion only.

The specified grid makes exact, falsifiable predictions: the determinant at
offset `n` is `(r * s) * (1 - r * s) ^ n` and the `3 x 3` determinant is
zero.  Interval data that exclude the predicted value exclude the
parameters, and the threshold is sharp because the predicted value itself is
always consistent with its own interval.  Conversely, finite Hankel data do
not identify the grid: the first two moments agree for every grid, one
evolved determinant value is shared by grids with different products, and
the swap fiber of `Regimes` shares all Hankel data. -/

namespace LeanPool.TriangularHankelCompanion

public section

/-! ## Interval falsification -/

/-- Main result 14.  Interval falsification with sharp threshold: if an observed
determinant value lies in `[L, U]` and the interval excludes the grid's
predicted value `(r * s) * (1 - r * s) ^ n` on either side, the observation
is not this grid's determinant; and the threshold is best possible, since
the predicted value itself is attained by the grid and is consistent with
every interval containing it. -/
theorem interval_falsification (r s L U obs : Rat)
    (n : Nat) :
    (L ≤ obs → obs ≤ U →
      (U < (r * s) * (1 - r * s) ^ n
        ∨ (r * s) * (1 - r * s) ^ n < L) →
      obs ≠ hankel2 (moments r s) n)
    ∧ hankel2 (moments r s) n = (r * s) * (1 - r * s) ^ n
    ∧ (L ≤ (r * s) * (1 - r * s) ^ n →
        (r * s) * (1 - r * s) ^ n ≤ U →
        ∃ v : Rat, L ≤ v ∧ v ≤ U
          ∧ v = hankel2 (moments r s) n) := by
  refine ⟨?_, hankel2_moments_formula r s n, ?_⟩
  · intro hL hU hexcl heq
    rw [hankel2_moments_formula] at heq
    rcases hexcl with h | h <;> grind
  · intro hL hU
    exact ⟨(r * s) * (1 - r * s) ^ n, hL, hU,
      (hankel2_moments_formula r s n).symm⟩

/-- Sign falsification: in the open nonnegative normalized regime a nonpositive observed
determinant at any offset excludes the parameters, since the grid's
determinant is strictly positive there. -/
theorem sign_falsification {r s obs : Rat}
    (hpos : 0 < r * s) (hlt : r * s < 1) (n : Nat)
    (hobs : obs ≤ 0) : obs ≠ hankel2 (moments r s) n := by
  intro heq
  have hdet := hankel2_pos_of_physical hpos hlt n
  grind

/-- A nonzero observed `3 x 3` determinant falsifies the two-channel grid model
for every parameter choice and initial state: the model's `3 x 3`
determinant is identically zero, so the falsification needs no parameter
fit. -/
theorem hankel3_nonzero_falsifies {obs : Rat}
    (hobs : obs ≠ 0) (r s a b : Rat) (n : Nat) :
    obs ≠ hankel3 (momentsFrom r s a b) n := by
  rw [(hankel3_eq_zero r s a b n).1]
  exact hobs

/-- Quantitative version: an observed `3 x 3` determinant bounded away from
zero, on either side, excludes every two-channel grid; the injected-mode
formula of `Regimes` then measures the third channel that the data would
require. -/
theorem hankel3_interval_falsifies {L U obs : Rat}
    (hL : L ≤ obs) (hU : obs ≤ U)
    (hexcl : U < 0 ∨ 0 < L) (r s a b : Rat) (n : Nat) :
    obs ≠ hankel3 (momentsFrom r s a b) n := by
  rw [(hankel3_eq_zero r s a b n).1]
  rcases hexcl with h | h <;> grind

/-! ## Finite data do not identify the grid -/

/-- The first two moments identify nothing: every grid, whatever its parameters,
has moments `1, 1` at offsets zero and one, while the second moment already
separates products, as the two explicit grids show. -/
theorem first_two_moments_not_identify :
    (∀ r s : Rat, moments r s 0 = 1 ∧ moments r s 1 = 1)
      ∧ moments 1 (1 / 2) 2 = 3 / 2
      ∧ moments 1 1 2 = 2
      ∧ moments 1 (1 / 2) 2 ≠ moments 1 1 2 := by
  refine ⟨fun r s => ⟨moments_zero r s, moments_one r s⟩,
    ?_, ?_, ?_⟩
  · rw [moments_two]; grind
  · rw [moments_two]; grind
  · rw [moments_two, moments_two]; grind

/-- One evolved determinant value does not identify the product: grids with
products `0` and `1` both have determinant `0` at offset one, with initial
determinants `0` and `1`.  A single Hankel window, read at the wrong offset,
is consistent with opposite regimes. -/
theorem single_window_not_identify :
    hankel2 (moments 0 1) 1 = 0
      ∧ hankel2 (moments 1 1) 1 = 0
      ∧ hankel2 (moments 0 1) 0 = 0
      ∧ hankel2 (moments 1 1) 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hankel2_one]; grind
  · rw [hankel2_one]; grind
  · rw [hankel2_moments_zero]; grind
  · rw [hankel2_moments_zero]; grind

/-- Two consecutive determinant values do identify the product whenever the
first is nonzero, by the ratio law: identifiability is restored exactly
where the evolution factor can be read off.  This is the positive
counterpart of the non-identifiability results. -/
theorem two_windows_identify_product {r s r' s' : Rat}
    (h0 : hankel2 (moments r s) 0
      = hankel2 (moments r' s') 0)
    (_h1 : hankel2 (moments r s) 1
      = hankel2 (moments r' s') 1)
    (_hne : hankel2 (moments r s) 0 ≠ 0) :
    r * s = r' * s' := by
  rw [hankel2_moments_zero, hankel2_moments_zero] at h0
  exact h0

/-- Determinant data at all offsets determine the product and nothing more:
equal products give equal determinants everywhere, and equal initial
determinants give equal products.  The fiber over each product is exactly
the non-identifiability class of `Regimes`. -/
theorem determinant_data_identifies_product_only
    {r s r' s' : Rat} :
    (r * s = r' * s' →
      ∀ n : Nat, hankel2 (moments r s) n
        = hankel2 (moments r' s') n)
    ∧ (hankel2 (moments r s) 0
        = hankel2 (moments r' s') 0 → r * s = r' * s') := by
  constructor
  · intro h n
    rw [hankel2_moments_formula, hankel2_moments_formula, h]
  · intro h
    rw [hankel2_moments_zero, hankel2_moments_zero] at h
    exact h

/-! ## Capstone -/

/-- Main result 15.  Capstone: the specified triangular grid's moment
recurrence, determinant evolution and closed form, vanishing `3 x 3`
determinant, physical positivity, vanishing classification, attained sign
regimes, sharp quarter bound, monotonicity in size and in normalized shunt conductance, swap
non-identifiability, triangular counts, injected-mode `3 x 3` formula and
signs, and interval falsification, collected in one statement. Companion to
Fierthraix's proposal (LeanPool issue #1543); the original theorem there is
not claimed. -/
theorem capstone_triangular_hankel_companion :
    (∀ (r s a b : Rat) (n : Nat),
      momentsFrom r s a b (n + 2)
        = 2 * momentsFrom r s a b (n + 1)
          - (1 - r * s) * momentsFrom r s a b n)
    ∧ (∀ (r s a b : Rat) (n : Nat),
        hankel2 (momentsFrom r s a b) (n + 1)
          = (1 - r * s) * hankel2 (momentsFrom r s a b) n)
    ∧ (∀ (r s : Rat) (n : Nat),
        hankel2 (moments r s) n
          = (r * s) * (1 - r * s) ^ n)
    ∧ (∀ (r s : Rat) (n : Nat),
        hankel3 (moments r s) n = 0)
    ∧ (∀ {r s : Rat}, 0 < r * s → r * s < 1 →
        ∀ n : Nat, 0 < hankel2 (moments r s) n)
    ∧ (∀ (r s : Rat) (n : Nat),
        hankel2 (moments r s) n = 0
          ↔ r = 0 ∨ s = 0 ∨ (r * s = 1 ∧ n ≠ 0))
    ∧ (hankel2 (moments 1 (1 / 2)) 0 = 1 / 2
        ∧ (∀ n : Nat, hankel2 (moments 0 1) n = 0)
        ∧ hankel2 (moments 1 (-1)) 0 = -1)
    ∧ (∀ {r s : Rat}, 0 ≤ r * s → r * s ≤ 1 →
        ∀ n : Nat, hankel2 (moments r s) (n + 1) ≤ 1 / 4)
    ∧ (∀ {r s : Rat}, 0 ≤ r → 0 ≤ s → ∀ n : Nat,
        moments r s n ≤ moments r s (n + 1))
    ∧ (∀ {r r' s : Rat}, 0 ≤ r → r ≤ r' → 0 ≤ s →
        ∀ n : Nat, moments r s n ≤ moments r' s n)
    ∧ ((∀ n : Nat, moments 2 3 n = moments 3 2 n)
        ∧ current 2 3 1 ≠ current 3 2 1)
    ∧ (∀ n : Nat, 2 * nodes n = n * (n + 1)
        ∧ edges n = n * n)
    ∧ (∀ (r s t : Rat),
        hankel3 (perturbedMoments r s t) 0
          = t * (r * s) * ((1 - r * s) * (1 - r * s)))
    ∧ (∀ (r s L U obs : Rat) (n : Nat),
        L ≤ obs → obs ≤ U →
        (U < (r * s) * (1 - r * s) ^ n
          ∨ (r * s) * (1 - r * s) ^ n < L) →
        obs ≠ hankel2 (moments r s) n) := by
  refine ⟨fun r s a b n => moment_recurrence r s a b n,
    fun r s a b n => hankel2_evolution r s a b n,
    fun r s n => hankel2_moments_formula r s n,
    fun r s n => (hankel3_eq_zero r s 1 0 n).2,
    fun hpos hlt n => hankel2_pos_of_physical hpos hlt n,
    fun r s n => hankel2_eq_zero_iff r s n,
    ⟨attainment_three_regimes.1.1,
      attainment_three_regimes.2.1,
      attainment_three_regimes.2.2.1.1⟩,
    fun h0 h1 n => (sharp_quarter_bound h0 h1 n).1,
    fun hr hs n => (moments_monotone_in_size hr hs n).1,
    fun hr hle hs n =>
      (moments_monotone_in_shunt_conductance hr hle hs n).1,
    ⟨swap_nonidentifiability.1,
      swap_nonidentifiability.2.2.2.2.2⟩,
    fun n => ⟨(triangular_counts n).1,
      (triangular_counts n).2.1⟩,
    fun r s t => hankel3_perturbed_zero r s t,
    fun r s L U obs n hL hU hexcl =>
      (interval_falsification r s L U obs n).1 hL hU hexcl⟩

end

end LeanPool.TriangularHankelCompanion
