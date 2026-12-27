/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.TriangularHankelCompanion.Basic
public import LeanPool.TriangularHankelCompanion.Falsification
public import LeanPool.TriangularHankelCompanion.Grid
public import LeanPool.TriangularHankelCompanion.Hankel
public import LeanPool.TriangularHankelCompanion.Regimes

/-!
Companion to the original proposal by Fierthraix (LeanPool issue #1543;
Fierthraix/triangular-resistor-hankel, OpenAI Codex for Fierthraix). This
file states the companion's main results only; the original Hankel
determinant theorem for triangular resistor grids is not claimed, copied,
or reproved. Authors of the companion only: Joe Bolle (direction, design, review)
and Kai (formalization), Apache-2.0; Fierthraix is credited as
original proposer, not as a companion author. All quantities are
dimensionless normalized ratios (see Grid).
-/

challenge_pair

open LeanPool.TriangularHankelCompanion

theorem moment_recurrence :
    ∀ (r s a b : Rat) (n : Nat),
        momentsFrom r s a b (n + 2)
          = 2 * momentsFrom r s a b (n + 1)
            - (1 - r * s) * momentsFrom r s a b n
    := LeanPool.TriangularHankelCompanion.moment_recurrence

theorem hankel2_evolution :
    ∀ (r s a b : Rat) (n : Nat),
        hankel2 (momentsFrom r s a b) (n + 1)
          = (1 - r * s) * hankel2 (momentsFrom r s a b) n
    := LeanPool.TriangularHankelCompanion.hankel2_evolution

theorem hankel2_formula :
    ∀ (r s a b : Rat) (n : Nat),
        hankel2 (momentsFrom r s a b) n
            = s * (r * (a * a) - s * (b * b)) * (1 - r * s) ^ n
          ∧ hankel2 (moments r s) n
            = (r * s) * (1 - r * s) ^ n
    := LeanPool.TriangularHankelCompanion.hankel2_formula

theorem hankel3_eq_zero :
    ∀ (r s a b : Rat) (n : Nat),
        hankel3 (momentsFrom r s a b) n = 0
          ∧ hankel3 (moments r s) n = 0
    := LeanPool.TriangularHankelCompanion.hankel3_eq_zero

theorem hankel2_pos_of_physical :
    ∀ {r s : Rat} (_hpos : 0 < r * s) (_hlt : r * s < 1)
        (n : Nat),
        0 < hankel2 (moments r s) n
    := LeanPool.TriangularHankelCompanion.hankel2_pos_of_physical

theorem hankel2_eq_zero_iff :
    ∀ (r s : Rat) (n : Nat),
        hankel2 (moments r s) n = 0
          ↔ r = 0 ∨ s = 0 ∨ (r * s = 1 ∧ n ≠ 0)
    := LeanPool.TriangularHankelCompanion.hankel2_eq_zero_iff

theorem attainment_three_regimes :
    (hankel2 (moments 1 (1 / 2)) 0 = 1 / 2
          ∧ ∀ n : Nat, 0 < hankel2 (moments 1 (1 / 2)) n)
        ∧ (∀ n : Nat, hankel2 (moments 0 1) n = 0)
        ∧ (hankel2 (moments 1 (-1)) 0 = -1
          ∧ ∀ n : Nat, hankel2 (moments 1 (-1)) n < 0)
        ∧ (∀ n : Nat, hankel3 (moments 1 (1 / 2)) n = 0
          ∧ hankel3 (moments 0 1) n = 0
          ∧ hankel3 (moments 1 (-1)) n = 0)
    := LeanPool.TriangularHankelCompanion.attainment_three_regimes

theorem sharp_quarter_bound :
    ∀ {r s : Rat} (_h0 : 0 ≤ r * s) (_h1 : r * s ≤ 1)
        (n : Nat),
        hankel2 (moments r s) (n + 1) ≤ 1 / 4
          ∧ hankel2 (moments 1 (1 / 2)) 1 = 1 / 4
          ∧ (∀ C : Rat, C < 1 / 4 →
              ¬ hankel2 (moments 1 (1 / 2)) 1 ≤ C)
          ∧ hankel2 (moments 1 1) 0 = 1
    := LeanPool.TriangularHankelCompanion.sharp_quarter_bound

theorem moments_monotone_in_size :
    ∀ {r s : Rat} (_hr : 0 ≤ r) (_hs : 0 ≤ s) (n : Nat),
        moments r s n ≤ moments r s (n + 1)
          ∧ moments r s (n + 1) - moments r s n
            = s * current r s n
          ∧ moments r s 1 - moments r s 0 = 0
    := LeanPool.TriangularHankelCompanion.moments_monotone_in_size

theorem moments_monotone_in_shunt_conductance :
    ∀ {r r' s : Rat} (_hr : 0 ≤ r) (_hle : r ≤ r')
        (_hs : 0 ≤ s) (n : Nat),
        moments r s n ≤ moments r' s n
          ∧ current r s n ≤ current r' s n
          ∧ current r s 1 = r ∧ current r' s 1 = r'
    := LeanPool.TriangularHankelCompanion.moments_monotone_in_shunt_conductance

theorem swap_nonidentifiability :
    (∀ n : Nat, moments 2 3 n = moments 3 2 n)
          ∧ (∀ n : Nat, hankel2 (moments 2 3) n
              = hankel2 (moments 3 2) n)
          ∧ (∀ n : Nat, hankel3 (moments 2 3) n
              = hankel3 (moments 3 2) n)
          ∧ current 2 3 1 = 2 ∧ current 3 2 1 = 3
          ∧ current 2 3 1 ≠ current 3 2 1
    := LeanPool.TriangularHankelCompanion.swap_nonidentifiability

theorem triangular_counts :
    ∀ (n : Nat),
        2 * nodes n = n * (n + 1)
          ∧ edges n = n * n
          ∧ nodes n < nodes (n + 1)
          ∧ edges n < edges (n + 1)
          ∧ (2 ≤ n → nodes n ≤ edges n)
    := LeanPool.TriangularHankelCompanion.triangular_counts

theorem perturbed_hankel3_formula_sign :
    ∀ (r s t : Rat),
        hankel3 (perturbedMoments r s t) 0
            = t * (r * s) * ((1 - r * s) * (1 - r * s))
          ∧ (0 < r * s → r * s < 1 → 0 < t →
              0 < hankel3 (perturbedMoments r s t) 0)
          ∧ (0 < r * s → r * s < 1 → t < 0 →
              hankel3 (perturbedMoments r s t) 0 < 0)
          ∧ hankel3 (perturbedMoments 1 (1 / 2) 1) 0 = 1 / 8
          ∧ hankel3 (perturbedMoments 1 (1 / 2) 0) 0 = 0
          ∧ hankel3 (perturbedMoments 1 (1 / 2) (-1)) 0
            = -1 / 8
    := LeanPool.TriangularHankelCompanion.perturbed_hankel3_formula_sign

theorem interval_falsification :
    ∀ (r s L U obs : Rat) (n : Nat),
        (L ≤ obs → obs ≤ U →
          (U < (r * s) * (1 - r * s) ^ n
            ∨ (r * s) * (1 - r * s) ^ n < L) →
          obs ≠ hankel2 (moments r s) n)
        ∧ hankel2 (moments r s) n
          = (r * s) * (1 - r * s) ^ n
        ∧ (L ≤ (r * s) * (1 - r * s) ^ n →
            (r * s) * (1 - r * s) ^ n ≤ U →
            ∃ v : Rat, L ≤ v ∧ v ≤ U
              ∧ v = hankel2 (moments r s) n)
    := LeanPool.TriangularHankelCompanion.interval_falsification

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
        obs ≠ hankel2 (moments r s) n)
    := LeanPool.TriangularHankelCompanion.capstone_triangular_hankel_companion
