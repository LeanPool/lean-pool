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
# Rational Hankel transfer exercises

Statements for the rational recurrence and Hankel identities.
-/

challenge_pair

open LeanPool.TriangularHankelCompanion

public theorem moment_recurrence :
    ∀ (r s a b : Rat) (n : Nat),
        momentsFrom r s a b (n + 2)
          = 2 * momentsFrom r s a b (n + 1)
            - (1 - r * s) * momentsFrom r s a b n
    := LeanPool.TriangularHankelCompanion.moment_recurrence

public theorem hankel2_evolution :
    ∀ (r s a b : Rat) (n : Nat),
        hankel2 (momentsFrom r s a b) (n + 1)
          = (1 - r * s) * hankel2 (momentsFrom r s a b) n
    := LeanPool.TriangularHankelCompanion.hankel2_evolution

public theorem hankel2_formula :
    ∀ (r s a b : Rat) (n : Nat),
        hankel2 (momentsFrom r s a b) n
            = s * (r * (a * a) - s * (b * b)) * (1 - r * s) ^ n
          ∧ hankel2 (moments r s) n
            = (r * s) * (1 - r * s) ^ n
    := LeanPool.TriangularHankelCompanion.hankel2_formula

public theorem hankel3_eq_zero :
    ∀ (r s a b : Rat) (n : Nat),
        hankel3 (momentsFrom r s a b) n = 0
          ∧ hankel3 (moments r s) n = 0
    := LeanPool.TriangularHankelCompanion.hankel3_eq_zero

public theorem hankel2_pos_of_physical :
    ∀ {r s : Rat} (_hpos : 0 < r * s) (_hlt : r * s < 1)
        (n : Nat),
        0 < hankel2 (moments r s) n
    := LeanPool.TriangularHankelCompanion.hankel2_pos_of_physical

public theorem hankel2_eq_zero_iff :
    ∀ (r s : Rat) (n : Nat),
        hankel2 (moments r s) n = 0
          ↔ r = 0 ∨ s = 0 ∨ (r * s = 1 ∧ n ≠ 0)
    := LeanPool.TriangularHankelCompanion.hankel2_eq_zero_iff

public theorem attainment_three_regimes :
    (hankel2 (moments 1 (1 / 2)) 0 = 1 / 2
          ∧ ∀ n : Nat, 0 < hankel2 (moments 1 (1 / 2)) n)
        ∧ (∀ n : Nat, hankel2 (moments 0 1) n = 0)
        ∧ (hankel2 (moments 1 (-1)) 0 = -1
          ∧ ∀ n : Nat, hankel2 (moments 1 (-1)) n < 0)
        ∧ (∀ n : Nat, hankel3 (moments 1 (1 / 2)) n = 0
          ∧ hankel3 (moments 0 1) n = 0
          ∧ hankel3 (moments 1 (-1)) n = 0)
    := LeanPool.TriangularHankelCompanion.attainment_three_regimes

public theorem sharp_quarter_bound :
    ∀ {r s : Rat} (_h0 : 0 ≤ r * s) (_h1 : r * s ≤ 1)
        (n : Nat),
        hankel2 (moments r s) (n + 1) ≤ 1 / 4
          ∧ hankel2 (moments 1 (1 / 2)) 1 = 1 / 4
          ∧ (∀ C : Rat, C < 1 / 4 →
              ¬ hankel2 (moments 1 (1 / 2)) 1 ≤ C)
          ∧ hankel2 (moments 1 1) 0 = 1
    := LeanPool.TriangularHankelCompanion.sharp_quarter_bound

public theorem moments_monotone_in_size :
    ∀ {r s : Rat} (_hr : 0 ≤ r) (_hs : 0 ≤ s) (n : Nat),
        moments r s n ≤ moments r s (n + 1)
          ∧ moments r s (n + 1) - moments r s n
            = s * current r s n
          ∧ moments r s 1 - moments r s 0 = 0
    := LeanPool.TriangularHankelCompanion.moments_monotone_in_size

public theorem moments_monotone_in_shunt_conductance :
    ∀ {r r' s : Rat} (_hr : 0 ≤ r) (_hle : r ≤ r')
        (_hs : 0 ≤ s) (n : Nat),
        moments r s n ≤ moments r' s n
          ∧ current r s n ≤ current r' s n
          ∧ current r s 1 = r ∧ current r' s 1 = r'
    := LeanPool.TriangularHankelCompanion.moments_monotone_in_shunt_conductance

public theorem swap_nonidentifiability :
    (∀ n : Nat, moments 2 3 n = moments 3 2 n)
          ∧ (∀ n : Nat, hankel2 (moments 2 3) n
              = hankel2 (moments 3 2) n)
          ∧ (∀ n : Nat, hankel3 (moments 2 3) n
              = hankel3 (moments 3 2) n)
          ∧ current 2 3 1 = 2 ∧ current 3 2 1 = 3
          ∧ current 2 3 1 ≠ current 3 2 1
    := LeanPool.TriangularHankelCompanion.swap_nonidentifiability

public theorem triangular_counts :
    ∀ (n : Nat),
        2 * nodes n = n * (n + 1)
          ∧ edges n = n * n
          ∧ nodes n < nodes (n + 1)
          ∧ edges n < edges (n + 1)
          ∧ (2 ≤ n → nodes n ≤ edges n)
    := LeanPool.TriangularHankelCompanion.triangular_counts

public theorem perturbed_hankel3_formula_sign :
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

public theorem interval_falsification :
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

public theorem capstone_triangular_hankel_companion :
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

public theorem hankel3_add_geometric :
    ∀ {q : Rat} {m : Nat → Rat},
      (transferRecurrence q).IsSolution m → ∀ (amplitude rate : Rat) (n : Nat),
      hankel3 (fun k => m k + amplitude * rate ^ k) n =
        amplitude * rate ^ n * hankel2 m n * ((transferRecurrence q).charPoly.eval rate) ^ 2 :=
  _root_.LeanPool.TriangularHankelCompanion.hankel3_add_geometric

public theorem hankel3_add_geometric_zero_iff :
    ∀ {q : Rat} {m : Nat → Rat} {amplitude : Rat},
      (transferRecurrence q).IsSolution m → hankel2 m 0 ≠ 0 → amplitude ≠ 0 → ∀ rate : Rat,
      hankel3 (fun k => m k + amplitude * rate ^ k) 0 = 0 ↔
        (transferRecurrence q).charPoly.eval rate = 0 :=
  _root_.LeanPool.TriangularHankelCompanion.hankel3_add_geometric_zero_iff

public theorem consecutive_windows_identify_product :
    ∀ {r s r' s' : Rat} (n : Nat),
      hankel2 (moments r s) n = hankel2 (moments r' s') n →
      hankel2 (moments r s) (n + 1) = hankel2 (moments r' s') (n + 1) →
      hankel2 (moments r s) n ≠ 0 → r * s = r' * s' :=
  _root_.LeanPool.TriangularHankelCompanion.consecutive_windows_identify_product

public theorem rowStep_ne_shuntStep_seriesStep :
    ∀ {r s : Rat} {p : Rat × Rat},
      r * s * p.2 ≠ 0 → rowStep r s p ≠ shuntStep r (seriesStep s p) :=
  _root_.LeanPool.TriangularHankelCompanion.rowStep_ne_shuntStep_seriesStep

public theorem rowStep_ne_seriesStep_shuntStep :
    ∀ {r s : Rat} {p : Rat × Rat},
      s * r * p.1 ≠ 0 → rowStep r s p ≠ seriesStep s (shuntStep r p) :=
  _root_.LeanPool.TriangularHankelCompanion.rowStep_ne_seriesStep_shuntStep

public theorem stateDet_rowStep :
    ∀ (r s : Rat) (p q : Rat × Rat),
      stateDet (rowStep r s p) (rowStep r s q) = (1 - r * s) * stateDet p q :=
  _root_.LeanPool.TriangularHankelCompanion.stateDet_rowStep
