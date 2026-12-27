/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ClusterCollisionOffset.Attainment
public import LeanPool.ClusterCollisionOffset.Basic
public import LeanPool.ClusterCollisionOffset.Evolution
public import LeanPool.ClusterCollisionOffset.Falsification
public import LeanPool.ClusterCollisionOffset.Observation
public import LeanPool.ClusterCollisionOffset.Regimes

/-! # Cluster collision offset exercises -/

open LeanPool.ClusterCollisionOffset

challenge_pair


public theorem known_centroid_relations_challenge :
    ∀ {M m xc xg : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hsep : xg < xc),
      offsetGas M m xc xg
              = massFraction M m * separation xc xg
            ∧ offsetSector M m xc xg
              = (m / (M + m)) * separation xc xg
            ∧ offsetGas M m xc xg + offsetSector M m xc xg
              = separation xc xg
            ∧ offsetGas M m xc xg / offsetSector M m xc xg = M / m
            ∧ xg < centroid M m xc xg
            ∧ centroid M m xc xg < xc
            ∧ 0 < massFraction M m
            ∧ massFraction M m < 1 := known_centroid_relations

public theorem offset_sign_regimes_challenge :
    ∀ {M m xc xg : Rat} (_hM : 0 < M) (_hm : 0 < m),
      (0 < offsetGas M m xc xg ↔ xg < xc)
            ∧ (offsetGas M m xc xg < 0 ↔ xc < xg)
            ∧ (offsetGas M m xc xg = 0 ↔ xc = xg)
            ∧ (offsetSector M m xc xg < offsetGas M m xc xg
                ↔ (m < M ∧ xg < xc) ∨ (M < m ∧ xc < xg)) := offset_sign_regimes

public theorem evolution_closed_forms_challenge :
    ∀ {M m v q : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hv : 0 < v) (_hq0 : 0 ≤ q) (_hq1 : q < 1) (n : Nat),
      sectorPos v n = n * v
            ∧ gasPos v q n = v * (1 - q ^ n) / (1 - q)
            ∧ sepAt v v q n
              = n * v - v * (1 - q ^ n) / (1 - q)
            ∧ offsetAt M m v v q n
              = massFraction M m * sepAt v v q n
            ∧ gasPos v q n ≤ v / (1 - q)
            ∧ 0 ≤ sepAt v v q n
            ∧ sepAt v v q n ≤ sepAt v v q (n + 1)
            ∧ sepAt v v q 0 = 0
            ∧ offsetAt M m v v q 0 = 0 := evolution_closed_forms

public theorem offset_evolution_challenge :
    ∀ {M m v q : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hv : 0 ≤ v) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1) (n : Nat),
      offsetAt M m v v q n
              = massFraction M m * sepAt v v q n
            ∧ offsetAt M m v v q n + offsetSectorAt M m v v q n
              = sepAt v v q n
            ∧ (sepAt v v q n ≠ 0 →
                offsetAt M m v v q n / offsetSectorAt M m v v q n
                  = M / m)
            ∧ 0 ≤ offsetAt M m v v q n
            ∧ offsetAt M m v v q n ≤ offsetAt M m v v q (n + 1) := offset_evolution

public theorem separation_attainment_challenge :
    ∀ {M m v u q : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hv : 0 < v) (_hu : 0 ≤ u) (_hq0 : 0 ≤ q) (_hq1 : q < 1)
    (T : Rat),
      (∃ n : Nat, T < sepAt v u q n)
            ∧ (∃ n : Nat, T < offsetAt M m v u q n)
            ∧ (∃ n : Nat, T < offsetSectorAt M m v u q n)
            ∧ (∃ n : Nat, T < centroidAt M m v u q n) := separation_attainment

public theorem stopping_distance_attainment_challenge :
    ∀ {u q : Rat} (_hu : 0 ≤ u) (_hq0 : 0 < q) (_hq1 : q < 1)
    {eps : Rat} (_heps : 0 < eps),
      (∃ n : Nat, gasPos u q n ≤ u / (1 - q)
              ∧ u / (1 - q) - gasPos u q n < eps)
            ∧ (∃ n : Nat, gasVel u q n < eps)
            ∧ ∀ n : Nat, gasPos u q n ≤ u / (1 - q) := stopping_distance_attainment

public theorem driven_attainment_challenge :
    ∀ {M m u q T f : Rat} (_hM : 0 < M) (_hm : 0 < m)
    {n : Nat} (_hn : 0 < n) (_hf0 : 0 < f) (_hf1 : f < 1),
      (∃ v : Rat, sepAt v u q n = T
              ∧ ∀ v' : Rat, sepAt v' u q n = T → v' = v)
            ∧ (∃ v : Rat, offsetAt M m v u q n = T
              ∧ ∀ v' : Rat, offsetAt M m v' u q n = T → v' = v)
            ∧ (∃ M' : Rat, 0 < M' ∧ massFraction M' m = f
              ∧ ∀ M'' : Rat, 0 < M'' → massFraction M'' m = f
                → M'' = M') := driven_attainment

public theorem mass_dominance_regimes_challenge :
    ∀ {M m xc xg : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hsep : xg < xc),
      (offsetSector M m xc xg < offsetGas M m xc xg ↔ m < M)
            ∧ (offsetGas M m xc xg < offsetSector M m xc xg
                ↔ M < m)
            ∧ (offsetGas M m xc xg = offsetSector M m xc xg
                ↔ M = m)
            ∧ (1 / 2 < massFraction M m ↔ m < M)
            ∧ (massFraction M m = 1 / 2 ↔ M = m) := mass_dominance_regimes

public theorem drag_regimes_challenge :
    ∀ {M m v u q : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hu : 0 < u) (_hq0 : 0 ≤ q) (_hq1 : q < 1) (n : Nat),
      sepAt v u 1 n = n * (v - u)
            ∧ offsetAt M m v v 1 n = 0
            ∧ gasVel u 0 (n + 1) = 0
            ∧ gasPos u q n ≤ u / (1 - q)
            ∧ (∀ q₂ : Rat, q < q₂ → q₂ < 1 →
                u / (1 - q) < u / (1 - q₂))
            ∧ sepAt v u q n ≤ sepAt v u 0 n := drag_regimes

public theorem speed_regimes_challenge :
    ∀ {v u q : Rat} (_hv : 0 < v) (_hu : 0 ≤ u)
    (_hq0 : 0 ≤ q) (_hq1 : q < 1) (n : Nat),
      (0 < sepAt v u q 1 ↔ u < v)
            ∧ (∃ k : Nat, 0 < sepAt v u q k)
            ∧ sepAt 0 u q n ≤ 0
            ∧ sepAt v 0 q n = n * v := speed_regimes

public theorem eventual_separation_growth_challenge :
    ∀ {v u q : Rat} (_hv : 0 < v) (_hu : 0 ≤ u)
    (_hq0 : 0 ≤ q) (_hq1 : q < 1),
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
            sepAt v u q n < sepAt v u q (n + 1) := eventual_separation_growth

public theorem identification_from_two_offsets_challenge :
    ∀ {M m xc xg : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hsep : separation xc xg ≠ 0),
      offsetGas M m xc xg / offsetSector M m xc xg = M / m
            ∧ offsetGas M m xc xg / separation xc xg
              = massFraction M m
            ∧ offsetGas M m xc xg
                / (offsetGas M m xc xg + offsetSector M m xc xg)
              = massFraction M m
            ∧ M = (M / m) * m
            ∧ (∀ M₂ : Rat, 0 < M₂ →
                offsetGas M₂ m xc xg = offsetGas M m xc xg → M₂ = M) :=
  identification_from_two_offsets

public theorem identification_obstructions_challenge :
    (¬ ∃ F : Rat → Rat → Rat, ∀ M m xc xg : Rat,
        0 < M → 0 < m → separation xc xg ≠ 0 →
        F (offsetGas M m xc xg) (offsetSector M m xc xg) = M)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M m xc xg : Rat,
        0 < M → 0 < m → separation xc xg ≠ 0 →
        F (offsetGas M m xc xg) = M / m)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M m xc xg : Rat,
        0 < M → 0 < m → separation xc xg ≠ 0 →
        F (offsetGas M m xc xg) = massFraction M m)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M m v u q : Rat,
        0 < M → 0 < m → F (offsetAt M m v u q 0) = M / m)
      ∧ (¬ ∃ F : Rat → Rat, ∀ v u q : Rat,
        0 < v → 0 ≤ u → 0 ≤ q → q < 1 →
        F (sepAt v u q 2) = q) := identification_obstructions

public theorem falsification_kill_criteria_challenge :
    ∀ {M m v q xc xg : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hv : 0 ≤ v) (_hq0 : 0 ≤ q) (_hq1 : q < 1)
    (_hsep : xg < xc) (n : Nat),
      ¬ offsetGas M m xc xg ≤ 0
            ∧ ¬ (centroid M m xc xg < xg ∨ xc < centroid M m xc xg)
            ∧ ¬ separation xc xg ≤ offsetGas M m xc xg
            ∧ (∀ r : Rat, r ≠ M / m →
                ¬ offsetGas M m xc xg / offsetSector M m xc xg = r)
            ∧ ¬ offsetAt M m v v 1 n ≠ 0
            ∧ ¬ v / (1 - q) < gasPos v q n
            ∧ ¬ sepAt v v q (n + 1) < sepAt v v q n
            ∧ ¬ offsetAt M m v v q 0 ≠ 0 := falsification_kill_criteria

public theorem capstone_cluster_collision_offset_challenge :
    ∀ {M m v q : Rat} (_hM : 0 < M) (_hm : 0 < m)
    (_hv : 0 < v) (_hq0 : 0 < q) (_hq1 : q < 1)
    {eps T : Rat} (_heps : 0 < eps) (n : Nat),
      (∀ xc xg : Rat, xg < xc →
              offsetGas M m xc xg
                  = massFraction M m * separation xc xg
                ∧ offsetGas M m xc xg / offsetSector M m xc xg
                  = M / m)
            ∧ sepAt v v q n
              = n * v - v * (1 - q ^ n) / (1 - q)
            ∧ offsetAt M m v v q n
              = massFraction M m * sepAt v v q n
            ∧ (∃ k : Nat, T < offsetAt M m v v q k)
            ∧ (∃ k : Nat, v / (1 - q) - gasPos v q k < eps)
            ∧ (1 / 2 < massFraction M m ↔ m < M)
            ∧ (¬ ∃ F : Rat → Rat, ∀ M' m' xc xg : Rat,
                0 < M' → 0 < m' → separation xc xg ≠ 0 →
                F (offsetGas M' m' xc xg) = M' / m') := capstone_cluster_collision_offset

public theorem separation_samples_inverse_challenge :
    ∀ {v u q s₁ s₂ s₃ : Rat} (_hu : 0 < u) (_hq : q < 1)
      (_at₁ : sepAt v u q 1 = s₁) (_at₂ : sepAt v u q 2 = s₂) (_at₃ : sepAt v u q 3 = s₃),
      let a := s₂ - 2 * s₁
      let b := s₃ - 2 * s₂ + s₁
      q = b / a ∧ u = a / (1 - q) ∧ v = s₁ + u := separation_samples_inverse

public theorem separation_samples_feasible_iff_challenge :
    ∀ s₁ s₂ s₃ : Rat,
      let a := s₂ - 2 * s₁
      let b := s₃ - 2 * s₂ + s₁
      (∃! parameters : Rat × Rat × Rat, separationSamplesFit s₁ s₂ s₃ parameters) ↔
        0 < a ∧ 0 ≤ b ∧ b < a ∧ 0 < s₁ + a / (1 - b / a) := separation_samples_feasible_iff

public theorem separation_samples_stability_challenge :
    ∀ {v u q v' u' q' s₁ s₂ s₃ t₁ t₂ t₃ ε differenceFloor retentionGap gasCeiling : Rat},
      separationSamplesFit s₁ s₂ s₃ (v, u, q) →
      separationSamplesFit t₁ t₂ t₃ (v', u', q') →
      0 < differenceFloor → 0 < retentionGap → differenceFloor ≤ s₂ - 2 * s₁ →
      retentionGap ≤ 1 - q → u' ≤ gasCeiling →
      |s₁ - t₁| ≤ ε → |s₂ - t₂| ≤ ε → |s₃ - t₃| ≤ ε →
      |q - q'| ≤ 7 * ε / differenceFloor ∧
      |u - u'| ≤ (3 * ε + gasCeiling * (7 * ε / differenceFloor)) / retentionGap ∧
      |v - v'| ≤ ε + (3 * ε + gasCeiling * (7 * ε / differenceFloor)) / retentionGap :=
  separation_samples_stability
