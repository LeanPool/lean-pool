/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ErdosMatchingThree
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Finset MeasureTheory ProbabilityTheory

public theorem problem_uniform_bound :
    ∀ (r n : ℕ), 1 ≤ r → (3 * r : ℝ) + 10 * Real.sqrt r ≤ n →
      ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, S.card = r) →
        (¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
          X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
        F.card ≤ n.choose r - (n - 2).choose r ∧
          (2 ≤ r → (F.card = n.choose r - (n - 2).choose r ↔
            ∃ u v : Fin n, u ≠ v ∧
              F = univ.filter fun S => S.card = r ∧ (u ∈ S ∨ v ∈ S))) :=
  UniformEMC.U1

public theorem problem_uniform_large_rank :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ 3 * r + 1,
      ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, S.card = r) →
        (¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
          X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
        F.card ≤ n.choose r - (n - 2).choose r ∧
          (F.card = n.choose r - (n - 2).choose r ↔
            ∃ u v : Fin n, u ≠ v ∧
              F = univ.filter fun S => S.card = r ∧ (u ∈ S ∨ v ∈ S)) :=
  UniformEMC.U2

public theorem problem_biased_bound :
    ∀ (m : ℕ) (A : Finset (Finset (Fin m))), ∅ ∉ A → FullEMC.NoThreeDisjoint A →
      ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 3), FullEMC.muP p A ≤ 1 - (1 - p) ^ 2 :=
  FullEMC.emc_p_le_third

public theorem problem_biased_equality :
    ∀ {m : ℕ} {A : Finset (Finset (Fin m))}, ∅ ∉ A → FullEMC.NoThreeDisjoint A →
      ∀ {p : ℝ}, p ∈ Set.Ioc (0 : ℝ) (1 / 3) →
        (FullEMC.muP p A = 1 - (1 - p) ^ 2 ↔
          ∃ u v : Fin m, u ≠ v ∧ A = FullEMC.starOn u v) :=
  FullEMC.emc_eq_iff

public theorem problem_csoka_countable :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {p : ℝ}, p ∈ Set.Ioc (0 : ℝ) (1 / 3) →
      ∀ {ξ : ℕ → Ω → ℝ}, (∀ i, Measurable (ξ i)) → iIndepFun ξ μ →
        (∀ i, μ.real {ω | ξ i ω = 1} = p) →
        (∀ i, μ.real {ω | ξ i ω = 0} = 1 - p) →
        ∀ {t : ℝ}, 1 / 3 < t →
          ∀ {c : ℕ → ℝ}, (∀ i, 0 ≤ c i) → HasSum c 1 →
            μ.real {ω | t ≤ ∑' i, c i * ξ i ω} ≤ 1 - (1 - p) ^ 2 :=
  FullEMC.csoka_countable

public theorem problem_uniform_all_ground_sets :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n, ∀ F : Finset (Finset (Fin n)),
      (∀ S ∈ F, S.card = r) →
      (¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
        X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
      F.card ≤ max ((3 * r - 1).choose r) (n.choose r - (n - 2).choose r) :=
  UniformEMC.EMC_all_n

public theorem problem_csoka_near_diagonal :
    1 - (1 - (0.38 : ℝ)) ^ 2 < FullEMC.piP 0.38 0.4 :=
  FullEMC.csoka_near_diagonal
