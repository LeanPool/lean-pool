/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ShellsortMean.HarvestFullSchedule
public import LeanPool.ShellsortMean.PhysicalKeyOptimum
public import LeanPool.ShellsortMean.VerifiedOptimum
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_size_indexed_family :
    ∃ (W : ℕ → Shellsort.HarvestBlockIteration.PositiveWord),
      ∀ (n : ℕ),
        2 ≤ n →
          List.Pairwise (fun (x1 x2 : ℕ) ↦ x1 > x2)
              (List.map (Subtype.val (p := fun (k : ℕ) ↦ 0 < k)) (W n)) ∧
            (∀ k ∈ W n, (↑k : ℕ) < n) ∧
              (List.map (Subtype.val (p := fun (k : ℕ) ↦ 0 < k)) (W n)).getLast? =
                  Option.some 1 ∧
                (∀ (p : Shellsort.RankPlacement n),
                    Shellsort.sortWord p
                        (List.map (Subtype.val (p := fun (k : ℕ) ↦ 0 < k)) (W n)) =
                      Equiv.refl (Fin n)) ∧
                  List.length (W n) ≤ Nat.log 2 n ∧
                    (Shellsort.uniformAverage (n := n) fun (p : Shellsort.RankPlacement n) ↦
                        (↑(Shellsort.ordinaryWordComparisons p (W n)) : ℝ)) ≤
                      (1 + 2 ^ 165) * (↑n : ℝ) * Real.logb 2 (↑n : ℝ) :=
  _root_.Shellsort.HarvestFullSchedule.exists_size_indexed_family

public theorem problem_exists_optimal_executed_family :
    ∃ (W : ℕ → Shellsort.HarvestBlockIteration.PositiveWord),
      ∀ (n : ℕ),
        2 ≤ n →
          Shellsort.PredeterminedOptimum.Legal n (W n) ∧
            (∀ (p : Shellsort.RankPlacement n),
                (Shellsort.HarvestOperationalAudit.runWord
                      (Shellsort.HarvestOperationalAudit.slots p) (W n)).1 =
                  Vector.ofFn id) ∧
              (∀ (v : Shellsort.HarvestBlockIteration.PositiveWord),
                  Shellsort.PredeterminedOptimum.Legal n v →
                    Shellsort.PredeterminedOptimum.arrayMean n (W n) ≤
                      Shellsort.PredeterminedOptimum.arrayMean n v) ∧
                (↑n : ℝ) * Real.logb 2 (↑n : ℝ) / 2 ≤ Real.logb 2 (↑n.factorial : ℝ) ∧
                  Real.logb 2 (↑n.factorial : ℝ) ≤
                      Shellsort.PredeterminedOptimum.arrayMean n (W n) ∧
                    Shellsort.PredeterminedOptimum.arrayMean n (W n) ≤
                      (1 + 2 ^ 165) * (↑n : ℝ) * Real.logb 2 (↑n : ℝ) :=
  _root_.Shellsort.PredeterminedOptimum.exists_optimal_executed_family

public theorem problem_exists_uniform_family_for_physical_keys :
    ∃ (W : ℕ → Shellsort.HarvestBlockIteration.PositiveWord),
      ∀ (n : ℕ),
        2 ≤ n →
          Shellsort.PredeterminedOptimum.Legal n (W n) ∧
            ∀ (α : Type) [LinearOrder α] (s : Finset α) (hs : s.card = n),
              (∀ (b : Fin n ≃ ↥s),
                  (Shellsort.HarvestOperationalAudit.runWord
                        (Shellsort.PhysicalKeyOptimum.physicalArray b) (W n)).1 =
                    Vector.ofFn (⇑(s.orderEmbOfFin hs) : Fin n → α)) ∧
                (∀ (v : Shellsort.HarvestBlockIteration.PositiveWord),
                    Shellsort.PredeterminedOptimum.Legal n v →
                      Shellsort.PhysicalKeyOptimum.physicalMean n s (W n) ≤
                        Shellsort.PhysicalKeyOptimum.physicalMean n s v) ∧
                  (↑n : ℝ) * Real.logb 2 (↑n : ℝ) / 2 ≤ Real.logb 2 (↑n.factorial : ℝ) ∧
                    Real.logb 2 (↑n.factorial : ℝ) ≤
                        Shellsort.PhysicalKeyOptimum.physicalMean n s (W n) ∧
                      Shellsort.PhysicalKeyOptimum.physicalMean n s (W n) ≤
                        (1 + 2 ^ 165) * (↑n : ℝ) * Real.logb 2 (↑n : ℝ) :=
  _root_.Shellsort.PhysicalKeyOptimum.exists_uniform_family_for_physical_keys
