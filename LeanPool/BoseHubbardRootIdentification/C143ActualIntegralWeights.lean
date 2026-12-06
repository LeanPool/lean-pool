/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFullSupportIteration
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Cast

/-!
# C143: integer mirrors of the actual finite weight schedules

The mirror uses Int for the entire weight recurrence, including its negative
damping term. Only the degree cap n-1 is computed in Nat before casting.
The seed is the actual root-neighbor indicator, and the adjacency action is
the actual finite interior adjacency sum of the graph on Option V.

Real cast identities identify these mirrors with the accepted real beta,
shift and weight schedules at every finite stage. The accepted real bounds
then give nonnegative integer values; a positive value is at least one.
Full Option V connectedness gives this conclusion for every final weight
at exactly card V-1. No coupling or desired integrality/support premise is used.
Common rational normalization and all later scientific joins remain separate.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualIntegralWeights

open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualFullSupportIteration
open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

/-- Integer mirror of the universal bound, with the same natural degree cap. -/
def betaZ (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => 3 * ((n - 1 : ℕ) : ℤ) * betaZ n k ^ 3 + betaZ n k

/-- Integer mirror of the graph-independent coefficient in DRE3 (8). -/
def cZ (n k : ℕ) : ℤ := ((n - 1 : ℕ) : ℤ) * betaZ n k ^ 2 + 1

theorem betaZ_cast (n k : ℕ) : (betaZ n k : ℝ) = beta n k := by
  induction k with
  | zero => norm_num [betaZ, beta]
  | succ k ih =>
    simp only [betaZ, beta, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast, ih]

theorem cZ_cast (n k : ℕ) : (cZ n k : ℝ) = c n k := by
  simp only [cZ, c, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_one, betaZ_cast]

theorem betaZ_nonneg (n k : ℕ) : 0 ≤ betaZ n k := by
  apply (Int.cast_nonneg_iff (R := ℝ)).mp
  rw [betaZ_cast]
  exact beta_nonneg n k

theorem beta_integral_nonneg (n k : ℕ) :
    ∃ z : ℤ, 0 ≤ z ∧ (z : ℝ) = beta n k :=
  ⟨betaZ n k, betaZ_nonneg n k, betaZ_cast n k⟩

variable {V : Type u} [Fintype V]

/-- The same finite adjacency action, evaluated in the integer ring. -/
def adjacencyZ (G : SimpleGraph (Option V)) (w : V → ℤ) (i : V) : ℤ :=
  ∑ j, if G.Adj (some i) (some j) then w j else 0

theorem adjacencyZ_cast (G : SimpleGraph (Option V)) (w : V → ℤ) (i : V) :
    (adjacencyZ G w i : ℝ) = adjacency G (fun j => (w j : ℝ)) i := by
  classical
  unfold adjacencyZ adjacency
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- Exact integer polynomial mirror of DRE3 (9); subtraction is in Int. -/
def weightsZ (G : SimpleGraph (Option V)) : ℕ → V → ℤ
  | 0 => fun i => if G.Adj none (some i) then 1 else 0
  | k + 1 => fun i =>
      cZ (Fintype.card V) k * weightsZ G k i +
        2 * adjacencyZ G (fun j =>
          (weightsZ G k j * weightsZ G k j) * weightsZ G k j) i -
        (weightsZ G k i * weightsZ G k i) * adjacencyZ G (weightsZ G k) i

/-- The mirror identifies the actual accepted weights, rather than new weights. -/
theorem weightsZ_cast (G : SimpleGraph (Option V)) (k : ℕ) :
    ∀ i, (weightsZ G k i : ℝ) = weights G k i := by
  classical
  induction k with
  | zero =>
    intro i
    simp only [weightsZ, weights, rootNeighborWeight]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i
    rw [weights_succ G k i]
    simp only [weightsZ, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, cZ_cast, adjacencyZ_cast, ih, squareWeight]
    rfl

/-- Integer bounds are inherited through the exact real-cast identities. -/
theorem weightsZ_bounds (G : SimpleGraph (Option V)) (k : ℕ) (i : V) :
    0 ≤ weightsZ G k i ∧ weightsZ G k i ≤ betaZ (Fintype.card V) k := by
  constructor
  · apply (Int.cast_nonneg_iff (R := ℝ)).mp
    rw [weightsZ_cast]
    exact (weights_bounds G k i).1
  · apply (Int.cast_le (R := ℝ)).mp
    rw [weightsZ_cast, betaZ_cast]
    exact (weights_bounds G k i).2

theorem weights_integral_nonneg (G : SimpleGraph (Option V)) (k : ℕ) (i : V) :
    ∃ z : ℤ, 0 ≤ z ∧ (z : ℝ) = weights G k i :=
  ⟨weightsZ G k i, (weightsZ_bounds G k i).1, weightsZ_cast G k i⟩

/-- Positivity at any finite stage forces a positive integer mirror. -/
theorem weightsZ_one_le_of_pos (G : SimpleGraph (Option V)) (k : ℕ) (i : V)
    (hi : 0 < weights G k i) : 1 ≤ weightsZ G k i := by
  have hz : (0 : ℤ) < weightsZ G k i := by
    apply (Int.cast_pos (R := ℝ)).mp
    rwa [weightsZ_cast]
  omega

theorem weights_one_le_of_pos (G : SimpleGraph (Option V)) (k : ℕ) (i : V)
    (hi : 0 < weights G k i) : 1 ≤ weights G k i := by
  have hz := weightsZ_one_le_of_pos G k i hi
  have hr : ((1 : ℤ) : ℝ) ≤ (weightsZ G k i : ℝ) :=
    (Int.cast_le (R := ℝ)).mpr hz
  simpa only [Int.cast_one, weightsZ_cast] using hr

/-- Every final actual weight on a connected full graph is at least one. -/
theorem connected_weights_one_le (G : SimpleGraph (Option V))
    (hG : G.Connected) (i : V) :
    1 ≤ weights G (Fintype.card V - 1) i :=
  weights_one_le_of_pos G (Fintype.card V - 1) i
    (weights_pos_at_card_sub_one G hG i)

/-- The final actual values have exhibited bounded positive integer witnesses. -/
theorem connected_final_integer_weights (G : SimpleGraph (Option V))
    (hG : G.Connected) (i : V) :
    ∃ z : ℤ, (z : ℝ) = weights G (Fintype.card V - 1) i ∧
      1 ≤ z ∧ z ≤ betaZ (Fintype.card V) (Fintype.card V - 1) := by
  exact ⟨weightsZ G (Fintype.card V - 1) i,
    weightsZ_cast G (Fintype.card V - 1) i,
    weightsZ_one_le_of_pos G (Fintype.card V - 1) i
      (weights_pos_at_card_sub_one G hG i),
    (weightsZ_bounds G (Fintype.card V - 1) i).2⟩

end AbPhLean.C143ActualIntegralWeights
