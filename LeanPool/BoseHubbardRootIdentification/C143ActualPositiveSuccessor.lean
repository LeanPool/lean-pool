/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualWeightedTransfer
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin

/-!
# C143: quantitative one-layer positive-support successor

The scalar results use the weighted-transfer scalar definitions only; the final
Recipe corollary additionally uses its operator theorem.

For arbitrary finite V and the actual graph on Option V, put d=card V-1 in Nat,
c=d*beta^2+1, and w'=c*w+transferWeight G w. Under 0<=w_i<=beta and beta>=0,
we prove the exact bounds and positive-support equivalence in section 3,
equations (5)--(6), of the copied DERIVATION_API_COST.md.
There is no connectivity hypothesis, division by d, iteration, full-support
claim, common normalizer, occupation/shell claim or physical-response claim.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualPositiveSuccessor

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open scoped BigOperators

universe u

/-- A loopless interior vertex has at most this many interior neighbors. -/
def interiorDegreeCap (V : Type u) [Fintype V] : ℕ := Fintype.card V - 1

/-- Linear shift that preserves nonnegativity at weight bound `beta`. -/
def positivityShift (V : Type u) [Fintype V] (beta : ℝ) : ℝ :=
  (interiorDegreeCap V : ℝ) * beta ^ 2 + 1

/-- Uniform upper bound on the next weight from bound `beta`. -/
def successorBound (V : Type u) [Fintype V] (beta : ℝ) : ℝ :=
  3 * (interiorDegreeCap V : ℝ) * beta ^ 3 + beta

variable {V : Type u} [Fintype V]

/-- One step of the interior transfer with the positivity-preserving shift. -/
def successorWeight (G : SimpleGraph (Option V)) (beta : ℝ) (w : V → ℝ) : V → ℝ :=
  fun i => positivityShift V beta * w i + transferWeight G w i

/-- All adjacency summands are nonnegative, including absent edges. -/
theorem adjacency_nonneg (G : SimpleGraph (Option V)) (w : V → ℝ)
    (hw : ∀ j, 0 ≤ w j) (i : V) : 0 ≤ adjacency G w i := by
  classical
  unfold adjacency
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hw j
  · exact le_rfl

/-- Delete the diagonal before bounding; Nat subtraction also covers card V=0. -/
theorem adjacency_le_degree_mul (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ) (hw : ∀ j, w j ≤ beta) (i : V) :
    adjacency G w i ≤ (interiorDegreeCap V : ℝ) * beta := by
  classical
  have he : (∑ j ∈ Finset.univ.erase i,
      if G.Adj (some i) (some j) then w j else 0) = adjacency G w i := by
    unfold adjacency
    apply Finset.sum_erase
    simp
  calc
    adjacency G w i = ∑ j ∈ Finset.univ.erase i,
        if G.Adj (some i) (some j) then w j else 0 := he.symm
    _ ≤ ∑ _j ∈ Finset.univ.erase i, beta := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact hw j
      · exact hbeta
    _ = (interiorDegreeCap V : ℝ) * beta := by
      simp [interiorDegreeCap, nsmul_eq_mul]

omit [Fintype V] in
theorem cubeWeight_nonneg (w : V → ℝ) (hw : ∀ j, 0 ≤ w j) (i : V) :
    0 ≤ cubeWeight w i :=
  mul_nonneg (mul_nonneg (hw i) (hw i)) (hw i)

omit [Fintype V] in
theorem cubeWeight_le_cube (beta : ℝ) (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    cubeWeight w i ≤ beta ^ 3 := by
  change (w i * w i) * w i ≤ beta ^ 3
  calc
    (w i * w i) * w i ≤ (beta * beta) * beta :=
      mul_le_mul (mul_le_mul (hwle i) (hwle i) (hw0 i) hbeta)
        (hwle i) (hw0 i) (mul_nonneg hbeta hbeta)
    _ = beta ^ 3 := by ring

/-- Both linear and cubic adjacency bounds for the same actual graph. -/
theorem adjacency_bounds (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    (0 ≤ adjacency G w i ∧ adjacency G w i ≤ (interiorDegreeCap V : ℝ) * beta) ∧
    (0 ≤ adjacency G (cubeWeight w) i ∧
      adjacency G (cubeWeight w) i ≤ (interiorDegreeCap V : ℝ) * beta ^ 3) := by
  refine ⟨⟨adjacency_nonneg G w hw0 i,
    adjacency_le_degree_mul G beta hbeta w hwle i⟩, ?_⟩
  exact ⟨adjacency_nonneg G (cubeWeight w) (cubeWeight_nonneg w hw0) i,
    adjacency_le_degree_mul G (beta ^ 3) (pow_nonneg hbeta 3)
      (cubeWeight w) (cubeWeight_le_cube beta hbeta w hw0 hwle) i⟩

/-- The negative transfer term is bounded by the compensating part of c*w. -/
theorem damping_le_shift_part (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    squareWeight w i * adjacency G w i ≤
      (interiorDegreeCap V : ℝ) * beta ^ 2 * w i := by
  have hs : squareWeight w i ≤ beta * w i :=
    mul_le_mul_of_nonneg_right (hwle i) (hw0 i)
  calc
    squareWeight w i * adjacency G w i ≤
        (beta * w i) * ((interiorDegreeCap V : ℝ) * beta) :=
      mul_le_mul hs (adjacency_le_degree_mul G beta hbeta w hwle i)
        (adjacency_nonneg G w hw0 i) (mul_nonneg hbeta (hw0 i))
    _ = (interiorDegreeCap V : ℝ) * beta ^ 2 * w i := by ring

theorem positivityShift_nonneg (beta : ℝ) : 0 ≤ positivityShift V beta := by
  unfold positivityShift
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg beta)) (by norm_num)

/-- Equation (5), lower inequality, with its actual cubic adjacency term. -/
theorem successor_lower_bound (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    w i + 2 * adjacency G (cubeWeight w) i ≤ successorWeight G beta w i := by
  have hd := damping_le_shift_part G beta hbeta w hw0 hwle i
  calc
    w i + 2 * adjacency G (cubeWeight w) i ≤
        w i + 2 * adjacency G (cubeWeight w) i +
          ((interiorDegreeCap V : ℝ) * beta ^ 2 * w i -
            squareWeight w i * adjacency G w i) :=
      le_add_of_nonneg_right (sub_nonneg.mpr hd)
    _ = successorWeight G beta w i := by
      unfold successorWeight positivityShift transferWeight
      ring

theorem successor_nonneg (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    0 ≤ successorWeight G beta w i := by
  exact le_trans (add_nonneg (hw0 i)
    (mul_nonneg (by norm_num) (adjacency_nonneg G (cubeWeight w)
      (cubeWeight_nonneg w hw0) i)))
    (successor_lower_bound G beta hbeta w hw0 hwle i)

/-- Equation (5), exact universal upper bound 3*d*beta^3+beta. -/
theorem successor_upper_bound (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    successorWeight G beta w i ≤ successorBound V beta := by
  have hd0 : 0 ≤ squareWeight w i * adjacency G w i :=
    mul_nonneg (mul_nonneg (hw0 i) (hw0 i)) (adjacency_nonneg G w hw0 i)
  have hac := (adjacency_bounds G beta hbeta w hw0 hwle i).2.2
  calc
    successorWeight G beta w i =
        positivityShift V beta * w i + 2 * adjacency G (cubeWeight w) i -
          squareWeight w i * adjacency G w i := by
      unfold successorWeight transferWeight
      ring
    _ ≤ positivityShift V beta * w i + 2 * adjacency G (cubeWeight w) i :=
      sub_le_self _ hd0
    _ ≤ positivityShift V beta * beta +
        2 * ((interiorDegreeCap V : ℝ) * beta ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left (hwle i) (positivityShift_nonneg beta))
        (mul_le_mul_of_nonneg_left hac (by norm_num))
    _ = successorBound V beta := by
      unfold positivityShift successorBound
      ring

/-- Positive cubic adjacency is exactly existence of a positive interior neighbor. -/
theorem adjacency_cube_pos_iff (G : SimpleGraph (Option V)) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (i : V) :
    0 < adjacency G (cubeWeight w) i ↔
      ∃ j, G.Adj (some i) (some j) ∧ 0 < w j := by
  classical
  have hf : ∀ j ∈ (Finset.univ : Finset V),
      0 ≤ if G.Adj (some i) (some j) then cubeWeight w j else 0 := by
    intro j _
    split_ifs
    · exact cubeWeight_nonneg w hw0 j
    · exact le_rfl
  unfold adjacency
  rw [Finset.sum_pos_iff_of_nonneg hf]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hadj : G.Adj (some i) (some j)
    · have hc : 0 < cubeWeight w j := by simpa [hadj] using hj
      refine ⟨j, hadj, ?_⟩
      by_contra hn
      have hz : w j = 0 := le_antisymm (le_of_not_gt hn) (hw0 j)
      simp [cubeWeight, squareWeight, hz] at hc
    · simp [hadj] at hj
  · rintro ⟨j, hadj, hj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    have hc : 0 < cubeWeight w j := mul_pos (mul_pos hj hj) hj
    simpa [hadj] using hc

/-- At an old zero no shift or damping survives. -/
theorem successor_at_zero (G : SimpleGraph (Option V)) (beta : ℝ) (w : V → ℝ)
    (i : V) (hi : w i = 0) :
    successorWeight G beta w i = 2 * adjacency G (cubeWeight w) i := by
  simp [successorWeight, transferWeight, squareWeight, hi]

/-- Equation (6): exactly one interior graph layer, with no connectivity premise. -/
theorem successor_pos_iff (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) (i : V) :
    0 < successorWeight G beta w i ↔
      0 < w i ∨ ∃ j, G.Adj (some i) (some j) ∧ 0 < w j := by
  have hl := successor_lower_bound G beta hbeta w hw0 hwle i
  have ha0 := adjacency_nonneg G (cubeWeight w) (cubeWeight_nonneg w hw0) i
  constructor
  · intro hp
    by_cases hi : 0 < w i
    · exact Or.inl hi
    · have hz : w i = 0 := le_antisymm (le_of_not_gt hi) (hw0 i)
      rw [successor_at_zero G beta w i hz] at hp
      have ha : 0 < adjacency G (cubeWeight w) i := by linarith
      exact Or.inr ((adjacency_cube_pos_iff G w hw0 i).mp ha)
  · rintro (hi | hn)
    · linarith
    · have ha := (adjacency_cube_pos_iff G w hw0 i).mpr hn
      have hi0 := hw0 i
      linarith

/-- The complete one-step scalar interface; all quantifiers include empty V. -/
theorem positive_successor_spec (G : SimpleGraph (Option V)) (beta : ℝ)
    (hbeta : 0 ≤ beta) (w : V → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwle : ∀ j, w j ≤ beta) :
    ∀ i, (w i + 2 * adjacency G (cubeWeight w) i ≤ successorWeight G beta w i) ∧
      (0 ≤ w i + 2 * adjacency G (cubeWeight w) i) ∧
      (successorWeight G beta w i ≤ successorBound V beta) ∧
      (0 < successorWeight G beta w i ↔
        0 < w i ∨ ∃ j, G.Adj (some i) (some j) ∧ 0 < w j) := by
  intro i
  exact ⟨successor_lower_bound G beta hbeta w hw0 hwle i,
    add_nonneg (hw0 i) (mul_nonneg (by norm_num)
      (adjacency_nonneg G (cubeWeight w) (cubeWeight_nonneg w hw0) i)),
    successor_upper_bound G beta hbeta w hw0 hwle i,
    successor_pos_iff G beta hbeta w hw0 hwle i⟩

/-- In a subsingleton interior, looplessness kills every adjacency summand. -/
theorem adjacency_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph (Option V)) (w : V → ℝ) (i : V) : adjacency G w i = 0 := by
  classical
  unfold adjacency
  apply Finset.sum_eq_zero
  intro j _
  have hj : j = i := Subsingleton.elim j i
  subst j
  simp

/-- Singleton interiors give c=1 and the exact unchanged weight, for arbitrary w. -/
theorem successor_eq_self_of_card_eq_one (G : SimpleGraph (Option V)) (beta : ℝ)
    (w : V → ℝ) (hcard : Fintype.card V = 1) : successorWeight G beta w = w := by
  let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  funext i
  simp [successorWeight, transferWeight, positivityShift, interiorDegreeCap,
    hcard, adjacency_eq_zero_of_subsingleton]

/-- The empty-interior recurrence is the unique empty function. -/
theorem successor_eq_self_of_isEmpty [IsEmpty V] (G : SimpleGraph (Option V))
    (beta : ℝ) (w : V → ℝ) : successorWeight G beta w = w := by
  funext i
  exact isEmptyElim i

/--
Immediate conditional operator join. The input is an exhibited actual evaluation,
not a supplied desired support or accessibility statement.
-/
theorem actual_positive_successor_paired_access (G : SimpleGraph (Option V))
    (beta J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (R : Recipe) (w : V → ℝ)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight w) :
    Recipe.eval G (J : ℂ) (U : ℂ) (successorRecipe (positivityShift V beta) J U R) =
        bWeight (successorWeight G beta w) ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (successorRecipe (positivityShift V beta) J U R)) =
        bWeightPlus (successorWeight G beta w) ∧
    Access G (J : ℂ) (U : ℂ) (bWeight (successorWeight G beta w)) ∧
    Access G (J : ℂ) (U : ℂ) (bWeightPlus (successorWeight G beta w)) := by
  exact actual_successor_paired_access G (positivityShift V beta) J U hJ hU R w hR

end AbPhLean.C143ActualPositiveSuccessor
