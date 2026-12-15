/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualPositiveSuccessor
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic

/-!
# C143: the actual finite universal positive-support iteration

For n interior vertices, beta_0=1, beta_(k+1)=3*(n-1)*beta_k^3+beta_k,
and c_k=(n-1)*beta_k^2+1, with subtraction performed in Nat before casting.
The Recipe schedule depends only on n,J,U,k. Its evaluations are the actual
root-neighbor-indicator weights iterated by the accepted successorWeight.
Full connectedness on Option V gives strict positivity at exactly n-1.
No connectivity of the induced interior graph is assumed.

This packet proves the finite real bounds, support propagation and actual
paired Access join only. Integrality, rational common normalization, moment
recovery, occupation/shell and the physical response bridge remain separate.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualFullSupportIteration

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualPositiveSuccessor

universe u

attribute [local instance] Classical.propDecidable

/-- The universal real bound; the degree cap is natural subtraction. -/
def beta (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 3 * ((n - 1 : ℕ) : ℝ) * beta n k ^ 3 + beta n k

/-- The graph-independent shift c_k from DRE3 equation (8). -/
def c (n k : ℕ) : ℝ := ((n - 1 : ℕ) : ℝ) * beta n k ^ 2 + 1

/-- Existing Recipe syntax, with coefficients independent of the graph. -/
def recipe (n : ℕ) (J U : ℝ) : ℕ → Recipe
  | 0 => .neighbor
  | k + 1 => successorRecipe (c n k) J U (recipe n J U k)

variable {V : Type u} [Fintype V]

/-- The actual root seed and the accepted actual successor, without abstractions. -/
def weights (G : SimpleGraph (Option V)) : ℕ → V → ℝ
  | 0 => rootNeighborWeight G
  | k + 1 => successorWeight G (beta (Fintype.card V) k) (weights G k)

/-- Interior sites carrying positive weight after `k` iterations. -/
def support (G : SimpleGraph (Option V)) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun i => 0 < weights G k i)

/-- Interior sites adjacent to a site of `s` through an interior edge. -/
def interiorNeighborhood (G : SimpleGraph (Option V)) (s : Finset V) : Finset V :=
  Finset.univ.filter (fun i => ∃ j, G.Adj (some i) (some j) ∧ j ∈ s)

@[simp] theorem mem_support (G : SimpleGraph (Option V)) (k : ℕ) (i : V) :
    i ∈ support G k ↔ 0 < weights G k i := by
  classical
  simp [support]

@[simp] theorem mem_interiorNeighborhood (G : SimpleGraph (Option V))
    (s : Finset V) (i : V) :
    i ∈ interiorNeighborhood G s ↔ ∃ j, G.Adj (some i) (some j) ∧ j ∈ s := by
  classical
  simp [interiorNeighborhood]

theorem beta_nonneg (n k : ℕ) : 0 ≤ beta n k := by
  induction k with
  | zero => norm_num [beta]
  | succ k ih =>
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (pow_nonneg ih 3)) ih

/-- The empty and singleton bound schedules are identically one. -/
theorem beta_eq_one_of_le_one (n k : ℕ) (hn : n ≤ 1) : beta n k = 1 := by
  have hd : n - 1 = 0 := by omega
  induction k with
  | zero => rfl
  | succ k ih => simp [beta, hd, ih]

/-- The recurrence is exactly DRE3 (9), including the negative transfer term. -/
theorem weights_succ (G : SimpleGraph (Option V)) (k : ℕ) (i : V) :
    weights G (k + 1) i = c (Fintype.card V) k * weights G k i +
      2 * adjacency G (cubeWeight (weights G k)) i -
      squareWeight (weights G k) i * adjacency G (weights G k) i := by
  change positivityShift V (beta (Fintype.card V) k) * weights G k i +
    transferWeight G (weights G k) i = _
  unfold positivityShift interiorDegreeCap c transferWeight
  ring

/-- Joint nonnegativity and the universal graph-independent bound, at every stage. -/
theorem weights_bounds (G : SimpleGraph (Option V)) (k : ℕ) :
    ∀ i, 0 ≤ weights G k i ∧ weights G k i ≤ beta (Fintype.card V) k := by
  classical
  induction k with
  | zero =>
    intro i
    simp only [weights, beta, rootNeighborWeight]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i
    exact ⟨successor_nonneg G _ (beta_nonneg _ k) (weights G k)
        (fun j => (ih j).1) (fun j => (ih j).2) i,
      successor_upper_bound G _ (beta_nonneg _ k) (weights G k)
        (fun j => (ih j).1) (fun j => (ih j).2) i⟩

theorem weights_pos_succ_iff (G : SimpleGraph (Option V)) (k : ℕ) (i : V) :
    0 < weights G (k + 1) i ↔
      0 < weights G k i ∨ ∃ j, G.Adj (some i) (some j) ∧ 0 < weights G k j := by
  exact successor_pos_iff G _ (beta_nonneg _ k) (weights G k)
    (fun j => (weights_bounds G k j).1) (fun j => (weights_bounds G k j).2) i

/-- Exact one-layer support propagation, including both directions. -/
theorem support_succ (G : SimpleGraph (Option V)) (k : ℕ) :
    support G (k + 1) = support G k ∪ interiorNeighborhood G (support G k) := by
  classical
  ext i
  simp only [Finset.mem_union, mem_support, mem_interiorNeighborhood]
  exact weights_pos_succ_iff G k i

theorem support_subset_succ (G : SimpleGraph (Option V)) (k : ℕ) :
    support G k ⊆ support G (k + 1) := by
  intro i hi
  exact (mem_support G (k + 1) i).mpr
    ((weights_pos_succ_iff G k i).mpr (Or.inl ((mem_support G k i).mp hi)))

theorem support_monotone (G : SimpleGraph (Option V)) : Monotone (support G) :=
  monotone_nat_of_le_succ (support_subset_succ G)

/-- Every root neighbor persists. This excludes the root from a later cut edge. -/
theorem root_neighbor_mem_support (G : SimpleGraph (Option V)) (k : ℕ)
    (i : V) (hi : G.Adj none (some i)) : i ∈ support G k := by
  apply support_monotone G (Nat.zero_le k)
  apply (mem_support G 0 i).mpr
  simp [weights, rootNeighborWeight, hi]

omit [Fintype V] in
/-- A local walk-boundary extraction on the actual full rooted graph. -/
private theorem walk_boundary (G : SimpleGraph (Option V))
    (Q : Option V → Prop) {x y : Option V} (p : G.Walk x y) :
    Q x → ¬Q y → ∃ a b, G.Adj a b ∧ Q a ∧ ¬Q b := by
  classical
  induction p with
  | nil =>
    intro hx hy
    exact (hy hx).elim
  | @cons x z y hxz p ih =>
    intro hx hy
    by_cases hz : Q z
    · exact ih hz hy
    · exact ⟨x, z, hxz, hx, hz⟩

theorem initial_support_nonempty (G : SimpleGraph (Option V))
    (hG : G.Connected) (hV : Nonempty V) : (support G 0).Nonempty := by
  classical
  obtain ⟨i⟩ := hV
  obtain ⟨x, hx⟩ := SimpleGraph.Reachable.nonempty_neighborSet_left
    (by simp : (none : Option V) ≠ some i) (hG none (some i))
  cases x with
  | none => exact (G.irrefl hx).elim
  | some j => exact ⟨j, root_neighbor_mem_support G 0 j hx⟩

/-- Full connectedness supplies a new interior vertex whenever support is proper. -/
theorem support_gains_vertex (G : SimpleGraph (Option V)) (hG : G.Connected)
    (k : ℕ) (hk : support G k ≠ Finset.univ) :
    ∃ b, b ∉ support G k ∧ b ∈ support G (k + 1) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, j ∉ support G k := by
    by_contra hn
    apply hk
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hn ⟨i, hi⟩
  let Q : Option V → Prop
    | none => True
    | some i => i ∈ support G k
  obtain ⟨p⟩ := hG none (some j)
  obtain ⟨x, y, hxy, hx, hy⟩ := walk_boundary G Q p trivial hj
  cases y with
  | none => exact (hy trivial).elim
  | some b =>
    cases x with
    | none =>
      exact (hy (root_neighbor_mem_support G k b hxy)).elim
    | some a =>
      refine ⟨b, hy, (mem_support G (k + 1) b).mpr ?_⟩
      exact (weights_pos_succ_iff G k b).mpr
        (Or.inr ⟨a, hxy.symm, (mem_support G k a).mp hx⟩)

theorem support_ssubset_succ (G : SimpleGraph (Option V)) (hG : G.Connected)
    (k : ℕ) (hk : support G k ≠ Finset.univ) :
    support G k ⊂ support G (k + 1) := by
  classical
  obtain ⟨b, hb, hb'⟩ := support_gains_vertex G hG k hk
  exact (Finset.ssubset_iff_of_subset (support_subset_succ G k)).mpr ⟨b, hb', hb⟩

/-- The finite growth invariant starts at one root neighbor, rather than zero. -/
theorem support_full_or_card_lower (G : SimpleGraph (Option V))
    (hG : G.Connected) (hV : Nonempty V) (k : ℕ) :
    support G k = Finset.univ ∨ k + 1 ≤ (support G k).card := by
  classical
  induction k with
  | zero =>
    exact Or.inr (Finset.one_le_card.mpr (initial_support_nonempty G hG hV))
  | succ k ih =>
    by_cases hk : support G k = Finset.univ
    · left
      ext i
      simp only [Finset.mem_univ, iff_true]
      apply support_subset_succ G k
      rw [hk]
      exact Finset.mem_univ i
    · right
      have hl := ih.resolve_left hk
      have hg := Finset.card_lt_card (support_ssubset_succ G hG k hk)
      omega

/-- Exact universal n-1 stage. Empty V is vacuous; singleton V needs zero steps. -/
theorem support_eq_univ_at_card_sub_one (G : SimpleGraph (Option V))
    (hG : G.Connected) : support G (Fintype.card V - 1) = Finset.univ := by
  classical
  by_cases hV : Nonempty V
  · rcases support_full_or_card_lower G hG hV (Fintype.card V - 1) with hf | hl
    · exact hf
    · apply Finset.eq_univ_of_card
      have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
      have hu := Finset.card_le_univ (support G (Fintype.card V - 1))
      omega
  · ext i
    exact (hV ⟨i⟩).elim

theorem weights_pos_at_card_sub_one (G : SimpleGraph (Option V))
    (hG : G.Connected) (i : V) : 0 < weights G (Fintype.card V - 1) i := by
  apply (mem_support G (Fintype.card V - 1) i).mp
  rw [support_eq_univ_at_card_sub_one G hG]
  exact Finset.mem_univ i

/-- Only the inherited divisions by J and U need nonzero couplings. -/
theorem recipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (recipe (Fintype.card V) J U k) =
      bWeight (weights G k) := by
  induction k with
  | zero => exact neighbor_seed_eval G J U
  | succ k ih =>
    change Recipe.eval G (J : ℂ) (U : ℂ)
      (successorRecipe (positivityShift V (beta (Fintype.card V) k)) J U
        (recipe (Fintype.card V) J U k)) =
      bWeight (successorWeight G (beta (Fintype.card V) k) (weights G k))
    exact (actual_positive_successor_paired_access G (beta (Fintype.card V) k) J U hJ hU
      (recipe (Fintype.card V) J U k) (weights G k) ih).1

theorem reverse_recipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (recipe (Fintype.card V) J U k)) = bWeightPlus (weights G k) :=
  reverse_collective_eval G J U (recipe (Fintype.card V) J U k) (weights G k)
    (recipe_eval G J U hJ hU k)

/-- Both evaluated orientations have the existing factorial Pair and all Access tags. -/
theorem recipe_paired_access (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (recipe (Fintype.card V) J U k) =
        bWeight (weights G k) ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (recipe (Fintype.card V) J U k)) = bWeightPlus (weights G k) ∧
    Pair (bWeight (weights G k)) (bWeightPlus (weights G k)) ∧
    Access G (J : ℂ) (U : ℂ) (bWeight (weights G k)) ∧
    Access G (J : ℂ) (U : ℂ) (bWeightPlus (weights G k)) := by
  have he := recipe_eval G J U hJ hU k
  have hr := reverse_recipe_eval G J U hJ hU k
  have ha := paired_recipe_accessibility G J U hJ hU (recipe (Fintype.card V) J U k)
  rw [he, hr] at ha
  exact ⟨he, hr, ha.1, ha.2.1, ha.2.2⟩

/-- The bounded finite DRE3 join, with no supplied full-support or access premise. -/
theorem connected_full_support_actual_pair (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) :
    (∀ i, 0 < weights G (Fintype.card V - 1) i ∧
      weights G (Fintype.card V - 1) i ≤ beta (Fintype.card V) (Fintype.card V - 1)) ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (recipe (Fintype.card V) J U (Fintype.card V - 1)) =
      bWeight (weights G (Fintype.card V - 1)) ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (recipe (Fintype.card V) J U (Fintype.card V - 1))) =
      bWeightPlus (weights G (Fintype.card V - 1)) ∧
    Pair (bWeight (weights G (Fintype.card V - 1)))
      (bWeightPlus (weights G (Fintype.card V - 1))) ∧
    Access G (J : ℂ) (U : ℂ) (bWeight (weights G (Fintype.card V - 1))) ∧
    Access G (J : ℂ) (U : ℂ) (bWeightPlus (weights G (Fintype.card V - 1))) := by
  exact ⟨fun i => ⟨weights_pos_at_card_sub_one G hG i,
      (weights_bounds G (Fintype.card V - 1) i).2⟩,
    recipe_paired_access G J U hJ hU (Fintype.card V - 1)⟩

end AbPhLean.C143ActualFullSupportIteration
