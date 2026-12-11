/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryTermMinus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GreenBoundaryTermPlus
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Boundary sums in discrete Green theory

Summing plaquette edge differences cancels interior terms and leaves four boundary sums.
Monotonicity bounds their signed difference by the product of the endpoint increments. This
supports Lemma 5.1 of *Geodesics with a common direction in the planar corner growth model*.
-/

public section

open LPPDifferentiability
open scoped BigOperators

namespace LPP.NoThreeGeodesics

private theorem sum_boundary_sides (f : Lattice × Lattice → ℝ) (a b : ℤ) (n : ℕ) :
    (∑ e ∈ ((Finset.range n).image fun j : ℕ =>
        (((a, (j : ℤ) + 1)), (a, (j : ℤ)))) ∪
      ((Finset.range n).image fun j : ℕ =>
        (((j : ℤ), b), ((j : ℤ) + 1, b))), f e) =
      (∑ j ∈ Finset.range n, f ((a, (j : ℤ) + 1), (a, (j : ℤ)))) +
      ∑ j ∈ Finset.range n, f (((j : ℤ), b), ((j : ℤ) + 1, b)) := by
  have hdisjoint : Disjoint
      ((Finset.range n).image fun j : ℕ => ((a, (j : ℤ) + 1), (a, (j : ℤ))))
      ((Finset.range n).image fun j : ℕ => (((j : ℤ), b), ((j : ℤ) + 1, b))) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he₁ he₂
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he₂
    have h := hi.trans hj.symm
    have h₁ := congrArg (fun e : Lattice × Lattice => e.1.1) h
    have h₂ := congrArg (fun e : Lattice × Lattice => e.2.1) h
    dsimp at h₁ h₂
    omega
  rw [Finset.sum_union hdisjoint]
  congr 1
  · apply Finset.sum_image
    intro i _ j _ h
    have h' := congrArg (fun e : Lattice × Lattice => e.2.2) h
    change (i : ℤ) = (j : ℤ) at h'
    exact_mod_cast h'
  · apply Finset.sum_image
    intro i _ j _ h
    have h' := congrArg (fun e : Lattice × Lattice => e.1.1) h
    change (i : ℤ) = (j : ℤ) at h'
    exact_mod_cast h'

/-- In `eq:bd` and `eq:circ`, the left and bottom boundary sets give two ordinary sums. -/
theorem green_boundary_minus_eq (φ ψ : Lattice → ℝ) (n : ℕ) :
    greenBoundaryTermMinus φ ψ n =
      (∑ j ∈ Finset.range n,
        (φ (0, (j : ℤ)) - φ (0, (j : ℤ) + 1)) * ψ (0, (j : ℤ))) +
      ∑ i ∈ Finset.range n,
        (φ ((i : ℤ) + 1, 0) - φ ((i : ℤ), 0)) * ψ ((i : ℤ) + 1, 0) := by
  exact sum_boundary_sides (greenEdgeIntegral φ ψ) 0 0 n

/-- In `eq:bd` and `eq:circ`, the right and top boundary sets give two ordinary sums. -/
theorem green_boundary_plus_eq (φ ψ : Lattice → ℝ) (n : ℕ) :
    greenBoundaryTermPlus φ ψ n =
      (∑ j ∈ Finset.range n,
        (φ ((n : ℤ), (j : ℤ)) - φ ((n : ℤ), (j : ℤ) + 1)) * ψ ((n : ℤ), (j : ℤ))) +
      ∑ i ∈ Finset.range n,
        (φ ((i : ℤ) + 1, (n : ℤ)) - φ ((i : ℤ), (n : ℤ))) *
          ψ ((i : ℤ) + 1, (n : ℤ)) := by
  exact sum_boundary_sides (greenEdgeIntegral φ ψ) n n n

/-- Summing the four plaquette sides cancels the interior edges, as in `eq:circ`. -/
theorem green_box_telescope (V H : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (V i j - V (i + 1) j + (H i j - H i (j + 1)))) =
      (∑ j ∈ Finset.range n, V 0 j) + (∑ i ∈ Finset.range n, H i 0) -
        ((∑ j ∈ Finset.range n, V n j) + ∑ i ∈ Finset.range n, H i n) := by
  -- Sum each family of parallel edge differences using the one-dimensional telescope.
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => V i j - V (i + 1) j)]
  simp_rw [Finset.sum_range_sub', Finset.sum_sub_distrib]
  ring

private theorem boundary_increments (φ : ℕ → ℕ → ℝ) (n : ℕ) :
    ((∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1))) +
      ∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0)) = φ n 0 - φ 0 n ∧
    ((∑ j ∈ Finset.range n, (φ n j - φ n (j + 1))) +
      ∑ i ∈ Finset.range n, (φ (i + 1) n - φ i n)) = φ n 0 - φ 0 n := by
  constructor
  · rw [Finset.sum_range_sub' (fun j => φ 0 j) n,
      Finset.sum_range_sub (fun i => φ i 0) n]
    ring
  · rw [Finset.sum_range_sub' (fun j => φ n j) n,
      Finset.sum_range_sub (fun i => φ i n) n]
    ring

/-- The normalization and monotone boundary estimate of `eq:circ-bd` on a finite grid. -/
theorem green_boundary_bound (φ ψ : ℕ → ℕ → ℝ)
    (hφe : ∀ i j, φ i j ≤ φ (i + 1) j)
    (hφs : ∀ i j, φ i (j + 1) ≤ φ i j)
    (hψe : ∀ i j, ψ i j ≤ ψ (i + 1) j)
    (hψs : ∀ i j, ψ i (j + 1) ≤ ψ i j) (n : ℕ) :
    ((∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1)) * ψ 0 j) +
      ∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0) * ψ (i + 1) 0) -
    ((∑ j ∈ Finset.range n, (φ n j - φ n (j + 1)) * ψ n j) +
      ∑ i ∈ Finset.range n, (φ (i + 1) n - φ i n) * ψ (i + 1) n) ≤
      (φ n 0 - φ 0 n) * (ψ n 0 - ψ 0 n) := by
  -- Every grid value of the shifted second potential is between the corner values.
  let ψ₀ : ℕ → ℕ → ℝ := fun i j => ψ i j - ψ 0 n
  have hbounds (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      0 ≤ ψ₀ i j ∧ ψ₀ i j ≤ ψ n 0 - ψ 0 n := by
    have hlow := (antitone_nat_of_succ_le (hψs 0) hj).trans
      (monotone_nat_of_le_succ (fun k => hψe k j) (Nat.zero_le i))
    have hupp := (antitone_nat_of_succ_le (hψs i) (Nat.zero_le j)).trans
      (monotone_nat_of_le_succ (fun k => hψe k 0) hi)
    exact ⟨sub_nonneg.mpr hlow, sub_le_sub_right hupp _⟩
  -- Both boundary chains have the same total first-potential increment.
  obtain ⟨hminus, hplus⟩ := boundary_increments φ n
  have hshift :
      ((∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1)) * ψ 0 j) +
        ∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0) * ψ (i + 1) 0) -
      ((∑ j ∈ Finset.range n, (φ n j - φ n (j + 1)) * ψ n j) +
        ∑ i ∈ Finset.range n, (φ (i + 1) n - φ i n) * ψ (i + 1) n) =
      ((∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1)) * ψ₀ 0 j) +
        ∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0) * ψ₀ (i + 1) 0) -
      ((∑ j ∈ Finset.range n, (φ n j - φ n (j + 1)) * ψ₀ n j) +
        ∑ i ∈ Finset.range n, (φ (i + 1) n - φ i n) * ψ₀ (i + 1) n) := by
    dsimp only [ψ₀]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hconstant := congrArg (fun r : ℝ => r * ψ 0 n) (hminus.trans hplus.symm)
    nlinarith only [hconstant]
  rw [hshift]
  -- The shifted right and top sums are nonnegative.
  have hpositive : 0 ≤
      (∑ j ∈ Finset.range n, (φ n j - φ n (j + 1)) * ψ₀ n j) +
        ∑ i ∈ Finset.range n, (φ (i + 1) n - φ i n) * ψ₀ (i + 1) n := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr (hφs n j))
        (hbounds n j le_rfl (Nat.le_of_lt (Finset.mem_range.mp hj))).1
    · exact Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hφe i n))
        (hbounds (i + 1) n (Finset.mem_range.mp hi) le_rfl).1
  -- Bound the shifted left and bottom sums by the maximum second-potential increment.
  have hleft : (∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1)) * ψ₀ 0 j) ≤
      (∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1))) * (ψ n 0 - ψ 0 n) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hbounds 0 j (Nat.zero_le n) (Nat.le_of_lt (Finset.mem_range.mp hj))).2
      (sub_nonneg.mpr (hφs 0 j))
  have hbottom : (∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0) * ψ₀ (i + 1) 0) ≤
      (∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0)) * (ψ n 0 - ψ 0 n) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hbounds (i + 1) 0 (Finset.mem_range.mp hi) (Nat.zero_le n)).2
      (sub_nonneg.mpr (hφe i 0))
  calc
    _ ≤ (∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1)) * ψ₀ 0 j) +
        ∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0) * ψ₀ (i + 1) 0 :=
      sub_le_self _ hpositive
    _ ≤ ((∑ j ∈ Finset.range n, (φ 0 j - φ 0 (j + 1))) +
        ∑ i ∈ Finset.range n, (φ (i + 1) 0 - φ i 0)) * (ψ n 0 - ψ 0 n) := by
      rw [add_mul]
      exact add_le_add hleft hbottom
    _ = _ := by rw [hminus]

end LPP.NoThreeGeodesics
