/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! # The quartic upper envelope for the likelihood in Appendix B

The actual graph spring and diagonal quartic gradient give the sharp
scalar bound used in (B5) before integrating in time. The spring need
only be represented by a symmetric nonnegative adjacency weight.
-/

@[expose] public section

namespace C173.RootDensity

open scoped BigOperators

/-- Coordinate of a graph Laplacian acting on a configuration. -/
def spring {ι : Type*} [Fintype ι] (adj : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, adj i j * (x i - x j)

/-- The cubic onsite gradient has nonnegative pairing with the graph spring. -/
theorem cubic_spring_nonneg {ι : Type*} [Fintype ι] {adj : ι → ι → ℝ}
    (hsym : ∀ i j, adj i j = adj j i) (hpos : ∀ i j, 0 ≤ adj i j) (x : ι → ℝ) :
    0 ≤ ∑ i, x i ^ 3 * spring adj x i := by
  let f (i j : ι) := x i ^ 3 * (adj i j * (x i - x j))
  have hsum : (∑ i, x i ^ 3 * spring adj x i) = ∑ i, ∑ j, f i j := by
    simp only [spring, Finset.mul_sum, f]
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have hpair (i j : ι) :
      f i j + f j i =
        adj i j * ((x i - x j) ^ 2 *
          ((x i + x j / 2) ^ 2 + 3 * (x j / 2) ^ 2)) := by
    dsimp only [f]
    rw [← hsym i j]
    ring
  have h : 0 ≤ ∑ i, ∑ j, (f i j + f j i) := by
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      rw [hpair]
      exact mul_nonneg (hpos i j) (by positivity)
  simp only [Finset.sum_add_distrib, hswap, ← hsum] at h
  linarith only [h]

/-- The exact quadratic-plus-quartic part of (B5), after completing the two
gradient squares. The result retains the printed constant `9 N T u/(8a)`. -/
theorem quartic_bulk_le {ι : Type*} [Fintype ι]
    {adj : ι → ι → ℝ} (hsym : ∀ i j, adj i j = adj j i)
    (hpos : ∀ i j, 0 ≤ adj i j)
    {a k u T : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 ≤ u) (hT : 0 < T)
    (x : ι → ℝ) :
    let drift := fun i ↦ a * x i + k * spring adj x i
    (∑ i, ((3 * u / 2) * x i ^ 2 -
      ((drift i + u * x i ^ 3) ^ 2 - drift i ^ 2) / (4 * T))) ≤
      9 * (Fintype.card ι : ℝ) * T * u / (8 * a) := by
  dsimp only
  let localTerm (i : ι) := u * ((3 / 2) * x i ^ 2 - (a / (2 * T)) * x i ^ 4)
  let springTerm (i : ι) := (u * k / (2 * T)) * (x i ^ 3 * spring adj x i)
  let sixth (i : ι) := (u ^ 2 / (4 * T)) * x i ^ 6
  have hrearrange (i : ι) :
      (3 * u / 2) * x i ^ 2 -
        (((a * x i + k * spring adj x i) + u * x i ^ 3) ^ 2 -
        (a * x i + k * spring adj x i) ^ 2) / (4 * T) =
        localTerm i - springTerm i - sixth i := by
    dsimp only [localTerm, springTerm, sixth]
    ring
  have hl (i : ι) : localTerm i ≤ 9 * T * u / (8 * a) := by
    have hscale : 0 < 8 * a := by positivity
    apply (le_div_iff₀ hscale).2
    have hsq : 0 ≤ (u / T) * (2 * a * x i ^ 2 - 3 * T) ^ 2 := by positivity
    have he :
        9 * T * u - localTerm i * (8 * a) = (u / T) * (2 * a * x i ^ 2 - 3 * T) ^ 2 := by
      dsimp only [localTerm]
      field_simp [hT.ne']
      ring
    rw [← he] at hsq
    linarith only [hsq]
  have hs : 0 ≤ ∑ i, springTerm i := by
    dsimp only [springTerm]
    rw [← Finset.mul_sum]
    exact mul_nonneg (by positivity) (cubic_spring_nonneg hsym hpos x)
  have h6 : 0 ≤ ∑ i, sixth i := Finset.sum_nonneg fun i _ ↦ by dsimp only [sixth]; positivity
  calc
    _ = (∑ i, localTerm i) - (∑ i, springTerm i) - (∑ i, sixth i) := by
      simp only [hrearrange, Finset.sum_sub_distrib]
    _ ≤ ∑ i, localTerm i := by linarith only [hs, h6]
    _ ≤ ∑ _i : ι, 9 * T * u / (8 * a) := Finset.sum_le_sum fun i _ ↦ hl i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end C173.RootDensity
