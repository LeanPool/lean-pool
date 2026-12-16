/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Travel.Lemma3
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Three-point convex representations and lattice rounding

The residual and its `6r` bound are proved for arbitrary subadditive lattice costs, without
probabilistic inputs or shape regularity assumptions.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

theorem planeL1_nonneg (x : Plane) : 0 ≤ planeL1 x := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem planeL1_add_le (x y : Plane) : planeL1 (x + y) ≤ planeL1 x + planeL1 y := by
  have h0 := abs_add_le (x 0) (y 0)
  have h1 := abs_add_le (x 1) (y 1)
  simp only [planeL1, PiLp.add_apply]
  linarith only [h0, h1]

theorem planeL1_smul (a : ℝ) (x : Plane) : planeL1 (a • x) = |a| * planeL1 x := by
  simp only [planeL1, PiLp.smul_apply, smul_eq_mul, abs_mul]
  ring

theorem planeL1_sum_le {ι : Type*} (S : Finset ι) (f : ι → Plane) :
    planeL1 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, planeL1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [planeL1]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (planeL1_add_le _ _).trans (add_le_add le_rfl ih)

theorem latticeL1_nonneg (z : ℤ × ℤ) : 0 ≤ latticeL1 z := planeL1_nonneg _

theorem toPlane_sum {ι : Type*} (S : Finset ι) (y : ι → ℤ × ℤ) :
    toPlane (∑ i ∈ S, y i) = ∑ i ∈ S, toPlane (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [toPlane]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, R413.toPlane_add, ih]

theorem toPlane_nsmul (n : ℕ) (y : ℤ × ℤ) : toPlane (n • y) = (n : ℝ) • toPlane y := by
  apply (Convex.eq_iff _ _).2
  simp [toPlane, nsmul_eq_mul]

/-- Carathéodory's theorem on the plane, with the cardinality explicit. -/
theorem exists_three_point_convexHull {S : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ S) :
    ∃ T : Finset Plane, (T : Set Plane) ⊆ S ∧ T.card ≤ 3 ∧ x ∈ convexHull ℝ (T : Set Plane) := by
  rw [convexHull_eq_union] at hx
  obtain ⟨T, hx⟩ := mem_iUnion.1 hx
  obtain ⟨hT, hx⟩ := mem_iUnion.1 hx
  obtain ⟨hi, hx⟩ := mem_iUnion.1 hx
  refine ⟨T, hT, ?_, hx⟩
  have hcard := hi.card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : T → Plane)))
  have hd : Module.finrank ℝ Plane = 2 := by simp [Plane]
  simpa only [Fintype.card_coe, hd] using hcard.trans (Nat.add_le_add_right hdim 1)

theorem subadditive_nsmul_le (g : (ℤ × ℤ) → ℝ) (h0 : g 0 = 0)
    (hadd : ∀ x y, g (x + y) ≤ g x + g y) (n : ℕ) (y : ℤ × ℤ) :
    g (n • y) ≤ (n : ℝ) * g y := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [succ_nsmul]
    have h := hadd (n • y) y
    push_cast
    linarith only [h, ih]

theorem subadditive_sum_le (g : (ℤ × ℤ) → ℝ) (h0 : g 0 = 0)
    (hadd : ∀ x y, g (x + y) ≤ g x + g y) {ι : Type*} (S : Finset ι) (y : ι → ℤ × ℤ) :
    g (∑ i ∈ S, y i) ≤ ∑ i ∈ S, g (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add le_rfl ih)

/-- Rounding a nonnegative combination leaves a lattice residual of `ℓ¹` size at most
the sum of the participating vector sizes. -/
theorem lattice_rounding_residual {ι : Type*} [Fintype ι] (y : ι → ℤ × ℤ) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (x : ℤ × ℤ) (hx : toPlane x = ∑ i, a i • toPlane (y i)) :
    latticeL1 (x - ∑ i, ⌊a i⌋₊ • y i) ≤ ∑ i, latticeL1 (y i) := by
  have heq : toPlane (x - ∑ i, ⌊a i⌋₊ • y i) =
      ∑ i, (a i - (⌊a i⌋₊ : ℝ)) • toPlane (y i) := by
    rw [R413.toPlane_sub, hx, toPlane_sum]
    simp_rw [toPlane_nsmul, sub_smul]
    rw [Finset.sum_sub_distrib]
  unfold latticeL1
  rw [heq]
  apply (planeL1_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [planeL1_smul, abs_of_nonneg (sub_nonneg.2 (Nat.floor_le (ha i)))]
  exact mul_le_of_le_one_left (planeL1_nonneg _) (by linarith only [Nat.lt_floor_add_one (a i)] : a
  i - (⌊a i⌋₊ : ℝ) ≤ 1)

/-- The exact deterministic rounding estimate used after three-point Carathéodory. -/
theorem lattice_rounding_cost {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ 3)
    (g : (ℤ × ℤ) → ℝ) (h0 : g 0 = 0) (hadd : ∀ x y, g (x + y) ≤ g x + g y)
    {m r t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (hg : ∀ z, g z ≤ m * latticeL1 z)
    (y : ι → ℤ × ℤ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hgy : ∀ i, 0 ≤ g (y i))
    (hy : ∀ i, latticeL1 (y i) ≤ 2 * r) (x : ℤ × ℤ)
    (hx : toPlane x = ∑ i, a i • toPlane (y i)) (ht : ∑ i, a i * g (y i) ≤ t) :
    g x ≤ t + 6 * m * r := by
  let z := x - ∑ i, ⌊a i⌋₊ • y i
  have hz : latticeL1 z ≤ 6 * r := by
    calc latticeL1 z ≤ ∑ i, latticeL1 (y i) := lattice_rounding_residual y a ha x hx
      _ ≤ ∑ _i : ι, 2 * r := Finset.sum_le_sum fun i _ => hy i
      _ ≤ 6 * r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hι
        nlinarith only [hc, hr]
  have hx' : x = (∑ i, ⌊a i⌋₊ • y i) + z := by dsimp [z]; abel
  calc g x ≤ g (∑ i, ⌊a i⌋₊ • y i) + g z := by rw [hx']; exact hadd _ _
    _ ≤ (∑ i, (⌊a i⌋₊ : ℝ) * g (y i)) + m * latticeL1 z :=
      add_le_add ((subadditive_sum_le g h0 hadd _ _).trans
        (Finset.sum_le_sum fun i _ => subadditive_nsmul_le g h0 hadd _ _)) (hg z)
    _ ≤ (∑ i, a i * g (y i)) + m * (6 * r) :=
      add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (Nat.floor_le (ha i)) (hgy i)) (mul_le_mul_of_nonneg_left hz hm)
    _ ≤ t + 6 * m * r := by linarith only [ht]

end AhlbergHoffman.Strict.Rate
