/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

/-! # Bounds for the actual periodic Euler coefficients -/
@[expose] public section

noncomputable section

open Finset Set

namespace C201.AppendixB.Path

/-- Every lift point can be translated into the closed fundamental box. -/
private theorem translate_to_box {d : Type*} (period : d → ℝ) (pp : ∀ i, 0 < period i)
    (x : d → ℝ) : ∃ z, x + nativeRectPeriod period z ∈ Icc (0 : d → ℝ) period := by
  let z (i : d) : ℤ := -⌊x i / period i⌋
  refine ⟨z, ⟨?_, ?_⟩⟩
  · intro i
    change 0 ≤ x i + period i * (z i : ℝ)
    simp only [z, Int.cast_neg, mul_neg, ← sub_eq_add_neg]
    apply sub_nonneg.mpr
    rw [mul_comm]
    exact (le_div_iff₀ (pp i)).mp (Int.floor_le _)
  · intro i
    change x i + period i * (z i : ℝ) ≤ period i
    simp only [z, Int.cast_neg, mul_neg, ← sub_eq_add_neg]
    have h := (div_lt_iff₀ (pp i)).mp (Int.lt_floor_add_one (x i / period i))
    rw [add_mul, one_mul, mul_comm (↑⌊x i / period i⌋ : ℝ)] at h
    exact (sub_lt_iff_lt_add'.mpr h).le

/-- A scalar coefficient and its Fréchet derivative are bounded on the box.
Translation preserves both, so the derivative bound applies on each entire
line segment between two lift states. -/
private theorem scalar_bounds {d : Type*} [Fintype d] (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (f : (d → ℝ) → ℝ) (hc : ContDiff ℝ 1 f)
    (hp : ∀ x z, f (x + nativeRectPeriod period z) = f x) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖ := by
  let box := Icc (0 : d → ℝ) period
  have compactBox : IsCompact box := isCompact_Icc
  obtain ⟨C, hC⟩ := compactBox.bddAbove_image hc.continuous.norm.continuousOn
  obtain ⟨K, hK⟩ :=
    compactBox.bddAbove_image (hc.continuous_fderiv one_ne_zero).norm.continuousOn
  have fdPeriodic (x : d → ℝ) (z : d → ℤ) :
    fderiv ℝ f (x + nativeRectPeriod period z) = fderiv ℝ f x := by
    have translated : (fun y => f (y + nativeRectPeriod period z)) = f :=
      funext (fun y => hp y z)
    rw [← fderiv_comp_add_right, translated]
  have derivativeBound (x : d → ℝ) : ‖fderiv ℝ f x‖ ≤ max K 0 := by
    obtain ⟨z, hz⟩ := translate_to_box period pp x
    rw [← fdPeriodic x z]
    exact (hK ⟨_, hz, rfl⟩).trans (le_max_left _ _)
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := translate_to_box period pp x
    rw [← hp x z]
    exact (hC ⟨_, hz, rfl⟩).trans (le_max_left _ _)
  · intro x y
    exact
      Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (𝕜 := ℝ)
        (fun v _ => hc.differentiable one_ne_zero v) (fun v _ => derivativeBound v)
        (convex_univ : Convex ℝ (Set.univ : Set (d → ℝ))) (Set.mem_univ y) (Set.mem_univ x)

/-- The squared sup norm of the input displacement is at most its literal
sum of coordinate squares. This inequality also holds for an empty lift. -/
private theorem pi_norm_sq_le_sum {d : Type*} [Fintype d] (x : d → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ i, (x i) ^ 2 := by
  have hsum : 0 ≤ ∑ i, (x i) ^ 2 := sum_nonneg (fun i _ => sq_nonneg (x i))
  apply (Real.le_sqrt (norm_nonneg x) hsum).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg (x i)) hsum).mpr
  rw [Real.norm_eq_abs, sq_abs]
  exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

/-- Combine a finite family of scalar coefficients in the original squared
Euclidean convention. Summing nonnegative coordinate bounds also covers an
empty coefficient family. -/
private theorem family_bounds {d ι : Type*} [Fintype d] [Fintype ι] (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (f : (d → ℝ) → ι → ℝ) (hc : ∀ i, ContDiff ℝ 1 (fun x => f x i))
    (hp : ∀ x z, f (x + nativeRectPeriod period z) = f x) :
    ∃ C L : ℝ,
      0 ≤ C ∧
        (∀ x i, ‖f x i‖ ≤ C) ∧
          ∀ x y, (∑ i, (f x i - f y i) ^ 2) ≤ L ^ 2 * ∑ i, (x i - y i) ^ 2 := by
  classical
  have coordinates (i : ι) :=
    scalar_bounds period pp (fun x => f x i) (hc i) (fun x z => congrFun (hp x z) i)
  choose C K hC hK values differences using coordinates
  let A := ∑ i, K i
  have hA : 0 ≤ A := sum_nonneg (fun i _ => hK i)
  refine ⟨∑ i, C i, Real.sqrt (Fintype.card ι : ℝ) * A, sum_nonneg (fun i _ => hC i), ?_, ?_⟩
  · intro x i
    exact (values i x).trans (single_le_sum (fun j _ => hC j) (mem_univ i))
  · intro x y
    have hD : ‖x - y‖ ^ 2 ≤ ∑ i, (x i - y i) ^ 2 := pi_norm_sq_le_sum (x - y)
    have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc
      (∑ i, (f x i - f y i) ^ 2) ≤ ∑ _i : ι, A ^ 2 * ∑ j, (x j - y j) ^ 2 := by
        apply sum_le_sum
        intro i _
        have hi : K i ≤ A := single_le_sum (fun j _ => hK j) (mem_univ i)
        have h := (differences i x y).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
        have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mpr h
        rw [Real.norm_eq_abs, sq_abs, mul_pow] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left hD (sq_nonneg A))
      _ = (Real.sqrt (Fintype.card ι : ℝ) * A) ^ 2 * ∑ i, (x i - y i) ^ 2 := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt hcard, mul_assoc]

/-- Positive rectangular periods and componentwise C¹ regularity supply a
common bound on every drift and factor entry, and global squared Euclidean
Lipschitz estimates for the actual drift and the complete rectangular factor. -/
theorem native_periodic_lift_euler_coefficients {d m : Type*} [Fintype d] [Fintype m]
    (period : d → ℝ) (pp : ∀ i, 0 < period i) (drift : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → d → m → ℝ) (dc : ∀ i, ContDiff ℝ 1 (fun x => drift x i))
    (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (dp : ∀ x z, drift (x + nativeRectPeriod period z) = drift x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    ∃ C Lb Ls : ℝ,
      0 ≤ C ∧
        (∀ x i, ‖drift x i‖ ≤ C) ∧
          (∀ x i j, ‖σ x i j‖ ≤ C) ∧
            (∀ x y, (∑ i, (drift x i - drift y i) ^ 2) ≤ Lb ^ 2 * ∑ i, (x i - y i) ^ 2) ∧
              ∀ x y, (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ Ls ^ 2 * ∑ i, (x i - y i) ^ 2 := by
  obtain ⟨Cb, Lb, hb, bb, bLip⟩ := family_bounds period pp drift dc dp
  obtain ⟨Cs, Ls, _, sb, sLip⟩ :=
    family_bounds period pp (fun x (ij : d × m) => σ x ij.1 ij.2) (fun ij => sc ij.1 ij.2)
      (fun x z => funext (fun ij => congrFun (congrFun (sp x z) ij.1) ij.2))
  refine
    ⟨max Cb Cs, Lb, Ls, hb.trans (le_max_left _ _), fun x i =>
      (bb x i).trans (le_max_left _ _), fun x i j => (sb x (i, j)).trans (le_max_right _ _),
      bLip, ?_⟩
  intro x y
  simpa only [Fintype.sum_prod_type] using sLip x y

end C201.AppendixB.Path
