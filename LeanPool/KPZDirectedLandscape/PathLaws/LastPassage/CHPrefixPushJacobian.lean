/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The prefix-shift Jacobian in Corwin–Hammond Lemma 5.12, (41). -/

@[expose] public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace PathLaws.DL

private theorem prefix_shift_det {n : ℕ} (j : Fin n) (δ : ℝ) :
    (1 + Matrix.replicateCol Unit (fun i : Fin (n+1) => if i ≤ j.castSucc then (1 : ℝ) else 0) *
      Matrix.replicateRow Unit (fun i => if i = j.castSucc then δ⁻¹ else if i = j.succ then -δ⁻¹
        else 0)).det =
      1 + δ⁻¹ := by
  -- The rank-one determinant is one plus the row applied to the prefix indicator.
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hnot : ¬ j.succ ≤ j.castSucc := by simp [Fin.le_def]
  simp only [dotProduct]
  -- Only the first gap coordinate contributes to the dot product.
  have hf : (fun i : Fin (n+1) => (if i = j.castSucc then δ⁻¹ else if i = j.succ then -δ⁻¹ else 0) *
    (if i ≤ j.castSucc then 1 else 0)) = (fun i => if i = j.castSucc then δ⁻¹ else 0) := by
    funext i
    by_cases hi : i = j.castSucc
    · subst i; simp
    · by_cases hs : i = j.succ
      · subst i; simp [hi, hnot]
      · simp [hi, hs]
  rw [hf]
  congr 1
  simpa only [ite_true] using (Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _) (by intro
    b _ hb; simp only [hb, ite_false]) : (∑ i : Fin (n+1), if i = j.castSucc then δ⁻¹ else 0)
    = if j.castSucc = j.castSucc then δ⁻¹ else 0)

private theorem prefix_shift_affine {n : ℕ} (j : Fin n) (δ : ℝ) (z : Fin (n+1) → ℝ) :
    let M := (1 + Matrix.replicateCol Unit
      (fun i : Fin (n+1) => if i ≤ j.castSucc then (1 : ℝ) else 0) *
      Matrix.replicateRow Unit
        (fun i => if i = j.castSucc then δ⁻¹ else if i = j.succ then -δ⁻¹ else 0))
    let b := fun i : Fin (n+1) => if i ≤ j.castSucc then (1 : ℝ) else 0
    Matrix.toLin' M z + b = fun i => if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) /
      δ) else z i := by
  -- The matrix product adds the scaled adjacent gap on the shifted prefix.
  dsimp
  ext i
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    Fintype.sum_unique]
  by_cases hi : i ≤ j.castSucc
  · simp only [hi, ite_true, one_mul]
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    -- The row has exactly the two nonzero gap coordinates.
    have hsum : (∑ x : Fin (n+1),
        (if x = j.castSucc then δ⁻¹ else if x = j.succ then -δ⁻¹ else 0) * z x) =
        δ⁻¹ * z j.castSucc - δ⁻¹ * z j.succ := by
      rw [Finset.sum_eq_add_of_mem (a := j.castSucc) (b := j.succ) (Finset.mem_univ _)
        (Finset.mem_univ _) hne]
      · simp [Ne.symm hne, sub_eq_add_neg]
      · intro x _ hx
        simp [hx.1, hx.2]
    rw [hsum]
    simp only [div_eq_mul_inv]
    ring
  · simp [hi]

/-- The prefix push transports nonnegative densities by the Jacobian in
Corwin–Hammond Lemma 5.12, (41). -/
theorem ch_prefix_push_lintegral {n : ℕ} (j : Fin n)
    (δ : ℝ) (hδ : 0 < δ) (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S)
    (g : (Fin (n+1) → ℝ) → ℝ≥0∞) :
    let F (z : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
      if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i
    ∫⁻ z in F '' S, g z ∂volume =
      ENNReal.ofReal (1 + δ⁻¹) * ∫⁻ z in S, g (F z) ∂volume := by
  classical
  -- Separate the constant prefix translation from the rank-one linear part.
  let M := (1 + Matrix.replicateCol Unit (fun i : Fin (n+1) => if i ≤ j.castSucc then (1 : ℝ) else
    0) *
      Matrix.replicateRow Unit (fun i => if i = j.castSucc then δ⁻¹ else if i = j.succ then -δ⁻¹
        else 0))
  let b := fun i : Fin (n+1) => if i ≤ j.castSucc then (1 : ℝ) else 0
  let L := (Matrix.toLin' M).toContinuousLinearMap
  let F := fun z : Fin (n+1) → ℝ => L z + b
  have hF (z) : F z = fun i => if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else
    z i :=
    prefix_shift_affine j δ z
  -- The determinant is positive, so the linear part and its translate are injective.
  have hdet : L.det = 1 + δ⁻¹ := by
    change LinearMap.det (Matrix.toLin' M) = _
    rw [LinearMap.det_toLin']
    exact prefix_shift_det j δ
  have hpos : 0 < 1 + δ⁻¹ := by positivity
  have hinj : Function.Injective F := by
    intro x y h
    apply Matrix.mulVec_injective_of_det_ne_zero (M := M) (by rw [prefix_shift_det]; exact hpos.ne')
    exact add_right_cancel h
  have hderiv : ∀ x ∈ S, HasFDerivWithinAt F L S x := by
    intro x _
    exact (L.hasFDerivAt.add_const b).hasFDerivWithinAt
  -- Apply the image change-of-variables theorem with this constant derivative.
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hS hderiv hinj.injOn g
  rw [hdet, abs_of_pos hpos, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  simpa only [hF] using h

/-- The prefix push expands volume by the factor in Corwin–Hammond
Lemma 5.12, (41). -/
theorem ch_prefix_push_volume {n : ℕ} (j : Fin n)
    (δ : ℝ) (hδ : 0 < δ) (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S) :
    let F (z : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
      if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i
    volume (F '' S) = ENNReal.ofReal (1 + δ⁻¹) * volume S := by
  simpa only [lintegral_one, Measure.restrict_apply_univ] using ch_prefix_push_lintegral j δ hδ S hS
    (fun _ => 1)

end PathLaws.DL
