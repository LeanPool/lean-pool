/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-! # True Angular Translation -/

public section
noncomputable section
open MeasureTheory Set C182Fredholm
open scoped Pointwise ComplexConjugate InnerProductSpace
namespace C181Broader

/-- Translate a physical body by the vector `b`. -/
@[expose] def physicalTranslate {d : ℕ} (b : PhysicalSpace d) (H : Set (PhysicalSpace d)) :=
  (b + ·) '' H

private def gauge {d : ℕ} (b x : PhysicalSpace d) : ℂ :=
  Complex.exp (↑(inner ℝ b x) * Complex.I)

private theorem gauge_ne {d : ℕ} (b x : PhysicalSpace d) : gauge b x ≠ 0 := Complex.exp_ne_zero _

private theorem ang_gauge {d : ℕ} (b : PhysicalSpace d) (F : Set (PhysicalSpace d))
    (x y : PhysicalSpace d) : eq10AngularCountKernel (physicalTranslate b F) x y =
      gauge b x * ((gauge b y)⁻¹ * eq10AngularCountKernel F x y) := by
  let f (k : PhysicalSpace d) := Complex.exp (↑(inner ℝ k (x-y)) * Complex.I)
  have int := (measurePreserving_add_left (volume : Measure (PhysicalSpace d))
    b).setIntegral_image_emb
    (MeasurableEquiv.addLeft b).measurableEmbedding f F
  have eva k : f (b + k) = (gauge b x * (gauge b y)⁻¹) * f k := by
    dsimp only [f, gauge]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg Complex.exp
    rw [inner_add_left, inner_sub_right]
    push_cast
    ring
  rw [show eq10AngularCountKernel (physicalTranslate b F) x y =
    ((2 * Real.pi)^d)⁻¹ • ∫ k in (b+·) '' F, f k from rfl, int]
  simp_rw [eva]
  rw [integral_const_mul]
  change _ = _ * (_ * (((2 * Real.pi)^d)⁻¹ • ∫ k in F, f k))
  simp only [Algebra.smul_def]
  ring

/-- Both frequency-shift phases cancel on the actual finite correlation
determinant, while a simultaneous spatial translation cancels in the separation.
This includes the empty determinant. -/
theorem true_angular_corr_translate {d n : ℕ} (a b : PhysicalSpace d)
    (F : Set (PhysicalSpace d)) (p : Fin n → PhysicalSpace d) :
    corr (eq10AngularCountKernel (physicalTranslate b F)) (fun j => a + p j) =
      corr (eq10AngularCountKernel F) p := by
  classical
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => eq10AngularCountKernel F (p i) (p j)
  let v (i : Fin n) := gauge b (p i)
  have equal : (Matrix.of fun i j => eq10AngularCountKernel (physicalTranslate b F) (a + p i) (a
    + p
    j)) =
      Matrix.of (fun i j => v i * ((Matrix.of fun i j => (v j)⁻¹ * M i j) i j)) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [show eq10AngularCountKernel (physicalTranslate b F) (a + p i) (a + p j) =
        eq10AngularCountKernel (physicalTranslate b F) (p i) (p j) by
      simp only [eq10AngularCountKernel, add_sub_add_left_eq_sub]]
    exact ang_gauge b F _ _
  change (Matrix.of _).det = M.det
  rw [equal, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hinv (i : Fin n) : v i * (v i)⁻¹ = 1 := mul_inv_cancel₀ (gauge_ne b (p i))
  simp only [hinv, Finset.prod_const_one, one_mul]

/-- Translation of either physical body preserves the exact physical ordered
Fredholm coefficient, with the product Lebesgue restriction and n! kept. -/
theorem true_angular_coefficient_translate {d : ℕ} (a b : PhysicalSpace d)
    (H F : Set (PhysicalSpace d)) (n : ℕ) :
    coefficient (volume.restrict (physicalTranslate a H)) (eq10AngularCountKernel
      (physicalTranslate b F)) n =
    coefficient (volume.restrict H) (eq10AngularCountKernel F) n := by
  let e := MeasurableEquiv.addLeft a
  have one : MeasurePreserving e (volume.restrict H) (volume.restrict (physicalTranslate a H)) :=
    (measurePreserving_add_left (volume : Measure (PhysicalSpace d)) a).restrict_image_emb
      e.measurableEmbedding H
  let E := MeasurableEquiv.piCongrRight (fun _ : Fin n => e)
  have prod : MeasurePreserving E (Measure.pi fun _ : Fin n => volume.restrict H)
      (Measure.pi fun _ : Fin n => volume.restrict (physicalTranslate a H)) :=
    measurePreserving_pi _ _ (fun _ => one)
  let g (p : Fin n → PhysicalSpace d) := (corr (eq10AngularCountKernel (physicalTranslate b F))
    p).re
  have eq := prod.integral_comp' g
  unfold coefficient
  congr 1
  rw [← eq]
  apply integral_congr_ae
  exact .of_forall fun p => congrArg Complex.re (true_angular_corr_translate a b F p)

end C181Broader
