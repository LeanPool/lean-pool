/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109Subdivision
public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedIncidence
import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.Matrix

/-! Realize the marked transient subdivision on an arbitrary retained killed
matrix. The original marked edge is omitted from the static matrix. -/

@[expose] public section

open Matrix
open C109IsolatedIncidence (δ)
open scoped BigOperators

namespace C109SubdivisionMatrix

variable {H : Type*} [DecidableEq H]

/-- The new retained block includes the rates from each old endpoint into
the transient vertex on its corresponding diagonal. -/
noncomputable def retained (S₀ : Matrix H H ℝ) (u v : H) (ε b : ℝ) : Matrix H H ℝ :=
  S₀ + Matrix.of (fun i j ↦ δ u i * δ u j / ε + b * δ v i * δ v j)

/-- The transient column contains negative outgoing rates from the new vertex. -/
noncomputable def sends (u v : H) (ε a : ℝ) : Matrix H Unit ℝ :=
  Matrix.of fun i _ ↦ -(ε⁻¹ ^ 2 * δ u i + a / ε * δ v i)

/-- The transient row contains negative rates into the new vertex. -/
noncomputable def receives (u v : H) (ε b : ℝ) : Matrix Unit H ℝ :=
  Matrix.of fun _ j ↦ -(δ u j / ε + b * δ v j)

/-- The scalar killed block of the added vertex. -/
noncomputable def transient (ε a : ℝ) : Matrix Unit Unit ℝ :=
  Matrix.of fun _ _ ↦ ε⁻¹ ^ 2 + a / ε

/-- The killed matrix after inserting the transient vertex. -/
noncomputable def subdivided (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ) :
    Matrix (H ⊕ Unit) (H ⊕ Unit) ℝ :=
  Matrix.fromBlocks (retained S₀ u v ε b) (sends u v ε a) (receives u v ε b) (transient ε a)

/-- The effective killed matrix after eliminating the added vertex. It
extends to zero subdivision scale and there restores the original edge. -/
noncomputable def effective (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ) : Matrix H H ℝ :=
  S₀ + Matrix.of fun i j ↦
    (δ u i - δ v i) * (a * δ u j - b * δ v j) / (1 + ε * a)

/-- Elimination of the literal transient scalar block gives back the
rank-one incidence update with the two rates in (B6). -/
theorem retained_schur (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ)
    (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    retained S₀ u v ε b - sends u v ε a *
      (Matrix.of fun _ _ : Unit ↦ ε ^ 2 / (1 + ε * a)) * receives u v ε b =
      effective S₀ u v ε a b := by
  ext i j
  simp only [retained, sends, receives, effective, Matrix.add_apply, Matrix.of_apply,
    Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique]
  have hd' : 1 + a * ε ≠ 0 := by simpa only [mul_comm a ε] using hd
  field_simp [hε, hd, hd']
  ring

private theorem scalar_inverse (ε a : ℝ) (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    let F : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ ε ^ 2 / (1 + ε * a)
    transient ε a * F = 1 ∧ F * transient ε a = 1 := by
  have h₁ := C109Subdivision.middle_equation ε a 0 0 0 1 hε hd
  have h : (ε⁻¹ ^ 2 + a / ε) * (ε ^ 2 / (1 + ε * a)) = 1 := by
    simpa [C109Subdivision.middle] using h₁
  constructor <;> ext i j <;> cases i <;> cases j <;>
    simp only [transient, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
      Matrix.one_apply, ite_true]
  · exact h
  · rw [mul_comm]
    exact h

variable [Fintype H]

/-- The exact determinant factor from (B6), before normalization by the
baseline. Only the retained killed determinant depends on the rest of the graph. -/
theorem subdivision_det (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ)
    (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) :
    (subdivided S₀ u v ε a b).det =
      (ε⁻¹ ^ 2 + a / ε) * (effective S₀ u v ε a b).det := by
  let F : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ ε ^ 2 / (1 + ε * a)
  have h := scalar_inverse ε a hε hd
  let _ : Invertible (transient ε a) := ⟨F, h.2, h.1⟩
  rw [subdivided, Matrix.det_fromBlocks₂₂]
  change (transient ε a).det *
    (retained S₀ u v ε b - sends u v ε a * F * receives u v ε b).det = _
  rw [retained_schur S₀ u v ε a b hε hd, Matrix.det_unique]
  rfl

/-- The old killed inverse is the limit of the effective retained inverses
at zero scale, provided the original killed block is nonsingular. -/
theorem effective_inverse_continuous (S₀ : Matrix H H ℝ) (u v : H) (a b : ℝ)
    (h0 : (effective S₀ u v 0 a b).det ≠ 0) :
    ContinuousAt (fun ε ↦ (effective S₀ u v ε a b)⁻¹) 0 := by
  have h : ContinuousAt (fun ε ↦ effective S₀ u v ε a b) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    change ContinuousAt (fun ε : ℝ ↦ S₀ i j +
      (δ u i - δ v i) * (a * δ u j - b * δ v j) / (1 + ε * a)) 0
    apply continuousAt_const.add
    apply continuousAt_const.div
    · exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    · norm_num
  apply (continuousAt_matrix_inv _ ?_).comp h
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h0

end C109SubdivisionMatrix

end
