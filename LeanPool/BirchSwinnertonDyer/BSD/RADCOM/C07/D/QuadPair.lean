/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Tactic

/-! Two-axis quaternionic quadratic form. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

open scoped Quaternion RealInnerProductSpace

variable {ι : Type}

-- As in C10.Qry.Zone.
lemma quad_column_scalar (A : HMat ι) (x : QCol ι) (q : ℍ) :
    A.quad (x * QMat.scalar q) = ‖q‖^2 * A.quad x := by
  have h : QMat.scalar q * (QMat.scalar q).adj = ‖q‖^2 • 1 := by
    rw [QMat.adj_scalar, ← QMat.scalar_mul, Quaternion.self_mul_star, QMat.scalar_real,
      Quaternion.normSq_eq_norm_mul_self, ← sq]
  hmat [h]

lemma quad_axis_pair (A : HMat ι) (i j : ι) (r : ℝ) (q : ℍ) :
    A.quad (r • QMat.unitCol i - QMat.unitCol j * QMat.scalar (star q)) =
      A.diagonal i * r^2 - 2*r*⟪q, A i j⟫ + A.diagonal j * ‖q‖^2 := by
  have quad_neg (x) : A.quad (-x) = A.quad x := by simpa using quad_smul A (-1) x
  rw [sub_eq_add_neg, quad_add, quad_neg, quad_column_scalar, quad_smul,
    quad_unitCol, quad_unitCol, QMat.mul_neg, ← QMat.mul_assoc,
    inner_neg_right, real_inner_smul_left, norm_star,
    ← real_inner_comm q, Quaternion.inner_def, QMat.inner_eq_tr, QMat.adj_unitCol,
    QMat.tr_fintype]
  simp
  ring

end OAI.NumberTheory.BSD.RADCOM.HMat
