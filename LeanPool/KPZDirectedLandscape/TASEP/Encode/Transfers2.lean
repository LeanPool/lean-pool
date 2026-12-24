/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.BlockSign
public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Subsets2
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Probability.ConditionalProbability

/-! The reference permutation follows constant ranks and closes at the corresponding source. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Identify a real point by its rank and the number of steps since the source of that rank. -/
def rectangleArrayChainEquiv (N : ℕ) : RectangleArrayIndex N ≃ RectangleChainIndex N where
  toFun
    | .inl j => ⟨j, 0⟩
    | .inr ⟨n, i⟩ =>
      have hi := i.isLt
      have hn := n.isLt
      ⟨⟨i.val, by omega⟩, ⟨n.val + 1 - i.val, by
        change n.val + 1 - i.val < N - (i.val + 1) + 2
        omega⟩⟩
  invFun := fun ⟨j, r⟩ =>
    if h : r.val = 0 then .inl j else
      have hr := r.isLt
      have hj := j.isLt
      .inr ⟨⟨j.val + r.val - 1, by omega⟩, ⟨j.val, by
        change j.val < j.val + r.val - 1 + 1
        omega⟩⟩
  left_inv := by
    rintro (j | ⟨n, i⟩)
    · simp
    · have hpos : n.val + 1 - i.val ≠ 0 := by have := i.isLt; omega
      simp only [Fin.val_mk, dite_eq_right hpos, Sum.inr.injEq, Sigma.mk.inj_iff]
      have h : (⟨i.val + (n.val + 1 - i.val) - 1, by have := i.isLt; omega⟩ : Fin N) = n :=
        Fin.ext (by change i.val + (n.val + 1 - i.val) - 1 = n.val; omega)
      exact ⟨h, (Fin.heq_ext_iff (congrArg (fun x : Fin N => x.val + 1) h)).mpr rfl⟩
  right_inv := by
    rintro ⟨j, r⟩
    by_cases h : r.val = 0
    · simp only [dite_eq_left h]
      exact congrArg (Sigma.mk j) (Fin.ext h.symm)
    · simp only [dite_eq_right h]
      have he : j.val + r.val - 1 + 1 - j.val = r.val := by omega
      exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr he)

open Classical in
/-- Rotate each chain by one step, in the coordinates of the array. -/
def rectangleArrayRotate (N : ℕ) : Equiv.Perm (RectangleArrayIndex N) :=
  ((rectangleArrayChainEquiv N).trans (rectangleChainRotate N)).trans
    (rectangleArrayChainEquiv N).symm

open Classical in
/-- The diagonal signs in the array coordinates. -/
def rectangleArraySign {N : ℕ} (i : RectangleArrayIndex N) : ℝ :=
  rectangleChainSign ((rectangleArrayChainEquiv N i).snd)

open Classical in
@[simp] theorem rectangle_array_rotate_source {N : ℕ} (n : Fin N) :
    rectangleArrayRotate N (.inl n) = .inr ⟨n, Fin.last n.val⟩ := by
  apply (rectangleArrayChainEquiv N).injective
  simp only [rectangleArrayRotate, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (⟨n, finRotate (N - (n.val + 1) + 2) 0⟩ : RectangleChainIndex N) =
    ⟨n, ⟨n.val + 1 - n.val, by omega⟩⟩
  rw [finRotate_apply_zero]
  exact congrArg (Sigma.mk n) (Fin.ext (by simp))

open Classical in
theorem rectangle_array_rotate_next {N : ℕ} (n : Fin N) (hn : n.val + 1 < N)
    (i : Fin (n.val + 1)) :
    rectangleArrayRotate N (.inr ⟨n, i⟩) = .inr ⟨⟨n.val + 1, hn⟩, i.castSucc⟩ := by
  apply (rectangleArrayChainEquiv N).injective
  simp only [rectangleArrayRotate, Equiv.trans_apply, Equiv.apply_symm_apply]
  let k : Fin N := ⟨i.val, by have := i.isLt; omega⟩
  let r : Fin (N - (k.val + 1) + 2) :=
    ⟨n.val + 1 - i.val, by have := i.isLt; have := n.isLt; dsimp [k]; omega⟩
  have hr : r ≠ Fin.last (N - (k.val + 1) + 1) := by
    intro he
    have hh := congrArg Fin.val he
    change n.val + 1 - i.val = N - (i.val + 1) + 1 at hh
    have := i.isLt
    omega
  change (⟨k, finRotate _ r⟩ : RectangleChainIndex N) = ⟨k, ⟨n.val + 1 + 1 - i.val, by
    have := i.isLt
    dsimp [k]
    omega⟩⟩
  apply congrArg (Sigma.mk k)
  apply Fin.ext
  rw [coe_finRotate_of_ne_last hr]
  change n.val + 1 - i.val + 1 = n.val + 1 + 1 - i.val
  have := i.isLt
  omega

open Classical in
theorem rectangle_array_rotate_terminal {N : ℕ} (n : Fin N) (hn : n.val + 1 = N)
    (i : Fin (n.val + 1)) :
    rectangleArrayRotate N (.inr ⟨n, i⟩) = .inl (Fin.cast hn i) := by
  apply (rectangleArrayChainEquiv N).injective
  simp only [rectangleArrayRotate, Equiv.trans_apply, Equiv.apply_symm_apply]
  let k : Fin N := Fin.cast hn i
  let r : Fin (N - (k.val + 1) + 2) :=
    ⟨n.val + 1 - i.val, by have := i.isLt; dsimp [k]; omega⟩
  have hr : r = Fin.last (N - (k.val + 1) + 1) := by
    apply Fin.ext
    change n.val + 1 - i.val = N - (i.val + 1) + 1
    have := i.isLt
    omega
  change (⟨k, finRotate _ r⟩ : RectangleChainIndex N) = ⟨k, 0⟩
  rw [hr, finRotate_last]

open Classical in
@[simp] theorem rectangle_array_sign_source {N : ℕ} (n : Fin N) :
    rectangleArraySign (.inl n) = 1 := by
  change (if (0 : ℕ) = 0 ∨ 0 + 1 = N - (n.val + 1) + 2 then (1 : ℝ) else -1) = 1
  simp

open Classical in
theorem rectangle_array_sign_real {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) :
    rectangleArraySign (.inr ⟨n, i⟩) = if n.val + 1 = N then 1 else -1 := by
  change (if n.val + 1 - i.val = 0 ∨
    (n.val + 1 - i.val) + 1 = N - (i.val + 1) + 2 then (1 : ℝ) else -1) = _
  have := i.isLt
  have := n.isLt
  exact if_congr (by omega) rfl rfl

open Classical in
theorem rectangle_array_rotate_det (N : ℕ) :
    (rectangleSignedPerm (rectangleArrayRotate N) rectangleArraySign).det = (-1 : ℝ) ^ N := by
  rw [← Matrix.det_submatrix_equiv_self (rectangleArrayChainEquiv N).symm,
    ← rectangle_chain_matrix_det N]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, rectangleSignedPerm, rectangleArrayRotate,
    Equiv.trans_apply, Equiv.apply_symm_apply, rectangleArraySign]
  have hi := (rectangleArrayChainEquiv N).apply_symm_apply i
  rw [hi]
  exact if_congr (rectangleArrayChainEquiv N).symm.injective.eq_iff rfl rfl

end KPZDirectedLandscape.TASEP
