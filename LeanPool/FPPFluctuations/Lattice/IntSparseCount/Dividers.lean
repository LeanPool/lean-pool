/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic

/-! Divider positions encode nonnegative displacements with a bounded total. -/

public section

namespace FPPLattice

private theorem intSparse_partialSum_mono {l : ℕ} (a : Fin l → ℕ) :
    Monotone (Fin.partialSum a) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [Fin.partialSum_succ]
  exact Nat.le_add_right _ _

private theorem intSparse_partialSum_last {l : ℕ} (a : Fin l → ℕ) :
    Fin.partialSum a (Fin.last l) = ∑ i, a i := by
  unfold Fin.partialSum
  rw [Fin.val_last, List.take_of_length_le (by simp only [List.length_ofFn, le_refl]),
    List.sum_ofFn]

private def intSparse_dividerValue {l : ℕ} (a : Fin l → ℕ) (i : Fin l) : ℕ :=
  Fin.partialSum a i.succ + i.val

private theorem intSparse_dividerValue_lt {l D : ℕ} (a : Fin l → ℕ)
    (ha : (∑ i, a i) ≤ D) (i : Fin l) : intSparse_dividerValue a i < D + l := by
  have hprefix := intSparse_partialSum_mono a (Fin.le_last i.succ)
  rw [intSparse_partialSum_last] at hprefix
  unfold intSparse_dividerValue
  exact Nat.add_lt_add_of_le_of_lt (hprefix.trans ha) i.isLt

/-- Each divider follows the corresponding displacement. The unused positions after the
last divider account for the slack in the total displacement budget. -/
def intSparseDividers {l D : ℕ} (a : {a : Fin l → ℕ // (∑ i, a i) ≤ D}) :
    Fin l ↪o Fin (D + l) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨intSparse_dividerValue a.val i, intSparse_dividerValue_lt a.val a.prop i⟩)
    (fun _ _ hij ↦
      Nat.add_lt_add_of_le_of_lt
        (intSparse_partialSum_mono a.val (Fin.succ_le_succ_iff.mpr hij.le)) hij)

theorem intSparse_dividers_injective (l D : ℕ) :
    Function.Injective (intSparseDividers (l := l) (D := D)) := by
  intro a b hab
  have hprefix (i : Fin (l + 1)) : Fin.partialSum a.val i = Fin.partialSum b.val i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.partialSum_zero]
    · have h := congrArg (fun f : Fin l ↪o Fin (D + l) ↦ (f j).val) hab
      change Fin.partialSum a.val j.succ + j.val = Fin.partialSum b.val j.succ + j.val at h
      exact Nat.add_right_cancel h
  apply Subtype.ext
  funext i
  have h := hprefix i.succ
  rw [Fin.partialSum_succ, Fin.partialSum_succ, hprefix i.castSucc] at h
  exact Nat.add_left_cancel h

end FPPLattice
