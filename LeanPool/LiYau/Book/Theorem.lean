/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Representation
public import LeanPool.LiYau.Book.FormLY
public import LeanPool.LiYau.Book.Intrinsic
public import LeanPool.LiYau.Form.WeakIffLY

/-! # Euclidean books · optimal coefficient for the heat kernel and positive weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
open FormData.IsDirichlet
variable [NeZero N]

theorem sharp (d : ℕ) (p : 2 ≤ N) (e : threshold N ≤ δ) :
    (dirichlet N d).HasLY (dominant N d) heat (cost d N δ) 0 δ ∧
    (dirichlet N d).WeakLY (dominant N d) (cost d N δ) 0 δ := by
  have b := (form_iff d p).mpr ((glued_iff d p).mpr (sufficient d p e))
  exact ⟨b,((isKernel d p).weak_LY_iff (dominant N d) (intrinsic N d)
    (cost_pos d p e) le_rfl (zero_lt_one.trans_le ((threshold_one p).trans e))).mp b⟩

theorem weak_optimal (d : ℕ) (p : 2 ≤ N) :
    IsLeast {δ : ℝ | ∃ A : ℝ, (dirichlet N d).WeakLY (dominant N d) A 0 δ}
      (((N:ℝ)-1)^2) := by
  refine ⟨⟨_,(sharp d p le_rfl).2⟩,?_⟩
  rintro δ ⟨A,h⟩
  exact (form_optimal d p).2 ⟨A,(isKernel d p).of_weak_LY (dominant N d) h⟩

/-- Proposition euclidean-books. Here the page dimension is d + 1. -/
theorem euclidean_books (d : ℕ) (p : 2 ≤ N) :
    (dirichlet N d).Intrinsic (dominant N d) ∧ (dirichlet N d).Kernel heat ∧
    IsLeast {δ : ℝ | ∃ A : ℝ, (dirichlet N d).HasLY (dominant N d) heat A 0 δ}
      (((N:ℝ)-1)^2) ∧
    IsLeast {δ : ℝ | ∃ A : ℝ, (dirichlet N d).WeakLY (dominant N d) A 0 δ}
      (((N:ℝ)-1)^2) :=
  ⟨intrinsic N d,isKernel d p,form_optimal d p,weak_optimal d p⟩

end
end LiYau.Book
