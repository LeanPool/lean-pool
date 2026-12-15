/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109GuardedReadout

/-! The rational branch tests from Appendix B.1 and B.5, expressed by
cleared anchor and mixed residuals and a path-stack Gram determinant. -/

@[expose] public section

open Matrix C109CycleReduction C109GuardedReadout CXS61.SharedRankOneCycles

namespace C109BranchGuards

variable {P : Type*}

/-- A candidate rearrangement of all unordered off-diagonal pairs. -/
structure Branch (P : Type*) where
  /-- Whether the candidate swaps the two entries for this pair of channel labels. -/
  flip : Edge P → Edge P → Bool
  symm : ∀ i j, flip i j = flip j i
  diag : ∀ i, flip i i = false

/-- Each assignment reads its entry in one of the two directions. -/
def oriented (Z : Matrix (Edge P) (Edge P) ℝ) (q : Branch P) : Matrix (Edge P) (Edge P) ℝ :=
  fun i j ↦ if q.flip i j then Z j i else Z i j

/-- Pivot coefficient and right-hand side of the cleared normalized anchor equation. -/
def coef (Z : Matrix (Edge P) (Edge P) ℝ) (i : Edge P) : ℝ := Z i b - Z i c

/-- Right-hand side of the cleared anchor equation for the given row. -/
def rhs (Z : Matrix (Edge P) (Edge P) ℝ) (i : Edge P) : ℝ := Z i a - Z i c

/-- On the admissible chart this is zero for each row. The same expression
tests the two nonpivot anchor rows and every mixed row. -/
def residual (Z : Matrix (Edge P) (Edge P) ℝ) (i : Edge P) : ℝ :=
  coef Z a * rhs Z i - coef Z i * rhs Z a

/-- Squaring removes the need to choose a different nonzero anchor row per branch. -/
def anchorResidual (Z : Matrix (Edge P) (Edge P) ℝ) : ℝ :=
  residual Z b ^ 2 + residual Z c ^ 2

theorem orientation_as_branch (Z Z' : Matrix (Edge P) (Edge P) ℝ)
    (hZ : Orientation Z Z') : ∃ q : Branch P, Z' = oriented Z q := by
  classical
  let q : Edge P → Edge P → Bool := fun i j ↦ decide (Z' i j ≠ Z i j)
  have hq (i j : Edge P) : q i j = q j i := by
    by_cases hij : i = j
    · subst j
      rfl
    rcases hZ.2 i j hij with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [q,h₁,h₂]
    · by_cases h : Z i j = Z j i
      · simp [q,h₁,h₂,h]
      · simp [q,h₁,h₂,h,Ne.symm h]
  refine ⟨⟨q, hq, fun i ↦ by simp [q,hZ.1 i]⟩, ?_⟩
  ext i j
  change Z' i j = if q i j then Z j i else Z i j
  by_cases h : Z' i j = Z i j
  · simp [q,h]
  have hij : i ≠ j := fun he ↦ h (he ▸ hZ.1 i)
  rcases hZ.2 i j hij with ⟨h₁,_⟩ | ⟨h₁,_⟩
  · exact (h h₁).elim
  · simpa [q,h] using h₁

/-- Nontrivial branch data can be indexed by a finite subtype of pair masks. -/
instance branchFinite [Finite P] : Finite (Branch P) := by
  apply Finite.of_injective Branch.flip
  intro q s hs
  cases q
  cases s
  congr

variable [Fintype P]

theorem physical_residual_zero {Z : Matrix (Edge P) (Edge P) ℝ} {h : Edge P → ℝ}
    (he : Equations Z h) (ha : h a ≠ 0) (i : Edge P) :
    residual Z i = 0 := by
  have hrow (e : Edge P) : coef Z e * h b = rhs Z e * h a := by
    unfold coef rhs
    linear_combination he.anchorRow e - Z e c * he.anchorDiff
  apply (mul_left_inj' ha).mp
  unfold residual
  linear_combination coef Z i * hrow a - coef Z a * hrow i

variable [DecidableEq P]

/-- These finite predicates are sufficient for physical separation.
Their witnesses can be supplied separately before multiplying the guards. -/
theorem guarded_of_finite_branches (Z : Matrix (Edge P) (Edge P) ℝ)
    (hbranch : ∀ q : Branch P, oriented Z q ≠ Z →
      let Y := oriented Z q
      anchorResidual Y ≠ 0 ∨ (∃ i, residual Y (path i) ≠ 0) ∨
      let M := cycleStack Y cycle
      (Mᵀ * M).det ≠ 0) :
    Guarded Z := by
  intro Y ho hne h hh
  obtain ⟨q,rfl⟩ := orientation_as_branch Z Y ho
  by_contra ha
  have he := (equations_iff_stack _ _).mpr hh
  rcases hbranch q hne with hA | ⟨i,hi⟩ | hG
  · apply hA
    simp only [anchorResidual, physical_residual_zero he ha, zero_pow (by decide : 2 ≠ 0), add_zero]
  · exact hi (physical_residual_zero he ha _)
  · have hk := (C109CycleGram.gram_det_ne_zero_iff _).mp hG h hh
    exact ha (congrFun hk a)

end C109BranchGuards

end
