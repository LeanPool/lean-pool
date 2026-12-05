/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109GramPolynomial

/-! Classify every possible wrong orientation and assemble its one
polynomial guard in the original generator variables. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109GuardedReadout C109BranchGuards C109RationalGuards
open CXS61.SharedRankOneCycles CXS6106n.PhysicalTransferExpressions
open CXS6106n.RationalCertificateClearing

namespace C109BranchPolynomial

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] {src dst : E → Fin (N + 1)}

/-- An anchor pair was reversed. -/
def AnchorFlip (q : Branch (Path n)) : Prop :=
  ∃ i j : Fin 3, q.flip (.inl i) (.inl j) = true

/-- At least one of the three anchor entries at this path row was reversed. -/
def MixedFlipAt (q : Branch (Path n)) (i : Path n) : Prop :=
  ∃ k : Fin 3, q.flip (path i) (.inl k) = true

/-- The complete family has one guard for each nonidentity orientation. -/
def WrongBranch (n : ℕ) :=
  {q : Branch (Path n) // ∃ i j, q.flip i j = true}

instance : Finite (WrongBranch n) :=
  inferInstanceAs (Finite {q : Branch (Path n) // ∃ i j, q.flip i j = true})

/-- Clearing the first available B.1 or mixed row residual, or the entire
path-only column Gram determinant, gives one factor for a wrong branch. -/
def factor (p : Layout (n := n) src dst) (q : WrongBranch n) : Polynomial (E × Bool) := by
  classical
  exact if AnchorFlip q.val then (anchorExpression p q.val).clearedFactor
    else if hm : ∃ i, MixedFlipAt q.val i then
      (branchResidual p q.val (path (Classical.choose hm))).clearedFactor
    else C109GramPolynomial.gram (branchEntry p q.val)

theorem branchEntry_valid (x : Model n N E) (hg : ∀ i, signal (j x) (h x) i ≠ 0)
    (q : Branch (Path n)) (i k : Control n) :
    (branchEntry x.layout q i k).ValidAt (rateAssignment x.f x.r) := by
  unfold branchEntry
  split_ifs <;> apply entry_valid x hg

theorem evaluated_branch (x : Model n N E) (q : Branch (Path n)) :
    (fun i k ↦ (branchEntry x.layout q i k).evaluate (rateAssignment x.f x.r)) =
      oriented (Z x) q := by
  funext i k
  change (if q.flip i k then entry x.layout k i else entry x.layout i k).evaluate _ =
    (if q.flip i k then Z x k i else Z x i k)
  split_ifs <;> apply entry_eval

/-- Nonvanishing of the wrong-branch polynomials makes the physical
orientation guard hold on the reference chart. -/
theorem factor_chart (x : Model n N E) (hg : ∀ i, signal (j x) (h x) i ≠ 0)
    (hf : ∀ q, MvPolynomial.eval (rateAssignment x.f x.r) (factor x.layout q) ≠ 0) :
    Guarded (Z x) := by
  apply guarded_of_finite_branches
  intro q hne
  have hq : ∃ i j, q.flip i j = true := by
    by_contra hz
    push Not at hz
    apply hne
    ext i j
    have hh : q.flip i j = false := Bool.eq_false_of_not_eq_true (hz i j)
    simp [oriented,hh]
  have hv := hf ⟨q,hq⟩
  unfold factor at hv
  split_ifs at hv with ha hm
  · exact Or.inl (by
      rw [← anchorExpression_eval]
      exact ((RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mp hv).2)
  · exact Or.inr (Or.inl ⟨Classical.choose hm, by
      rw [← branchResidual_eval]
      exact ((RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mp hv).2⟩)
  · exact Or.inr (Or.inr (by
      have he := (C109GramPolynomial.gram_eval_ne_zero_iff
        (branchEntry x.layout q) (rateAssignment x.f x.r) (branchEntry_valid x hg q)).mp hv
      rw [evaluated_branch] at he
      exact he))

end

end C109BranchPolynomial

end
