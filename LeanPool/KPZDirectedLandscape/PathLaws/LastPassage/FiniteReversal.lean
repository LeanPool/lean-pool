/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-! Single-path reversal for the first equality of DOV Lemma L:rev-wm-fact.
The real-time carrier permits reflection about any real `z`. -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The literal signed row and time reversal in DOV §5, preceding L:rev-wm-fact. -/
def R_z {k : ℕ} (z : ℝ) (f : RowProfiles k) : RowProfiles k :=
  fun j => -(f j.rev).comp ⟨fun t => z - t, continuous_const.sub continuous_id⟩

/-- Evaluation of DOV's signed reversal, preceding L:rev-wm-fact. -/
theorem R_z_apply {k : ℕ} (z : ℝ) (f : RowProfiles k) (j : Fin (k + 1)) (t : ℝ) :
    R_z z f j t = -f j.rev (z - t) := rfl

/-- DOV's reversal is an involution (L:rev-wm-fact). -/
theorem R_z_involutive {k : ℕ} (z : ℝ) : Function.Involutive (R_z (k := k) z) := by
  intro f
  funext j
  apply ContinuousMap.ext
  intro t
  simp only [R_z_apply, Fin.rev_rev, sub_sub_cancel, neg_neg]

/-- Reflect both endpoints as in DOV L:rev-wm-fact. -/
def reverseTimeInterval (z : ℝ) (xy : TimeInterval) : TimeInterval :=
  ⟨(z - xy.val.2, z - xy.val.1), sub_le_sub_left xy.property z⟩

/-- Endpoint reflection is an involution (DOV L:rev-wm-fact). -/
theorem reverseTimeInterval_involutive (z : ℝ) :
    Function.Involutive (reverseTimeInterval z) := by
  intro xy
  apply Subtype.ext
  simp only [reverseTimeInterval, sub_sub_cancel]

/-- Reflect time and reverse the jump order in DOV L:rev-wm-fact. -/
def reverseJumpTuple {k : ℕ} (z : ℝ) (t : Fin k → ℝ) : Fin k → ℝ :=
  fun i => z - t i.rev

/-- Reversing the jump tuple twice recovers it (DOV L:rev-wm-fact). -/
theorem reverseJumpTuple_involutive {k : ℕ} (z : ℝ) :
    Function.Involutive (reverseJumpTuple (k := k) z) := by
  intro t
  funext i
  simp only [reverseJumpTuple, Fin.rev_rev, sub_sub_cancel]

/-- The two order reversals preserve the weak simplex (DOV L:rev-wm-fact). -/
theorem reverseJumpTuple_mem {k : ℕ} (z : ℝ) (xy : TimeInterval)
    (t : jumpSimplex k xy) :
    reverseJumpTuple z t.val ∈ jumpSimplex k (reverseTimeInterval z xy) := by
  -- Reflection exchanges the upper and lower endpoint bounds.
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun i => sub_le_sub_left (t.property.1.2 i.rev) z
  · exact fun i => sub_le_sub_left (t.property.1.1 i.rev) z
  -- Reversing the indices and real order preserves weak monotonicity.
  · intro i j hij
    exact sub_le_sub_left (t.property.2 (Fin.rev_le_rev.mpr hij)) z

/-- The weak jump simplexes are equivalent under reversal (DOV L:rev-wm-fact). -/
def reverseJumpSimplexEquiv {k : ℕ} (z : ℝ) (xy : TimeInterval) :
    jumpSimplex k xy ≃ jumpSimplex k (reverseTimeInterval z xy) where
  toFun t := ⟨reverseJumpTuple z t.val, reverseJumpTuple_mem z xy t⟩
  invFun s := ⟨reverseJumpTuple z s.val, by
    have h := reverseJumpTuple_mem z (reverseTimeInterval z xy) s
    simpa only [reverseTimeInterval_involutive z xy] using h⟩
  left_inv t := Subtype.ext (reverseJumpTuple_involutive z t.val)
  right_inv s := Subtype.ext (reverseJumpTuple_involutive z s.val)

/-- Both endpoints and all interior jumps reflect together (DOV L:rev-wm-fact). -/
theorem withEndpoints_reverseJumpTuple {k : ℕ} (z : ℝ) (xy : TimeInterval)
    (t : Fin k → ℝ) (i : Fin (k + 2)) :
    PathLaws.Simplex.withEndpoints k (reverseTimeInterval z xy).val.1
      (reverseTimeInterval z xy).val.2 (reverseJumpTuple z t) i =
      z - PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t i.rev := by
  -- Separate the initial endpoint, terminal endpoint and interior coordinates.
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.rev_zero,
      Fin.cons_last, Fin.snoc_last, reverseTimeInterval]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [PathLaws.Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last, Fin.rev_last, Fin.cons_zero, reverseTimeInterval]
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        Fin.rev_succ, Fin.rev_castSucc, ← Fin.succ_castSucc, reverseJumpTuple]

/-- Each reversed path has exactly its original length (DOV L:rev-wm-fact). -/
theorem pathLength_reverse {k : ℕ} (z : ℝ) (f : RowProfiles k) (xy : TimeInterval)
    (t : jumpSimplex k xy) :
    pathLength (R_z z f) (reverseTimeInterval z xy) (reverseJumpSimplexEquiv z xy t) =
      pathLength f xy t := by
  -- Each new increment is the old increment on the reversed row.
  have hrow (j : Fin (k + 1)) :
      R_z z f j (PathLaws.Simplex.withEndpoints k (reverseTimeInterval z xy).val.1
        (reverseTimeInterval z xy).val.2 (reverseJumpTuple z t.val) j.succ) -
      R_z z f j (PathLaws.Simplex.withEndpoints k (reverseTimeInterval z xy).val.1
        (reverseTimeInterval z xy).val.2 (reverseJumpTuple z t.val) j.castSucc) =
      f j.rev (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.rev.succ) -
      f j.rev (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.rev.castSucc) := by
    rw [R_z_apply, R_z_apply, withEndpoints_reverseJumpTuple,
      withEndpoints_reverseJumpTuple]
    simp only [Fin.rev_succ, Fin.rev_castSucc, sub_sub_cancel]
    ring
  -- Reindex the finite row sum by the reversing permutation.
  unfold pathLength
  simp_rw [show (reverseJumpSimplexEquiv z xy t).val = reverseJumpTuple z t.val from rfl]
  simp_rw [hrow]
  exact Equiv.sum_comp Fin.revPerm (fun j : Fin (k + 1) =>
    f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.succ) -
    f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.castSucc))

/-- Reversal preserves the literal range of path lengths (DOV L:rev-wm-fact). -/
theorem range_pathLength_reverse {k : ℕ} (z : ℝ) (f : RowProfiles k)
    (xy : TimeInterval) :
    Set.range (pathLength (R_z z f) (reverseTimeInterval z xy)) =
      Set.range (pathLength f xy) := by
  -- The simplex equivalence transports every path in both directions.
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := (reverseJumpSimplexEquiv z xy).surjective s
    exact ⟨t, (pathLength_reverse z f xy t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨reverseJumpSimplexEquiv z xy t, pathLength_reverse z f xy t⟩

/-- Single-path last-passage values are invariant under DOV's signed reversal
(the first equality of L:rev-wm-fact). -/
theorem lastPassage_reverse {k : ℕ} (z : ℝ) (f : RowProfiles k) (xy : TimeInterval) :
    lastPassage (R_z z f) (reverseTimeInterval z xy) = lastPassage f xy := by
  -- Equal length ranges have equal suprema, including degenerate intervals.
  unfold lastPassage
  rw [range_pathLength_reverse]

end PathLaws.DL

end
