/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-! # Finite backward first passage -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- Backwards first passage over the weak jump simplex in source row order
(DOV E:mathfrakf). -/
noncomputable def backwardFirstPassage {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) : ℝ :=
  sInf (Set.range (pathLength f xy))

/-- The forward path on rows `i+1` and `i`, jumping at `t i`
(DOV L:k-line-prior). -/
noncomputable def adjacentForwardCost {k : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (t : jumpSimplex k xy) (i : Fin k) : ℝ :=
  (f i.succ (t.val i) - f i.succ xy.val.1) +
    (f i.castSucc xy.val.2 - f i.castSucc (t.val i))

/-- The backwards first-passage infimum is attained, including degenerate simplexes
(DOV E:mathfrakf). -/
theorem backwardFirstPassage_attained {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    ∃ t : jumpSimplex k xy, pathLength f xy t = backwardFirstPassage f xy ∧
      ∀ u : jumpSimplex k xy, pathLength f xy t ≤ pathLength f xy u := by
  -- Compactness and nonemptiness place the infimum in the length range.
  obtain ⟨hne, hc, _, hbb⟩ := pathLength_range_compact_bounded_ordinary f xy
  obtain ⟨t, ht⟩ := hc.sInf_mem hne
  refine ⟨t, ht, fun u => ?_⟩
  rw [ht]
  exact csInf_le hbb (Set.mem_range_self u)

/-- The adjacent forward paths and the backwards path partition the row
increments (DOV L:k-line-prior). -/
theorem adjacentForwardCost_add_pathLength {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (t : jumpSimplex k xy) :
    (∑ i : Fin k, adjacentForwardCost f xy t i) + pathLength f xy t =
      ∑ j : Fin (k + 1), (f j xy.val.2 - f j xy.val.1) := by
  -- Split the total increments at the first and last rows.
  have hb := Fin.sum_univ_castSucc (fun j : Fin (k + 1) => f j xy.val.2)
  have ha := Fin.sum_univ_succ (fun j : Fin (k + 1) => f j xy.val.1)
  -- The fixed-slab identity telescopes the backwards path through all jumps.
  rw [pathLength_eq_endpoints_sub_gapSum_aux]
  unfold adjacentForwardCost gapSum gap
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hb, ha]
  ring

/-- The supremum of the exact weakly ordered adjacent-pair costs is total row
increment minus backwards first passage (DOV L:k-line-prior). -/
theorem adjacentForwardCost_sup {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    sSup (Set.range (fun t : jumpSimplex k xy => ∑ i : Fin k, adjacentForwardCost f xy t i)) =
      (∑ j : Fin (k + 1), (f j xy.val.2 - f j xy.val.1)) - backwardFirstPassage f xy := by
  -- The attained minimum gives an attained upper bound for forward lengths.
  obtain ⟨t, ht, hmin⟩ := backwardFirstPassage_attained f xy
  have hbound (u : jumpSimplex k xy) :
      (∑ i : Fin k, adjacentForwardCost f xy u i) ≤
      (∑ i : Fin k, adjacentForwardCost f xy t i) := by
    have hu := adjacentForwardCost_add_pathLength f xy u
    have hv := adjacentForwardCost_add_pathLength f xy t
    have hm := hmin u
    linarith
  have hb : BddAbove (Set.range (fun u : jumpSimplex k xy =>
      ∑ i : Fin k, adjacentForwardCost f xy u i)) := by
    refine ⟨∑ i : Fin k, adjacentForwardCost f xy t i, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hbound u
  -- The maximum and minimum have complementary values.
  have hs : sSup (Set.range (fun u : jumpSimplex k xy =>
      ∑ i : Fin k, adjacentForwardCost f xy u i)) =
      ∑ i : Fin k, adjacentForwardCost f xy t i := by
    apply le_antisymm
    · exact csSup_le ⟨_, Set.mem_range_self t⟩ (by rintro _ ⟨u, rfl⟩; exact hbound u)
    · exact le_csSup hb (Set.mem_range_self t)
  rw [hs, ← ht]
  have h := adjacentForwardCost_add_pathLength f xy t
  linarith

end PathLaws.DL

end
