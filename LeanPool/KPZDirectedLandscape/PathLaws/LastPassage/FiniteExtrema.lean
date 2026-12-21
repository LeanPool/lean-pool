/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteIndexGap
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import Mathlib.Topology.Order.Compact

/-! # Finite extrema -/

@[expose] public section

namespace PathLaws.DL

/-- The length values form a nonempty compact, bounded set (DOV §2.1, E:lp-gaps-cont). -/
theorem pathLength_range_compact_bounded_ordinary {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (pathLength f xy)).Nonempty ∧
      IsCompact (Set.range (pathLength f xy)) ∧
      BddAbove (Set.range (pathLength f xy)) ∧
      BddBelow (Set.range (pathLength f xy)) := by
  -- The weak simplex is nonempty and compact.
  let : Nonempty (jumpSimplex k xy) :=
    (jumpSimplex_nonempty_ordinary k xy).to_subtype
  let : CompactSpace (jumpSimplex k xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary k xy)
  -- Its continuous image is compact, hence bounded on both sides.
  have hc := isCompact_range (continuous_pathLength_ordinary f xy)
  exact ⟨Set.range_nonempty _, hc, hc.bddAbove, hc.bddBelow⟩

/-- The gap values form a nonempty compact, bounded set (DOV §2.1, E:lp-gaps-cont). -/
theorem gapSum_range_compact_bounded_ordinary {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (gapSum f (xy := xy))).Nonempty ∧
      IsCompact (Set.range (gapSum f (xy := xy))) ∧
      BddAbove (Set.range (gapSum f (xy := xy))) ∧
      BddBelow (Set.range (gapSum f (xy := xy))) := by
  -- The same weak simplex is nonempty and compact.
  let : Nonempty (jumpSimplex k xy) :=
    (jumpSimplex_nonempty_ordinary k xy).to_subtype
  let : CompactSpace (jumpSimplex k xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary k xy)
  -- The continuous gap sum has compact image and both bounds.
  have hc := isCompact_range (continuous_gapSum_ordinary f xy)
  exact ⟨Set.range_nonempty _, hc, hc.bddAbove, hc.bddBelow⟩

/-- The literal last-passage supremum is attained and dominates every tuple
(DOV §2.1, E:lp-gaps-cont). -/
theorem lastPassage_attained_ordinary {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    ∃ t : jumpSimplex k xy, pathLength f xy t = lastPassage f xy ∧
      ∀ u : jumpSimplex k xy, pathLength f xy u ≤ pathLength f xy t := by
  -- Compactness places the real supremum in the length range.
  obtain ⟨hne, hc, hba, _⟩ := pathLength_range_compact_bounded_ordinary f xy
  obtain ⟨t, ht⟩ := hc.sSup_mem hne
  -- Every length lies below this attained supremum.
  refine ⟨t, ht, fun u => ?_⟩
  rw [ht]
  exact le_csSup hba (Set.mem_range_self u)

/-- The last-passage value is the common endpoint difference minus the literal
infimum of gap sums (DOV §2.1, E:lp-gaps-cont). -/
theorem lastPassage_eq_endpoints_sub_sInf_gapSum_ordinary {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    lastPassage f xy = f (Fin.last k) xy.val.2 - f 0 xy.val.1 -
      sInf (Set.range (gapSum f (xy := xy))) := by
  -- The maximum length is attained, and the gap infimum bounds every gap sum.
  obtain ⟨t, ht, hmax⟩ := lastPassage_attained_ordinary f xy
  obtain ⟨hne, _, _, hbb⟩ := gapSum_range_compact_bounded_ordinary f xy
  have hgap : sInf (Set.range (gapSum f (xy := xy))) = gapSum f t := by
    apply le_antisymm
    · exact csInf_le hbb (Set.mem_range_self t)
    · apply le_csInf hne
      rintro _ ⟨u, rfl⟩
      -- The shared endpoint constant converts maximal length to minimal gap sum.
      have hu := hmax u
      rw [pathLength_eq_endpoints_sub_gapSum_aux f xy u,
        pathLength_eq_endpoints_sub_gapSum_aux f xy t] at hu
      exact (sub_le_sub_iff_left _).mp hu
  -- Substitute the attained minimal gap into the telescoping identity.
  rw [hgap, ← ht]
  exact pathLength_eq_endpoints_sub_gapSum_aux f xy t

end PathLaws.DL

end
