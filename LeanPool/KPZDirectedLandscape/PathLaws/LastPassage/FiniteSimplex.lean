/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.PathLength
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.GapSum
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.SemiDiscreteKernel.IsCompactSimplex

/-! # Finite simplex -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The weak jump simplex in DOV §2.1, E:jump, is compact, also for no jumps. -/
theorem isCompact_jumpSimplex_ordinary (k : ℕ) (xy : TimeInterval) :
    IsCompact (jumpSimplex k xy) := by
  exact PathLaws.Polymer.SemiDiscrete.isCompact_simplex_provider k xy.val.1 xy.val.2

/-- The initial-time tuple belongs to the jump simplex of DOV §2.1, E:jump. -/
theorem jumpSimplex_nonempty_ordinary (k : ℕ) (xy : TimeInterval) :
    (jumpSimplex k xy).Nonempty := by
  -- Ordered endpoints bound the constant tuple; it is weakly increasing.
  refine ⟨fun _ => xy.val.1, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact fun _ => le_rfl
  · exact fun _ => xy.property
  · exact fun _ _ _ => le_rfl

/-- Each endpoint-extended jump coordinate in DOV §2.1 is continuous. -/
theorem continuous_jumpCoordinate {k : ℕ} (xy : TimeInterval) (j : Fin (k + 2)) :
    Continuous (fun t : jumpSimplex k xy =>
      PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j) := by
  -- The two endpoint coordinates are constant; the others are projections.
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_const
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
        (continuous_const : Continuous (fun _ : jumpSimplex k xy => xy.val.2))
    · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
      Function.comp_def] using
        (continuous_apply i).comp (continuous_subtype_val : Continuous (fun t : jumpSimplex k xy
          => t.val))

/-- The length in DOV §2.1 is a finite sum of continuous row increments. -/
theorem continuous_pathLength_ordinary {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Continuous (pathLength f xy) := by
  -- Each row is continuous at both adjacent jump coordinates.
  have hrow (j : Fin (k + 1)) : Continuous (fun t : jumpSimplex k xy =>
      f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.succ) -
      f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.castSucc)) :=
    ((f j).continuous.comp (continuous_jumpCoordinate xy j.succ)).sub
      ((f j).continuous.comp (continuous_jumpCoordinate xy j.castSucc))
  -- Finite summation preserves continuity, including the zero-jump case.
  exact continuous_finsetSum _ (fun j _ => hrow j)

/-- The gap sum in DOV §2.1, E:lp-gaps-cont, is continuous on the weak simplex. -/
theorem continuous_gapSum_ordinary {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Continuous (gapSum f (xy := xy)) := by
  -- Each gap is the difference of two fixed continuous row profiles.
  have hgap (j : Fin k) : Continuous (fun t : jumpSimplex k xy => gap f j (t.val j)) :=
    ((f j.succ).continuous.comp ((continuous_apply j).comp continuous_subtype_val)).sub
      ((f j.castSucc).continuous.comp ((continuous_apply j).comp continuous_subtype_val))
  -- The empty sum is covered by the same finite-sum theorem.
  exact continuous_finsetSum _ (fun j _ => hgap j)

end PathLaws.DL

end
