/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
import Mathlib.Tactic

/-! # Finite extremal suffix -/

@[expose] public section

namespace PathLaws.DL

/-- DOV L:sheet-lem around E:mono-mono: the greatest optimizer restricted at
an occupied point has the outgoing coordinates of the greatest suffix optimizer.
The exchange is Lean's realization of the maximality argument of L:geod-btw,
whose proof is omitted in the paper; extremal uniqueness is as in P:tree-structure. -/
theorem greatestOptimizer_suffix_coordinates {N : ℕ} (f : RowProfiles N)
    {l r q : Fin (N + 1)} (hlr : l ≤ r) (xy : TimeInterval) {s : ℝ}
    (ho : pathOccupies l r xy (greatestOptimizer (rowSlice f l r hlr) xy) s q) :
    let bounds := pathOccupies_bounds hlr ho
    ∀ i : Fin (r.val - q.val),
      (greatestOptimizer (rowSlice f q r bounds.2.1)
        ⟨(s, xy.val.2), bounds.2.2.2⟩).val i =
      (greatestOptimizer (rowSlice f l r hlr) xy).val
        ⟨q.val - l.val + i.val, by have := i.isLt; have := bounds.1; omega⟩ := by
  obtain ⟨hlq, hqr, hxs, hsy⟩ := pathOccupies_bounds hlr ho
  dsimp only
  let A := greatestOptimizer (rowSlice f l r hlr) xy
  let uv : TimeInterval := ⟨(s, xy.val.2), hsy⟩
  let B := greatestOptimizer (rowSlice f q r hqr) uv
  -- The suffix occupies its initial row at its left endpoint.
  have hBocc : pathOccupies q r uv B s q := by
    refine ⟨0, by simp, ?_, ?_⟩
    · simpa only [Simplex.withEndpoints, Fin.castSucc_zero, Fin.cons_zero, uv] using (le_refl s)
    · by_cases hz : r.val - q.val = 0
      · have he : (0 : Fin (r.val - q.val + 1)) = Fin.last _ := Fin.ext (by simp [hz])
        simpa only [he, Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
          Fin.snoc_last, uv] using hsy
      · let i : Fin (r.val - q.val) := ⟨0, by omega⟩
        have he : (0 : Fin (r.val - q.val + 1)).succ = i.castSucc.succ := Fin.ext rfl
        simpa only [he, Simplex.withEndpoints, Fin.cons_succ,
          Fin.snoc_castSucc, uv] using B.property.1.1 i
  -- Exchange outgoing pieces and use conservation with both attained maxima.
  obtain ⟨_, _, _, _, A', B', _, hAsuf, _, hBsuf, hex⟩ :=
    finite_paths_exchange f hlr hqr xy uv A B ho hBocc
  have hAmax := (extremalOptimizer_spec (rowSlice f l r hlr) xy).2.1
  have hBmax := (extremalOptimizer_spec (rowSlice f q r hqr) uv).2.1
  have hA'le : pathLength (rowSlice f l r hlr) xy A' ≤
      lastPassage (rowSlice f l r hlr) xy :=
    le_csSup (pathLength_range_compact_bounded_ordinary _ _).2.2.1 (Set.mem_range_self A')
  have hB'le : pathLength (rowSlice f q r hqr) uv B' ≤
      lastPassage (rowSlice f q r hqr) uv :=
    le_csSup (pathLength_range_compact_bounded_ordinary _ _).2.2.1 (Set.mem_range_self B')
  have hA'opt : pathLength (rowSlice f l r hlr) xy A' =
      lastPassage (rowSlice f l r hlr) xy := by linarith only [hex, hAmax, hBmax, hA'le, hB'le]
  have hB'opt : pathLength (rowSlice f q r hqr) uv B' =
      lastPassage (rowSlice f q r hqr) uv := by linarith only [hex, hAmax, hBmax, hA'le, hB'le]
  -- Greatestness in the full and suffix problems gives opposite inequalities.
  intro i
  let j : Fin (r.val - l.val) := ⟨q.val - l.val + i.val, by have := i.isLt; omega⟩
  have h1 := (extremalOptimizer_spec (rowSlice f l r hlr) xy).2.2 A' hA'opt |>.2 j
  have h2 := (extremalOptimizer_spec (rowSlice f q r hqr) uv).2.2 B' hB'opt |>.2 i
  rw [hAsuf j i (by dsimp [j]; omega) (by dsimp [j]; omega)] at h1
  rw [hBsuf i j (by dsimp [j]; omega) (by omega)] at h2
  exact le_antisymm h1 h2

end PathLaws.DL

end
