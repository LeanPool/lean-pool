/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteBackwardFirstPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity

/-! # Finite backward first passage continuity -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- Negate every row profile, preserving the row order (DOV L:reverseW). -/
def negatedRows {k : ℕ} (f : RowProfiles k) : RowProfiles k := fun j => -f j

/-- On the same weak simplex, the backward infimum is minus last passage
for the rowwise negative profile (DOV L:reverseW). -/
theorem backwardFirstPassage_eq_neg_lastPassage {k : ℕ}
    (f : RowProfiles k) (xy : TimeInterval) :
    backwardFirstPassage f xy = -lastPassage (negatedRows f) xy := by
  -- Negating every increment negates the objective on each identical tuple.
  have h (t : jumpSimplex k xy) :
      pathLength (negatedRows f) xy t = -pathLength f xy t := by
    simp only [pathLength, negatedRows, ContinuousMap.neg_apply]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  -- Negation exchanges the attained minimum and attained maximum.
  obtain ⟨t, ht, hmin⟩ := backwardFirstPassage_attained f xy
  have hb : BddAbove (Set.range (pathLength (negatedRows f) xy)) := by
    refine ⟨-pathLength f xy t, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [h]
    exact neg_le_neg (hmin u)
  have hs : lastPassage (negatedRows f) xy = -backwardFirstPassage f xy := by
    apply le_antisymm
    · unfold lastPassage
      apply csSup_le ⟨_, Set.mem_range_self t⟩
      rintro _ ⟨u, rfl⟩
      rw [h, ← ht]
      exact neg_le_neg (hmin u)
    · unfold lastPassage
      rw [← ht]
      apply le_csSup hb
      exact ⟨t, h t⟩
  linarith

/-- The backward first-passage value is jointly continuous in row profiles and
ordered endpoints, by `continuous_lastPassage` (DOV L:reverseW). -/
theorem continuous_backwardFirstPassage {k : ℕ} :
    Continuous (fun p : RowProfiles k × TimeInterval => backwardFirstPassage p.1 p.2) := by
  -- Negation is continuous in the compact-open row-profile topology.
  have hn : Continuous (fun p : RowProfiles k × TimeInterval => negatedRows p.1) := by
    apply continuous_pi
    intro j
    exact ((continuous_apply j).comp continuous_fst).neg
  -- Transfer continuity through the last-passage representation.
  rw [show (fun p : RowProfiles k × TimeInterval => backwardFirstPassage p.1 p.2) =
      fun p => -lastPassage (negatedRows p.1) p.2 from by
        funext p
        exact backwardFirstPassage_eq_neg_lastPassage p.1 p.2]
  exact continuous_neg.comp (continuous_lastPassage.comp (hn.prodMk continuous_snd))

/-- Scaling every row by a positive constant scales backward first passage by
that constant, with the infimum transport valid on the weak simplex
(DOV L:reverseW). -/
theorem backwardFirstPassage_smul {k : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (c : ℝ) (hc : 0 < c) :
    backwardFirstPassage (fun j => c • f j) xy = c * backwardFirstPassage f xy := by
  -- Every admissible path length scales by the positive factor.
  have h (t : jumpSimplex k xy) :
      pathLength (fun j => c • f j) xy t = c * pathLength f xy t := by
    simp only [pathLength, ContinuousMap.smul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  -- Attainment transports the minimum; positivity preserves its ordering.
  obtain ⟨t, ht, hmin⟩ := backwardFirstPassage_attained f xy
  obtain ⟨u, hu, hmin'⟩ := backwardFirstPassage_attained (fun j => c • f j) xy
  rw [← hu, h u, ← ht]
  apply le_antisymm
  · have hm := hmin' t
    rw [h u, h t] at hm
    exact hm
  · exact mul_le_mul_of_nonneg_left (hmin u) hc.le

/-- Adding one continuous function to every row adds its endpoint increment
to backward first passage, since all intermediate increments telescope
(DOV L:reverseW). -/
theorem backwardFirstPassage_addCommon {k : ℕ} (f : RowProfiles k)
    (g : C(ℝ, ℝ)) (xy : TimeInterval) :
    backwardFirstPassage (fun j => f j + g) xy =
      backwardFirstPassage f xy + (g xy.val.2 - g xy.val.1) := by
  -- The common profile increments telescope across adjacent rows.
  have h (t : jumpSimplex k xy) :
      pathLength (fun j => f j + g) xy t =
        pathLength f xy t + (g xy.val.2 - g xy.val.1) := by
    rw [pathLength_eq_endpoints_sub_gapSum_aux,
      pathLength_eq_endpoints_sub_gapSum_aux]
    have hg : gapSum (fun j => f j + g) t = gapSum f t := by
      unfold gapSum gap
      apply Finset.sum_congr rfl
      intro i hi
      simp only [ContinuousMap.add_apply]
      ring
    rw [hg]
    simp only [ContinuousMap.add_apply]
    ring
  -- The trajectory-independent additive term commutes with the attained infimum.
  obtain ⟨t, ht, hmin⟩ := backwardFirstPassage_attained f xy
  obtain ⟨u, hu, hmin'⟩ := backwardFirstPassage_attained (fun j => f j + g) xy
  rw [← hu, h u]
  rw [← ht]
  apply le_antisymm
  · have hm := hmin' t
    rw [h u, h t] at hm
    exact hm
  · linarith [hmin u]

end PathLaws.DL

end
