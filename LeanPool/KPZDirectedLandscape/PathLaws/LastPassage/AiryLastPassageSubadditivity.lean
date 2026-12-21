/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteLastPassage.LastPassageAttained
public import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteLastPassage.PathLengthRangeCompactBounded

/-! # Airy last passage subadditivity -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- DOV L:lp-subadd uses `L(f) = lastPassage f xy`. Along one fixed finite
tuple, the path length of the sum of two row profiles is the sum of their path
lengths; this is Lean's fixed-tuple derivation of the omitted proof. -/
theorem pathLength_add {k : ℕ} (f g : RowProfiles k) (xy : TimeInterval)
    (t : jumpSimplex k xy) :
    pathLength (f + g) xy t = pathLength f xy t + pathLength g xy t := by
  -- Expand the finite sum and distribute each row increment.
  unfold pathLength
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ((f j) _ + (g j) _) - ((f j) _ + (g j) _) = _
  ring

/-- DOV L:lp-subadd uses `L(f) = lastPassage f xy`. This is Lean's maximizing-
tuple derivation of the upper bound omitted in the paper: evaluate the sum at
an actual maximizing tuple and bound both component lengths there. -/
theorem lastPassage_add_upper {k : ℕ} (f g : RowProfiles k) (xy : TimeInterval) :
    lastPassage (f + g) xy ≤ lastPassage f xy + lastPassage g xy := by
  -- Attainment supplies a maximizing tuple for the sum profile.
  obtain ⟨t, ht, _⟩ := lastPassage_attained_provider (f + g) xy
  -- Its two component lengths are each bounded by the corresponding supremum.
  have hf : pathLength f xy t ≤ lastPassage f xy := by
    have hmem : pathLength f xy t ∈ Set.range (pathLength f xy) := ⟨t, rfl⟩
    exact le_csSup (pathLength_range_compact_bounded_provider f xy).2.2.1 hmem
  have hg : pathLength g xy t ≤ lastPassage g xy := by
    have hmem : pathLength g xy t ∈ Set.range (pathLength g xy) := ⟨t, rfl⟩
    exact le_csSup (pathLength_range_compact_bounded_provider g xy).2.2.1 hmem
  have hsum : pathLength (f + g) xy t = pathLength f xy t + pathLength g xy t :=
    pathLength_add f g xy t
  -- Compare the two summands at that tuple to their respective suprema.
  rw [← ht, hsum]
  linarith

/-- DOV L:lp-subadd identifies first passage as `F(g) = -lastPassage (-g) xy`.
Lean derives the omitted lower bound by applying the upper bound to `f + g`
and `-g`, then canceling their profile contributions. -/
theorem lastPassage_add_lower {k : ℕ} (f g : RowProfiles k) (xy : TimeInterval) :
    lastPassage f xy - lastPassage (-g) xy ≤ lastPassage (f + g) xy := by
  -- The upper estimate for f+g and -g reduces to the desired lower bound.
  have h := lastPassage_add_upper (f + g) (-g) xy
  -- Pointwise cancellation of g identifies the combined profile with f.
  have hprofile : f + g + -g = f := by
    funext j
    apply ContinuousMap.ext
    intro x
    simp only [Pi.add_apply, Pi.neg_apply]
    ring_nf
  rw [hprofile] at h
  linarith

/-- DOV L:lp-subadd, with `L(f) = lastPassage f xy` and
`F(g) = -lastPassage (-g) xy`: Lean pairs the upper bound with its lower bound
and expresses the lower estimate by subtracting the last passage of the
negative second profile. -/
theorem lastPassage_add_bounds {k : ℕ} (f g : RowProfiles k) (xy : TimeInterval) :
    lastPassage f xy - lastPassage (-g) xy ≤ lastPassage (f + g) xy ∧
      lastPassage (f + g) xy ≤ lastPassage f xy + lastPassage g xy := by
  exact ⟨lastPassage_add_lower f g xy, lastPassage_add_upper f g xy⟩

/-- DOV E:subadd applies L:lp-subadd twice to the bridge decomposition
`H + R + X`, first with `H, R` and then with `H + R, X`. With
`F(g) = -lastPassage (-g) xy`, its lower terms are `F(R)` and `F(X)`; the
upper bound sums `L(H)`, `L(R)`, and `L(X)` where `L(f) = lastPassage f xy`. -/
theorem lastPassage_triple_add_bounds {k : ℕ} (H R X : RowProfiles k)
    (xy : TimeInterval) :
    lastPassage H xy - lastPassage (-R) xy - lastPassage (-X) xy ≤
      lastPassage (H + R + X) xy ∧
      lastPassage (H + R + X) xy ≤
        lastPassage H xy + lastPassage R xy + lastPassage X xy := by
  -- First combine H and R, then add X using the same two-profile estimate.
  obtain ⟨hlo₁, hhi₁⟩ := lastPassage_add_bounds H R xy
  obtain ⟨hlo₂, hhi₂⟩ := lastPassage_add_bounds (H + R) X xy
  constructor
  · linarith
  · linarith

end PathLaws.DL

end
