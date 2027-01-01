/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.LocalSupersolutions
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.WeakLimits
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.GradientConvergence
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.ObstacleReduction
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs

/-!
# Real upper caps are weak supersolutions

The regularity of local obstacle solutions and approximation from below
give a weak supersolution for every real cap of a superharmonic function.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- For `2 < p < n` and a structural, strictly monotone field on `Q`, every real cap
`min(u, k)` of a superharmonic `u` is a weak supersolution on `Q` with some weak gradient. -/
theorem super_upperCap_of_bSuper {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (u x) (k : EReal)).toReal) G := by
  have : Fact (1 ≤ p) := ⟨by linarith [hp.1]⟩
  exact UT2_super_upperCap_of_regular hp hνΛ hb hm hu k (PLaplace.obstacleRegular hp hνΛ hb)

end PLaplace.Positive

end
