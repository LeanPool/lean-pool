/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CoreSupport

/-! The sum of the retained and correctable pieces after discarding the two trims and the old hole.
-/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Apply the short lower bound uniformly on the five pieces removed from the option core.
The hypothesis is the short test at the single common time gap, with the endpoint checks
left at their actual vertices. -/
theorem restore_discard_partition_costs
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ y₆ : Vertex 1}
    (trimL : (latticeGraph 1).Walk x₀ x₁) (first : (latticeGraph 1).Walk x₁ x₂)
    (keepL : (latticeGraph 1).Walk x₂ x₃) (holeL : (latticeGraph 1).Walk x₃ x₄)
    (mid : (latticeGraph 1).Walk x₅ y₀)
    (holeR : (latticeGraph 1).Walk y₁ y₂) (adjust : (latticeGraph 1).Walk y₂ y₃)
    (keepR : (latticeGraph 1).Walk y₃ y₄) (last : (latticeGraph 1).Walk y₄ y₅)
    (trimR : (latticeGraph 1).Walk y₅ y₆)
    {L : ℕ} {i j a n c p z : ℤ}
    (htl : IsLayeredWalk L i a trimL) (hhl : IsLayeredWalk L n c holeL)
    (hm : IsLayeredWalk L c (c + 1) mid) (hhr : IsLayeredWalk L (c + 1) p holeR)
    (htr : IsLayeredWalk L z j trimR)
    (U : Vertex 1 → ℝ) (InSq : Vertex 1 → Prop) (E v : ℝ)
    (hx₀ : InSq x₀) (hx₁ : InSq x₁) (hx₃ : InSq x₃) (hx₄ : InSq x₄) (hx₅ : InSq x₅)
    (hy₀ : InSq y₀) (hy₁ : InSq y₁) (hy₂ : InSq y₂) (hy₅ : InSq y₅) (hy₆ : InSq y₆)
    (hshort : ∀ (i' j' : ℤ) (x y : Vertex 1) (q : (latticeGraph 1).Walk x y),
      IsLayeredWalk L i' j' q → InSq x → InSq y → |U y - U x| ≤ v → -E ≤ kernelCost μ t ω q)
    (htimeL : |U x₁ - U x₀| ≤ v) (hholeL : |U x₄ - U x₃| ≤ v)
    (htimeM : |U y₀ - U x₅| ≤ v) (hholeR : |U y₂ - U y₁| ≤ v)
    (htimeR : |U y₆ - U y₅| ≤ v) :
    kernelCost μ t ω first + kernelCost μ t ω keepL + kernelCost μ t ω adjust +
      kernelCost μ t ω keepR + kernelCost μ t ω last ≤
      kernelCost μ t ω (trimL.append (first.append (keepL.append holeL))) + kernelCost μ t ω mid +
      kernelCost μ t ω (holeR.append (adjust.append (keepR.append (last.append trimR)))) + 5 * E :=
  restore_trimmed_cost μ t ω trimL first keepL holeL mid holeR adjust keepR last trimR E
    (hshort _ _ _ _ _ htl hx₀ hx₁ htimeL) (hshort _ _ _ _ _ hhl hx₃ hx₄ hholeL)
    (hshort _ _ _ _ _ hm hx₅ hy₀ htimeM) (hshort _ _ _ _ _ hhr hy₁ hy₂ hholeR) (hshort _ _ _ _ _ htr
    hy₅ hy₆ htimeR)

end FPPCurvature
