/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Core
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry

/-! Compactness lower bounds for the gaps that cross one or both option transitions. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_option_gap_drop_layered {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p) (j : ℕ) :
    IsLayeredWalk L a b (p.drop j) := by
  have hd : (p.drop j).darts.Sublist p.darts := by
    rw [Walk.darts_drop]
    exact List.drop_sublist _ _
  exact ⟨fun d h => hp.1 d (hd.subset h), hp.2.sublist (hd.map _)⟩

private theorem hit_option_gap_take_layered {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p) (j : ℕ) :
    IsLayeredWalk L a b (p.take j) := by
  have hd : (p.take j).darts.Sublist p.darts := by
    rw [Walk.darts_take]
    exact List.take_sublist _ _
  exact ⟨fun d h => hp.1 d (hd.subset h), hp.2.sublist (hd.map _)⟩

private theorem hit_option_gap_shift_bounds (d : ℕ) (b : Bool) :
    0 ≤ boolShift d b ∧ boolShift d b ≤ d := by
  cases b <;> simp [boolShift]

/-- The non-row gap passing through the option layer has a single split-walk floor. A gap
beginning or ending within the option layer uses only the single transition that it crosses. -/
theorem hit_option_transition_gap_floor (μ : PtNorm 1) (t : ℝ) (L d m i : ℕ)
    (κ : OptionKind) (cell : Finset ℤ) (hκ : κ.IsAdmissible cell) (hi : i < m)
    (W : OptionWalk L d m i κ) (ω : Config 1)
    (InSq : Vertex 1 → Prop) (floor : ℝ)
    (hsplit : ∀ (a c b : ℤ) (x z : Vertex 1) (y e : ℤ),
      0 ≤ e → e ≤ d →
      ∀ (p : (latticeGraph 1).Walk x (cutSite L c y))
        (q : (latticeGraph 1).Walk (cutSite L c (y - e)) z),
        IsLayeredWalk L a c p → IsLayeredWalk L c b q → InSq x → InSq z →
        floor ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p +
          reducedCost μ t (deriv (slopeCost μ) t) ω q) :
    (∀ a b, InSq (W.pre.getVert a) → InSq (W.mid.getVert b) →
      floor ≤ reducedCost μ t (deriv (slopeCost μ) t) ω (W.pre.drop a) +
        reducedCost μ t (deriv (slopeCost μ) t) ω (W.mid.take b)) ∧
    (∀ a b, InSq (W.mid.getVert a) → InSq (W.post.getVert b) →
      floor ≤ reducedCost μ t (deriv (slopeCost μ) t) ω (W.mid.drop a) +
        reducedCost μ t (deriv (slopeCost μ) t) ω (W.post.take b)) ∧
    (∀ a b, InSq (W.pre.getVert a) → InSq (W.post.getVert b) →
      floor ≤ reducedCost μ t (deriv (slopeCost μ) t) ω (W.pre.drop a) +
        reducedCost μ t (deriv (slopeCost μ) t) ω W.mid +
        reducedCost μ t (deriv (slopeCost μ) t) ω (W.post.take b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨he₀, he₁⟩ := hit_option_gap_shift_bounds d κ.dispCut
    exact hsplit 0 i (i + 1) _ _ W.y₁ _ he₀ he₁ _ _
      (hit_option_gap_drop_layered W.pre W.pre_layered a)
      (hit_option_gap_take_layered W.mid W.mid_layered b) ha hb
  · intro a b ha hb
    obtain ⟨he₀, he₁⟩ := hit_option_gap_shift_bounds d κ.dispNext
    exact hsplit i (i + 1) m _ _ W.y₂ _ he₀ he₁ _ _
      (hit_option_gap_drop_layered W.mid W.mid_layered a)
      (hit_option_gap_take_layered W.post W.post_layered b) ha hb
  · intro a b ha hb
    obtain ⟨c, y, e, p, q, he₀, he₁, hp, hq, _, _, _, hc⟩ :=
      hit_core_split μ t L d m i κ cell hκ hi W ω a b
    rw [← hc]
    exact hsplit 0 c m _ _ y e he₀ he₁ p q hp hq ha hb

end FPPCurvature
