/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Exterior comparisons that can drop the unused option and use the original ordinary level
minimum.
-/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_ordinary_attachment_copy (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u u' v : Vertex 1} (q : (latticeGraph 1).Walk u v) (he : u = u') :
    kernelCost μ t ω (q.copy he rfl) = kernelCost μ t ω q := by
  subst u'
  rw [Walk.copy_rfl_rfl]

/-- An original priced continuation bounds a retained prefix that ends before the option
layer. One can drop the unused option and compare the joined ordinary walk to the level minimum. -/
theorem hit_floor_of_ordinary_prefix_attachment (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Cls) (ω : Config 1)
    (hbot : levelMin μ t L pr J ω ≠ ⊥) (htop : levelMin μ t L pr J ω ≠ ⊤)
    {i y w : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ pr.m)
    (hy : y ∈ pr.grp J) {x : Vertex 1}
    (p : (latticeGraph 1).Walk (cutSite L 0 y) x) (q : (latticeGraph 1).Walk x (cutSite L pr.m w))
    (hp : IsLayeredWalk L 0 (i + 1) p) (hq : IsLayeredWalk L i pr.m q) (E c₀ : ℝ)
    (hcost : kernelCost μ t ω q - (pr.q - deriv (slopeCost μ) t) * (w : ℝ) ≤ E + c₀) :
    -E ≤ pr.price J y + (pr.q - deriv (slopeCost μ) t) * (y : ℝ) + kernelCost μ t ω p -
      (levelMin μ t L pr J ω).toReal + c₀ := by
  let V : FullWalk L pr.m :=
    ⟨y, w, p.append q, approach_append_overlapping_layer hi (by omega) hp hq⟩
  have hv := (sep_real_slack hL μ t pr J ω V hy hbot htop).1
  simp only [sepRealValue, V, sep_kernelCost_append] at hv
  linarith only [hv, hcost]

/-- An original priced arrival bounds a retained suffix that starts after the option layer.
The joined ordinary walk is admissible for the level minimum. -/
theorem hit_floor_of_ordinary_suffix_attachment (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Cls) (ω : Config 1)
    (hbot : levelMin μ t L pr J ω ≠ ⊥) (htop : levelMin μ t L pr J ω ≠ ⊤)
    {i y w : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ pr.m)
    (hy : y ∈ pr.grp J) {x : Vertex 1}
    (p : (latticeGraph 1).Walk (cutSite L 0 y) x) (q : (latticeGraph 1).Walk x (cutSite L pr.m w))
    (hp : IsLayeredWalk L 0 (i + 1) p) (hq : IsLayeredWalk L i pr.m q) (E c₀ : ℝ)
    (hcost : pr.price J y + (pr.q - deriv (slopeCost μ) t) * (y : ℝ) + kernelCost μ t ω p ≤
      (levelMin μ t L pr J ω).toReal - c₀ + E) :
    -E ≤ kernelCost μ t ω q - (pr.q - deriv (slopeCost μ) t) * (w : ℝ) - c₀ := by
  let V : FullWalk L pr.m :=
    ⟨y, w, p.append q, approach_append_overlapping_layer hi (by omega) hp hq⟩
  have hv := (sep_real_slack hL μ t pr J ω V hy hbot htop).1
  simp only [sepRealValue, V, sep_kernelCost_append] at hv
  linarith only [hv, hcost]

/-- When the attachment does not cross a displacement, its two parts form an ordinary
layered prefix in the original sample. -/
theorem hit_join_left_attachment (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (ω : Config 1) (i : ℤ) (hi : 0 ≤ i) (y a : ℤ) (x : Vertex 1)
    (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L i a))
    (q : (latticeGraph 1).Walk (cutSite L i (a - boolShift d false)) x)
    (hp : IsLayeredWalk L 0 i p) (hq : IsLayeredWalk L i (i + 1) q) :
    ∃ γ : (latticeGraph 1).Walk (cutSite L 0 y) x, IsLayeredWalk L 0 (i + 1) γ ∧
      kernelCost μ t ω γ = kernelCost μ t ω p + kernelCost μ t ω q := by
  have he : a - boolShift d false = a := by simp [boolShift]
  obtain ⟨q', hq', hc⟩ :
      ∃ q' : (latticeGraph 1).Walk (cutSite L i a) x, IsLayeredWalk L i (i + 1) q' ∧
        kernelCost μ t ω q' = kernelCost μ t ω q := by
    refine ⟨q.copy (congrArg _ he) rfl, ?_, hit_ordinary_attachment_copy μ t ω q _⟩
    simpa only [IsLayeredWalk, Walk.darts_copy] using hq
  exact ⟨p.append q', hp.append hi (by omega) hq', by rw [sep_kernelCost_append, hc]⟩

/-- Without an exit displacement, the two parts of the attachment form an ordinary layered
suffix in the original sample. -/
theorem hit_join_right_attachment (μ : PtNorm 1) (t : ℝ) (L d m : ℕ)
    (ω : Config 1) (i : ℤ) (hi : i + 1 ≤ m) (y a : ℤ) (x : Vertex 1)
    (p : (latticeGraph 1).Walk x (cutSite L (i + 1) a))
    (q : (latticeGraph 1).Walk (cutSite L (i + 1) (a - boolShift d false)) (cutSite L m y))
    (hp : IsLayeredWalk L i (i + 1) p) (hq : IsLayeredWalk L (i + 1) m q) :
    ∃ γ : (latticeGraph 1).Walk x (cutSite L m y), IsLayeredWalk L i m γ ∧
      kernelCost μ t ω γ = kernelCost μ t ω p + kernelCost μ t ω q := by
  have he : a - boolShift d false = a := by simp [boolShift]
  obtain ⟨q', hq', hc⟩ :
      ∃ q' : (latticeGraph 1).Walk (cutSite L (i + 1) a) (cutSite L m y),
        IsLayeredWalk L (i + 1) m q' ∧ kernelCost μ t ω q' = kernelCost μ t ω q := by
    refine ⟨q.copy (congrArg _ he) rfl, ?_, hit_ordinary_attachment_copy μ t ω q _⟩
    simpa only [IsLayeredWalk, Walk.darts_copy] using hq
  exact ⟨p.append q', hp.append (by omega) hi hq', by rw [sep_kernelCost_append, hc]⟩

end FPPCurvature
