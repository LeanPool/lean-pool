/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.OptionCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Exterior comparisons when the retained piece ends or starts inside the modified layer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_option_splice_layer {L : ℕ} {a i b : ℤ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hp : IsLayeredWalk L a (i + 1) p) (hq : IsLayeredWalk L i b q)
    (ha : a ≤ i) (hb : i + 1 ≤ b) :
    IsLayeredWalk L a b (p.append q) := by
  constructor
  · intro dart hd
    rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim ((hp.mono le_rfl hb).1 dart) ((hq.mono ha le_rfl).1 dart)
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, ?_⟩
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ a ha rfl _ b hb rfl
    exact (Int.lt_add_one_iff.mp (hp.1 a ha).2.2).trans (hq.1 b hb).2.1

private theorem hit_real_option_floor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z)
    (J : Cls) (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) (hy : W.y₀ ∈ pr.grp J) :
    (levelMin μ t L pr J (primaryField z)).toReal ≤
      pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
        kernelCost μ t (primaryField z) W.pre +
        kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) W.mid +
        kernelCost μ t (primaryField z) W.post -
        (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) + ρ := by
  have h := hit_optionValue_floor μ t L d pr o ρ z hfloor J hbot hi hκ W
  rw [← EReal.coe_toReal htop hbot, optionValue, arrival] at h
  simp only [ite_eq_left hy, ← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_eq_add_neg] at h
  exact h

/-- For a mark inside the modified layer, keep the prefix and finish that layer in the same
option field. Any displacement upon entering the layer is retained. The connector on the right
starts on the prescribed side of the exit displacement. -/
theorem hit_central_prefix_floor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z)
    (J : Cls) (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) (hy : W.y₀ ∈ pr.grp J)
    (j : ℕ) (y₂ y₃ : ℤ)
    (q : (latticeGraph 1).Walk (W.mid.getVert j) (cutSite L (o.1 + 1) y₂))
    (hq : IsLayeredWalk L o.1 (o.1 + 1) q)
    (p : (latticeGraph 1).Walk (cutSite L (o.1 + 1) (y₂ - boolShift d κ.dispNext))
      (cutSite L pr.m y₃))
    (hp : IsLayeredWalk L (o.1 + 1) pr.m p)
    (E c₀ : ℝ)
    (hcost : kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) q +
      kernelCost μ t (primaryField z) p - (pr.q - deriv (slopeCost μ) t) * (y₃ : ℝ) ≤ E + c₀) :
    -(E + ρ) ≤ pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
      kernelCost μ t (primaryField z) W.pre +
      kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) (W.mid.take j) -
      (levelMin μ t L pr J (primaryField z)).toReal + c₀ := by
  have hm : IsLayeredWalk L o.1 (o.1 + 1) (W.mid.take j) := by
    have hsub : (W.mid.take j).darts.Sublist W.mid.darts := by
      rw [Walk.darts_take]
      exact List.take_sublist _ _
    exact ⟨fun a ha => W.mid_layered.1 a (hsub.subset ha), W.mid_layered.2.sublist (hsub.map _)⟩
  let V : OptionWalk L d pr.m o.1 κ :=
    ⟨W.y₀, W.y₁, y₂, y₃, W.pre, (W.mid.take j).append q, p, W.pre_layered,
      hit_option_splice_layer _ _ hm hq le_rfl le_rfl, hp⟩
  have hf := hit_real_option_floor μ t L d pr o ρ z hfloor J hbot htop hi hκ V hy
  simp only [V, sep_kernelCost_append] at hf
  linarith only [hf, hcost]

/-- For a mark inside the modified layer, the left connector enters on the prescribed side
of that layer. The retained middle piece and suffix preserve the kind and its displacement. -/
theorem hit_central_suffix_floor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z)
    (J : Cls) (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ)
    (j : ℕ) (y₀ y₁ : ℤ) (hy : y₀ ∈ pr.grp J)
    (p : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L o.1 y₁))
    (hp : IsLayeredWalk L 0 o.1 p)
    (q : (latticeGraph 1).Walk (cutSite L o.1 (y₁ - boolShift d κ.dispCut)) (W.mid.getVert j))
    (hq : IsLayeredWalk L o.1 (o.1 + 1) q)
    (E c₀ : ℝ)
    (hcost : pr.price J y₀ + (pr.q - deriv (slopeCost μ) t) * (y₀ : ℝ) +
      kernelCost μ t (primaryField z) p +
      kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) q ≤
        (levelMin μ t L pr J (primaryField z)).toReal - c₀ + E) :
    -(E + ρ) ≤ kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) (W.mid.drop j) +
      kernelCost μ t (primaryField z) W.post - (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀ :=
      by
  have hm : IsLayeredWalk L o.1 (o.1 + 1) (W.mid.drop j) := by
    have hsub : (W.mid.drop j).darts.Sublist W.mid.darts := by
      rw [Walk.darts_drop]
      exact List.drop_sublist _ _
    exact ⟨fun a ha => W.mid_layered.1 a (hsub.subset ha), W.mid_layered.2.sublist (hsub.map _)⟩
  let V : OptionWalk L d pr.m o.1 κ :=
    ⟨y₀, y₁, W.y₂, W.y₃, p, q.append (W.mid.drop j), W.post, hp,
      hit_option_splice_layer _ _ hq hm le_rfl le_rfl, W.post_layered⟩
  have hf := hit_real_option_floor μ t L d pr o ρ z hfloor J hbot htop hi hκ V hy
  simp only [V, sep_kernelCost_append] at hf
  linarith only [hf, hcost]

/-- A retained prefix ending beyond the option layer can connect to the right witness.
The original option comparison keeps both transitions exactly as used by the retained prefix. -/
theorem hit_post_prefix_floor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z)
    (J : Cls) (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) (hy : W.y₀ ∈ pr.grp J)
    (j : ℕ) (y₃ i : ℤ) (hai : (o.1 : ℤ) + 1 ≤ i) (hib : i + 1 ≤ pr.m)
    (hpre : IsLayeredWalk L (o.1 + 1) (i + 1) (W.post.take j))
    (p : (latticeGraph 1).Walk (W.post.getVert j) (cutSite L pr.m y₃))
    (hp : IsLayeredWalk L i pr.m p) (E c₀ : ℝ)
    (hcost : kernelCost μ t (primaryField z) p - (pr.q - deriv (slopeCost μ) t) * (y₃ : ℝ) ≤ E + c₀)
    :
    -(E + ρ) ≤ pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
      kernelCost μ t (primaryField z) W.pre +
      kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) W.mid +
      kernelCost μ t (primaryField z) (W.post.take j) -
      (levelMin μ t L pr J (primaryField z)).toReal + c₀ := by
  let V : OptionWalk L d pr.m o.1 κ :=
    ⟨W.y₀, W.y₁, W.y₂, y₃, W.pre, W.mid, (W.post.take j).append p,
      W.pre_layered, W.mid_layered, hit_option_splice_layer _ _ hpre hp hai hib⟩
  have hf := hit_real_option_floor μ t L d pr o ρ z hfloor J hbot htop hi hκ V hy
  simp only [V, sep_kernelCost_append] at hf
  linarith only [hf, hcost]

/-- A retained suffix starting before the option layer can connect from the left witness.
The original option comparison keeps the two transitions on the retained suffix. -/
theorem hit_pre_suffix_floor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (ρ : ℝ) (z : RSample) (hfloor : OptionFloor μ t L d pr o ρ z)
    (J : Cls) (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    (hi : o.1 < pr.m) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) (j : ℕ) (y₀ i : ℤ) (hy : y₀ ∈ pr.grp J)
    (hai : 0 ≤ i) (hib : i + 1 ≤ o.1)
    (p : (latticeGraph 1).Walk (cutSite L 0 y₀) (W.pre.getVert j))
    (hp : IsLayeredWalk L 0 (i + 1) p) (hpost : IsLayeredWalk L i o.1 (W.pre.drop j))
    (E c₀ : ℝ)
    (hcost : pr.price J y₀ + (pr.q - deriv (slopeCost μ) t) * (y₀ : ℝ) +
      kernelCost μ t (primaryField z) p ≤
        (levelMin μ t L pr J (primaryField z)).toReal - c₀ + E) :
    -(E + ρ) ≤ kernelCost μ t (primaryField z) (W.pre.drop j) +
      kernelCost μ t (κ.field L t d o.1 (primaryField z) (auxField z)) W.mid +
      kernelCost μ t (primaryField z) W.post - (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀ :=
      by
  let V : OptionWalk L d pr.m o.1 κ :=
    ⟨y₀, W.y₁, W.y₂, W.y₃, p.append (W.pre.drop j), W.mid, W.post,
      hit_option_splice_layer _ _ hp hpost hai hib, W.mid_layered, W.post_layered⟩
  have hf := hit_real_option_floor μ t L d pr o ρ z hfloor J hbot htop hi hκ V hy
  simp only [V, sep_kernelCost_append] at hf
  linarith only [hf, hcost]

end FPPCurvature
