/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Ring

/-! The three pieces between the two inside row segments form one walk split at a cut
(pl:4824–4826). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_core_drop_layered {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p) (j : ℕ) :
    IsLayeredWalk L a b (p.drop j) := by
  have hd : (p.drop j).darts.Sublist p.darts := by
    rw [Walk.darts_drop]
    exact List.drop_sublist _ _
  exact ⟨fun d h => hp.1 d (hd.subset h), hp.2.sublist (hd.map _)⟩

private theorem hit_core_take_layered {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p) (j : ℕ) :
    IsLayeredWalk L a b (p.take j) := by
  have hd : (p.take j).darts.Sublist p.darts := by
    rw [Walk.darts_take]
    exact List.take_sublist _ _
  exact ⟨fun d h => hp.1 d (hd.subset h), hp.2.sublist (hd.map _)⟩

private theorem hit_core_copy_layered {L : ℕ} {a b : ℤ} {u v u' v' : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hu : u = u') (hv : v = v') :
    IsLayeredWalk L a b (p.copy hu hv) ↔ IsLayeredWalk L a b p := by
  subst u'
  subst v'
  simp only [Walk.copy_rfl_rfl]

private theorem hit_core_append_reduced (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v w : Vertex 1} (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (p.append q) =
      reducedCost μ t (deriv (slopeCost μ) t) ω p + reducedCost μ t (deriv (slopeCost μ) t) ω q :=
        by
  simp only [reducedCost, CurvatureVariance.Infra.FPP.walkCost_append, NNReal.coe_add, tangentLine,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem hit_core_copy_reduced (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v) (hu : u = u') (hv : v = v') :
    reducedCost μ t (deriv (slopeCost μ) t) ω (p.copy hu hv) =
      reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  subst u'
  subst v'
  simp only [Walk.copy_rfl_rfl]

private theorem hit_boolShift_bounds (d : ℕ) (b : Bool) : 0 ≤ boolShift d b ∧ boolShift d b ≤ d :=
  by
  cases b <;> simp [boolShift]

/-- The portion of an admissible option after `b₁` and before `a₂` has at most one jump.
Gluing at the other cut preserves both its support and its reduced cost. -/
theorem hit_core_split (μ : PtNorm 1) (t : ℝ) (L d m i : ℕ) (κ : OptionKind) (cell : Finset ℤ)
    (hκ : κ.IsAdmissible cell) (hi : i < m) (W : OptionWalk L d m i κ) (ω : Config 1) (b₁ a₂ : ℕ) :
    ∃ (c y e : ℤ) (p : (latticeGraph 1).Walk (W.pre.getVert b₁) (cutSite L c y))
      (q : (latticeGraph 1).Walk (cutSite L c (y - e)) (W.post.getVert a₂)),
      0 ≤ e ∧ e ≤ d ∧ IsLayeredWalk L 0 c p ∧ IsLayeredWalk L c m q ∧
      (∀ v ∈ (W.pre.drop b₁).support, v ∈ p.support ∨ v ∈ q.support) ∧
      (∀ v ∈ W.mid.support, v ∈ p.support ∨ v ∈ q.support) ∧
      (∀ v ∈ (W.post.take a₂).support, v ∈ p.support ∨ v ∈ q.support) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p + reducedCost μ t (deriv (slopeCost μ) t) ω q =
        reducedCost μ t (deriv (slopeCost μ) t) ω (W.pre.drop b₁) +
          reducedCost μ t (deriv (slopeCost μ) t) ω W.mid +
          reducedCost μ t (deriv (slopeCost μ) t) ω (W.post.take a₂) := by
  let pre := W.pre.drop b₁
  let post := W.post.take a₂
  have hp := hit_core_drop_layered W.pre W.pre_layered b₁
  have hq := hit_core_take_layered W.post W.post_layered a₂
  by_cases hcut : κ.dispCut = false
  · have hmid : cutSite L i (W.y₁ - boolShift d κ.dispCut) = cutSite L i W.y₁ := by
      simp only [hcut, boolShift, Bool.false_eq_true, ite_false, sub_zero]
    let mid := W.mid.copy hmid rfl
    have hm := (hit_core_copy_layered W.mid hmid rfl).mpr W.mid_layered
    obtain ⟨he₀, he₁⟩ := hit_boolShift_bounds d κ.dispNext
    refine ⟨i + 1, W.y₂, boolShift d κ.dispNext, pre.append mid, post,
      he₀, he₁, hp.append (by omega) (by omega) hm, hq, ?_, ?_, ?_, ?_⟩
    · exact fun v hv => Or.inl ((Walk.mem_support_append_iff pre mid).mpr (Or.inl hv))
    · intro v hv
      exact Or.inl ((Walk.mem_support_append_iff pre mid).mpr
        (Or.inr (by simpa only [mid, Walk.support_copy] using hv)))
    · exact fun _ hv => Or.inr hv
    · rw [hit_core_append_reduced, hit_core_copy_reduced]
  · have hnext : κ.dispNext = false := by
      rcases hκ with h | ⟨_, _, _, h⟩
      · exact (hcut h.2).elim
      · exact h
    have heq : cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext) = cutSite L (i + 1) W.y₂ := by
      simp only [hnext, boolShift, Bool.false_eq_true, ite_false, sub_zero]
    let tail := post.copy heq rfl
    have htail := (hit_core_copy_layered post heq rfl).mpr hq
    obtain ⟨he₀, he₁⟩ := hit_boolShift_bounds d κ.dispCut
    refine ⟨i, W.y₁, boolShift d κ.dispCut, pre, W.mid.append tail, he₀, he₁,
      hp, W.mid_layered.append (by omega) (by omega) htail, ?_, ?_, ?_, ?_⟩
    · exact fun _ hv => Or.inl hv
    · exact fun _ hv => Or.inr ((Walk.mem_support_append_iff W.mid tail).mpr (Or.inl hv))
    · intro v hv
      exact Or.inr ((Walk.mem_support_append_iff W.mid tail).mpr
        (Or.inr (by simpa only [tail, post, Walk.support_copy] using hv)))
    · rw [hit_core_append_reduced, hit_core_copy_reduced, add_assoc]

/-- Applying the split-walk height estimate to the option core controls every vertex demanded in
the conclusion of y:hit. -/
theorem hit_core_height_of_split_bound (μ : PtNorm 1) (t : ℝ) (L d m i : ℕ) (κ : OptionKind)
    (cell : Finset ℤ) (hκ : κ.IsAdmissible cell) (hi : i < m) (W : OptionWalk L d m i κ)
    (ω : Config 1) (b₁ a₂ : ℕ) (o : Vertex 1) (r B C₂ : ℝ)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω (W.pre.drop b₁) +
          reducedCost μ t (deriv (slopeCost μ) t) ω W.mid +
          reducedCost μ t (deriv (slopeCost μ) t) ω (W.post.take a₂) ≤ B) :
    (∀ (c y e : ℤ) (p : (latticeGraph 1).Walk (W.pre.getVert b₁) (cutSite L c y))
      (q : (latticeGraph 1).Walk (cutSite L c (y - e)) (W.post.getVert a₂)),
      0 ≤ e → e ≤ d → IsLayeredWalk L 0 c p → IsLayeredWalk L c m q →
      reducedCost μ t (deriv (slopeCost μ) t) ω p + reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ B
      →
      (∀ v ∈ p.support, |scaledY μ t o r v| ≤ C₂) ∧
        (∀ v ∈ q.support, |scaledY μ t o r v| ≤ C₂)) →
    (∀ n, b₁ ≤ n → n ≤ W.pre.length → |scaledY μ t o r (W.pre.getVert n)| ≤ C₂) ∧
      (∀ v ∈ W.mid.support, |scaledY μ t o r v| ≤ C₂) ∧
      (∀ n, n ≤ a₂ → |scaledY μ t o r (W.post.getVert n)| ≤ C₂) := by
  intro hsplit
  obtain ⟨c, y, e, p, q, he₀, he₁, hp, hq, hpre, hmid, hpost, heq⟩ :=
    hit_core_split μ t L d m i κ cell hκ hi W ω b₁ a₂
  obtain ⟨hP, hQ⟩ := hsplit c y e p q he₀ he₁ hp hq (heq.symm ▸ hcost)
  have hc v (h : v ∈ p.support ∨ v ∈ q.support) : |scaledY μ t o r v| ≤ C₂ :=
    h.elim (hP v) (hQ v)
  refine ⟨?_, fun v hv => hc v (hmid v hv), ?_⟩
  · intro n hn _
    have hv := (W.pre.drop b₁).getVert_mem_support (n - b₁)
    rw [Walk.drop_getVert, Nat.add_sub_of_le hn] at hv
    exact hc _ (hpre _ hv)
  · intro n hn
    have hv := (W.post.take a₂).getVert_mem_support n
    rw [Walk.take_getVert, min_eq_right hn] at hv
    exact hc _ (hpost _ hv)

end FPPCurvature
