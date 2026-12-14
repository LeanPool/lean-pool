/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import Mathlib.Tactic.Linarith

/-! Priced cost and the specified transition height under concatenation of the exchange walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The append of two layered pieces is layered on the combined interval. -/
theorem upper_layered_append {L : ℕ} {a b c : ℤ} {x y z : Vertex 1}
    {p : (latticeGraph 1).Walk x y} {q : (latticeGraph 1).Walk y z}
    (hab : a ≤ b) (hbc : b ≤ c) (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L b c q) :
    IsLayeredWalk L a c (p.append q) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨hn, ha, hb⟩ := hp.1 d hd
      exact ⟨hn, ha, hb.trans_le hbc⟩
    · obtain ⟨hn, hb, hc⟩ := hq.1 d hd
      exact ⟨hn, hab.trans hb, hc⟩
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, ?_⟩
    intro i hi j hj
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    exact ((hp.1 _ hd).2.2.trans_le (hq.1 _ he).2.1).le

/-- The selected prefix, expressed using any layered split at its transition cut. -/
theorem upper_witPrefix_append {L : ℕ} {pr : LayerProblem} {c : ℤ}
    (μ : PtNorm 1) (t : ℝ) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) {y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L c y))
    (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m W.y₁))
    (hp : IsLayeredWalk L 0 c p) (hq : IsLayeredWalk L c pr.m q) (hW : W.walk = p.append q) :
    witPrefix μ t L pr J ω W c =
      pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ + kernelCost μ t ω p := by
  simp only [witPrefix, hW, sep_cutIndex_append _ _ hp hq, kernelCost, Walk.darts_take,
    Walk.darts_append, ← Walk.length_darts, List.take_left,
    Walk.getVert_append', ite_eq_left le_rfl, walkCost]
  rw [Walk.length_darts, Walk.getVert_length]

/-- Splice a connector between two original witnesses. The normalized prefix and suffix
offsets enter the priced value additively, and the transition height of the connector is
retained at its specified cut. -/
theorem upper_fullValue_of_connector {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls) (o : Site)
    (ω₀ : RSample) (ω : Config 1) (π : Cls → FullWalk L pr.m)
    {a c b y : ℤ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ pr.m)
    (hstart : (π J).y₀ ∈ pr.grp J)
    (hbot : levelMin μ t L pr J (primaryField ω₀) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField ω₀) ≠ ⊤)
    (hpCost : kernelCost μ t ω ((π J).walk.take (cutIndex L a (π J).walk)) ≤
      kernelCost μ t (primaryField ω₀) ((π J).walk.take (cutIndex L a (π J).walk)))
    (hsCost : kernelCost μ t ω ((π .A).walk.drop (cutIndex L b (π .A).walk)) ≤
      kernelCost μ t (primaryField ω₀) ((π .A).walk.drop (cutIndex L b (π .A).walk)))
    (l : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a (π J).walk)) (cutSite L c y))
    (r : (latticeGraph 1).Walk (cutSite L c y) (cutSite L b (walkCutHeight L b (π .A).walk)))
    (hl : IsLayeredWalk L a c l) (hr : IsLayeredWalk L c b r) :
    ∃ W : FullWalk L pr.m, walkCutHeight L c W.walk = y ∧
      fullValue μ t L pr J ω W ≤ levelMin μ t L pr J (primaryField ω₀) +
        ((witX μ t L pr o ω₀ π J a + witZ μ t L pr o ω₀ π .A b +
          (kernelCost μ t ω l + kernelCost μ t ω r) : ℝ) : EReal) := by
  obtain ⟨p, q, hJ, hp, hq⟩ :=
    exists_append_walkCutHeight hL ha (hac.trans (hcb.trans hb)) (π J).walk (π J).layered
  obtain ⟨s, v, hA, hs, hv⟩ :=
    exists_append_walkCutHeight hL (ha.trans (hac.trans hcb)) hb (π .A).walk (π .A).layered
  have hpl := upper_layered_append ha hac hp hl
  have hrv := upper_layered_append hcb hb hr hv
  let W : FullWalk L pr.m := ⟨(π J).y₀, (π .A).y₁, (p.append l).append (r.append v),
    upper_layered_append (ha.trans hac) (hcb.trans hb) hpl hrv⟩
  refine ⟨W, walkCutHeight_eq_of_append hL _ _ hpl hrv, ?_⟩
  have hpre := upper_witPrefix_append μ t J (primaryField ω₀) (π J) p q hp hq hJ
  have hsuf := sep_witSuffix_append μ t (primaryField ω₀) (π .A) s v hs hv hA
  simp only [W, fullValue, arrival, ite_eq_left hstart, ← EReal.coe_add, witX, witZ]
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff,
    hpre, hsuf, sep_kernelCost_append, sep_kernelCost_append, sep_kernelCost_append]
  have hp' := upper_witPrefix_append μ t J ω (π J) p q hp hq hJ
  have hv' := sep_witSuffix_append μ t ω (π .A) s v hs hv hA
  dsimp only [witPrefix] at hp'
  dsimp only [witSuffix] at hv'
  simp only [EReal.toReal_coe]
  linarith only [hpCost, hsCost, hp', hv', hpre, hsuf,
    show witPrefix μ t L pr J (primaryField ω₀) (π J) a =
        pr.price J (π J).y₀ + (pr.q - deriv (slopeCost μ) t) * (π J).y₀ +
          kernelCost μ t (primaryField ω₀) ((π J).walk.take (cutIndex L a (π J).walk)) from rfl,
    show witSuffix μ t L pr (primaryField ω₀) (π .A) b =
        kernelCost μ t (primaryField ω₀) ((π .A).walk.drop (cutIndex L b (π .A).walk)) -
          (pr.q - deriv (slopeCost μ) t) * (π .A).y₁ from rfl]

end FPPCurvature
