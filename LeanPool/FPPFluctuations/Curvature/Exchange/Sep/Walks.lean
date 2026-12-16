/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.LayeredValue
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-! Transition cuts and real priced costs for exchanging portions of the approaching walks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem sep_cutIndex_append {L : ℕ} {u x v : Vertex 1} {i j k : ℤ}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L j k q) :
    cutIndex L j (p.append q) = p.length := by
  let f := fun d : (latticeGraph 1).Dart => decide (j ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have hp' : p.darts.findIdx f = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd => decide_eq_false (not_le_of_gt (hp.1 d hd).2.2)
  have hq' : q.darts.findIdx f = 0 := by
    cases h : q.darts with
    | nil => rfl
    | cons d ds =>
      have hd : d ∈ q.darts := by rw [h]; exact List.mem_cons_self
      rw [List.findIdx_cons]
      simp only [f, decide_eq_true (hq.1 d hd).2.1, ite_true]
  change (p.append q).darts.findIdx f = p.length
  rw [Walk.darts_append, List.findIdx_append, hp', hq']
  simp

theorem sep_cutIndex_le_length {L : ℕ} {u v : Vertex 1} (c : ℤ)
    (p : (latticeGraph 1).Walk u v) : cutIndex L c p ≤ p.length := by
  rw [cutIndex, ← Walk.length_darts]
  exact List.findIdx_le_length

theorem sep_cutPoint_eq {L : ℕ} (hL : 1 ≤ L) {c : ℤ}
    {m : ℕ} (W : FullWalk L m) (hc₀ : 0 ≤ c) (hcm : c ≤ m) :
    cutPoint L c W.walk = cutSite L c (walkCutHeight L c W.walk) := by
  obtain ⟨p, q, hw, hp, hq⟩ := exists_append_walkCutHeight hL hc₀ hcm W.walk W.layered
  conv_lhs => rw [hw]
  rw [cutPoint, sep_cutIndex_append _ _ hp hq, Walk.getVert_append', ite_eq_left le_rfl,
    Walk.getVert_length]

theorem sep_scaledU_cutSite {L d : ℕ} (o : Site) (r : ℝ) (c y : ℤ) :
    scaledU (siteVertex L d o) r (cutSite L c y) = (((c - o.1 : ℤ) : ℝ) * L) / r := by
  simp only [scaledU, siteVertex, cutSite, vtx, ← sub_mul, Int.cast_mul, Int.cast_natCast]

theorem sep_scaledCut_bounds {L : ℕ} (hL : 0 < L) (o : Site) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    u - (L : ℝ) / r < (((scaledCut L r o u - o.1 : ℤ) : ℝ) * L) / r ∧
      (((scaledCut L r o u - o.1 : ℤ) : ℝ) * L) / r ≤ u := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  simp only [scaledCut, add_sub_cancel_left]
  refine ⟨(lt_div_iff₀ hr).2 ?_, (div_le_iff₀ hr).2 ?_⟩
  · have hf := (div_lt_iff₀ hL').mp (Int.lt_floor_add_one (u * r / L))
    rw [sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith only [hf]
  · exact (le_div_iff₀ hL').mp (Int.floor_le (u * r / L))

theorem sep_cut_in_problem {L : ℕ} (hL : 0 < L) (o : Site) {m : ℕ} {r : ℝ}
    (hr : 0 < r) (ha : 8 * r ≤ (o.1 : ℝ) * L)
    (hb : (o.1 : ℝ) * L + 8 * r ≤ (m : ℝ) * L)
    {c : ℤ} (hc : |(((c - o.1 : ℤ) : ℝ) * L) / r| ≤ 8) :
    0 ≤ c ∧ c ≤ m := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨hlo, hhi⟩ := abs_le.mp hc
  replace hlo := (le_div_iff₀ hr).mp hlo
  replace hhi := (div_le_iff₀ hr).mp hhi
  simp only [Int.cast_sub, Int.cast_natCast, sub_mul, neg_mul] at hlo hhi
  constructor
  · exact_mod_cast (nonneg_of_mul_nonneg_left (by linarith only [ha, hlo]) hL' :
        0 ≤ (c : ℝ))
  · exact_mod_cast (le_of_mul_le_mul_right (by linarith only [hb, hhi]) hL' :
        (c : ℝ) ≤ (m : ℝ))

theorem sep_kernelCost_append (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u x v : Vertex 1} (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v) :
    kernelCost μ t ω (p.append q) = kernelCost μ t ω p + kernelCost μ t ω q := by
  simp only [kernelCost, CurvatureVariance.Infra.FPP.walkCost_append, NNReal.coe_add,
    kernelPrice, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem sep_kernelCost_eq_reducedCost {u v : Vertex 1}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (p : (latticeGraph 1).Walk u v)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    kernelCost μ t ω p = reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  rw [kernelCost, reducedCost, htangent]

/-- Initial price plus kernel cost and the correction from the walk's two endpoint heights. -/
@[expose] noncomputable def sepRealValue {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) : ℝ :=
  pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ +
    kernelCost μ t ω W.walk - (pr.q - deriv (slopeCost μ) t) * W.y₁

theorem sep_fullValue_coe {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) (hW : W.y₀ ∈ pr.grp J) :
    fullValue μ t L pr J ω W = (sepRealValue μ t pr J ω W : EReal) := by
  simp only [sepRealValue, fullValue, arrival, ite_eq_left hW, sub_eq_add_neg, ← EReal.coe_add]

theorem sep_start_mem_of_slack {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) (b : ℝ)
    (hM : levelMin μ t L pr J ω ≠ ⊤)
    (h : fullValue μ t L pr J ω W ≤ levelMin μ t L pr J ω + (b : EReal)) :
    W.y₀ ∈ pr.grp J := by
  by_contra hm
  simp only [fullValue, arrival, ite_eq_right hm, EReal.top_add_coe] at h
  exact (EReal.add_lt_top hM (EReal.coe_ne_top b)).not_ge h

theorem sep_real_slack {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m)
    (hW : W.y₀ ∈ pr.grp J) (hMb : levelMin μ t L pr J ω ≠ ⊥)
    (hMt : levelMin μ t L pr J ω ≠ ⊤) :
    0 ≤ sepRealValue μ t pr J ω W - (levelMin μ t L pr J ω).toReal ∧
    ∀ b : ℝ, (fullValue μ t L pr J ω W ≤ levelMin μ t L pr J ω + (b : EReal)) ↔
      sepRealValue μ t pr J ω W - (levelMin μ t L pr J ω).toReal ≤ b := by
  have he := EReal.coe_toReal hMt hMb
  have hc : continuation μ t L pr ω 0 W.y₀ ≤
      ((kernelCost μ t ω W.walk - (pr.q - deriv (slopeCost μ) t) * W.y₁ : ℝ) : EReal) := by
    rw [sep_continuation_eq_iInf hL]
    exact iInf_le_of_le W.y₁ (iInf_le_of_le W.walk (iInf_le _ W.layered))
  have hl : levelMin μ t L pr J ω ≤ fullValue μ t L pr J ω W := by
    apply (iInf_le _ W.y₀).trans
    rw [fullValue, add_assoc, ← EReal.coe_add, ← sub_eq_add_neg]
    exact add_le_add le_rfl hc
  rw [sep_fullValue_coe _ _ _ _ _ _ hW, ← he, EReal.coe_le_coe_iff] at hl
  refine ⟨sub_nonneg.mpr hl, fun b => ?_⟩
  conv_lhs => rw [sep_fullValue_coe _ _ _ _ _ _ hW, ← he, ← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith only [h]

theorem sep_cutPoint_append_suffix {L : ℕ} {u x v : Vertex 1} {i j c : ℤ}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L i j p) (hj : j ≤ c) :
    cutPoint L c (p.append q) = cutPoint L c q := by
  let f := fun d : (latticeGraph 1).Dart => decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have he : p.darts.findIdx f = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd =>
      decide_eq_false (not_le_of_gt ((hp.1 d hd).2.2.trans_le hj))
  have hi : cutIndex L c (p.append q) = p.length + cutIndex L c q := by
    change (p.append q).darts.findIdx f = p.length + q.darts.findIdx f
    rw [Walk.darts_append, List.findIdx_append, he]
    simp [Nat.add_comm]
  rw [cutPoint, hi, Walk.getVert_append, Nat.add_sub_cancel_left, ite_eq_right (by omega)]
  rfl

theorem sep_witSuffix_append {L : ℕ} {pr : LayerProblem} {c : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (W : FullWalk L pr.m) {y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L c y))
    (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m W.y₁))
    (hp : IsLayeredWalk L 0 c p) (hq : IsLayeredWalk L c pr.m q) (hW : W.walk = p.append q) :
    witSuffix μ t L pr ω W c =
      kernelCost μ t ω q - (pr.q - deriv (slopeCost μ) t) * W.y₁ := by
  simp only [witSuffix, hW, sep_cutIndex_append _ _ hp hq, kernelCost, Walk.darts_drop,
    Walk.darts_append, ← Walk.length_darts, List.drop_left,
    Walk.getVert_append', ite_eq_left le_rfl, walkCost]
  rw [Walk.length_darts, Walk.getVert_length]

theorem sep_wit_sum {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls) (c : ℤ) :
    witX μ t L pr o ω π J c + witZ μ t L pr o ω π J c =
      sepRealValue μ t pr J (primaryField ω) (π J) -
        (levelMin μ t L pr J (primaryField ω)).toReal := by
  dsimp only [witX, witZ, witSuffix, witPrefix, sepRealValue]
  have h := sep_kernelCost_append μ t (primaryField ω)
    ((π J).walk.take (cutIndex L c (π J).walk)) ((π J).walk.drop (cutIndex L c (π J).walk))
  rw [Walk.append_take_drop_eq] at h
  linarith only [h]

theorem sep_witSuffix_sub {L : ℕ} {pr : LayerProblem} (μ : PtNorm 1) (t : ℝ)
    (ω : Config 1) (W : FullWalk L pr.m) {a b : ℤ}
    (hi : cutIndex L a W.walk ≤ cutIndex L b W.walk)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    witSuffix μ t L pr ω W a - witSuffix μ t L pr ω W b =
      segmentReduced μ t ω W.walk (cutIndex L a W.walk) (cutIndex L b W.walk) := by
  rw [witSuffix, witSuffix, sep_kernelCost_eq_reducedCost _ _ _ _ htangent,
    sep_kernelCost_eq_reducedCost _ _ _ _ htangent]
  have h₁ := compact_reducedCost_split μ t ω W.walk hi
  have h₂ := reducedCost_append μ t (deriv (slopeCost μ) t) ω
    (W.walk.take (cutIndex L a W.walk)) (W.walk.drop (cutIndex L a W.walk))
  rw [Walk.append_take_drop_eq] at h₂
  linarith only [h₁, h₂]

theorem sep_cutIndex_mono {L : ℕ} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {a b : ℤ} (hab : a ≤ b) : cutIndex L a p ≤ cutIndex L b p := by
  unfold cutIndex
  generalize p.darts = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.findIdx_cons, List.findIdx_cons]
    split <;> split
    · exact le_rfl
    · exact Nat.zero_le _
    · rename_i hn hy
      exact False.elim (hn (decide_eq_true (hab.trans (of_decide_eq_true hy))))
    · omega

/-- Join the prefix of one walk at cut `a` to the suffix of another at cut `b`.
The error compares the two connector minima, together with the tolerance of the chosen connector. -/
theorem sep_exchange_cut {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (W W' : FullWalk L pr.m) {a b : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pr.m)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    {S S' E δ : ℝ} (hδ : 0 < δ)
    (hS : cutReduced μ t L ω a b (walkCutHeight L a W'.walk) (walkCutHeight L b W'.walk) = ↑S)
    (hS' : cutReduced μ t L ω a b (walkCutHeight L a W.walk) (walkCutHeight L b W'.walk) = ↑S')
    (hchange : S' - S ≤ E) :
    ∃ V : FullWalk L pr.m, V.y₀ = W.y₀ ∧
      (∀ c : ℤ, b ≤ c → cutPoint L c V.walk = cutPoint L c W'.walk) ∧
      (∀ d ∈ V.walk.darts, b ≤ layerOf L ⟨d.edge, d.edge_mem⟩ → d ∈ W'.walk.darts) ∧
      sepRealValue μ t pr J ω V ≤ sepRealValue μ t pr J ω W +
        witSuffix μ t L pr ω W' a - witSuffix μ t L pr ω W a + (E + δ) := by
  obtain ⟨p, q, hw, hp, hq⟩ := exists_append_walkCutHeight hL ha (hab.trans hb) W.walk W.layered
  obtain ⟨p', q', r', hw', hp', hq', hr'⟩ := compact_two_cut_split hL ha hab hb W'.walk W'.layered
  obtain ⟨v, hv, hcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS' hδ
  have hmin := compact_cutReduced_le_walk μ t ω q' hq'
  rw [hS, EReal.coe_le_coe_iff] at hmin
  rw [← sep_kernelCost_eq_reducedCost μ t ω q' htangent] at hmin
  rw [← sep_kernelCost_eq_reducedCost μ t ω v htangent] at hcost
  let V : FullWalk L pr.m := ⟨W.y₀, W'.y₁, (p.append v).append r',
    (hp.append ha hab hv).append (ha.trans hab) hb hr'⟩
  refine ⟨V, rfl, ?_, ?_, ?_⟩
  · intro c hc
    change cutPoint L c ((p.append v).append r') = _
    rw [sep_cutPoint_append_suffix _ _ (hp.append ha hab hv) hc]
    conv_rhs => rw [hw', sep_cutPoint_append_suffix _ _ (hp'.append ha hab hq') hc]
  · intro d hd hl
    change d ∈ ((p.append v).append r').darts at hd
    rw [Walk.darts_append, List.mem_append] at hd
    have hdr := hd.resolve_left fun hd => (not_lt_of_ge hl) (((hp.append ha hab hv).1 d hd).2.2)
    rw [hw', Walk.darts_append, List.mem_append]
    exact Or.inr hdr
  · have hs := sep_witSuffix_append μ t ω W p q hp hq hw
    have hs' := sep_witSuffix_append μ t ω W' p' (q'.append r') hp' (hq'.append hab hb hr')
      (hw'.trans (Walk.append_assoc ..).symm)
    rw [sep_kernelCost_append] at hs'
    dsimp only [V, sepRealValue]
    have hwcost := congrArg (kernelCost μ t ω) hw
    rw [sep_kernelCost_append] at hwcost
    rw [hs, hs', sep_kernelCost_append, sep_kernelCost_append]
    linarith only [hchange, hmin, hcost, hwcost]

end FPPCurvature
