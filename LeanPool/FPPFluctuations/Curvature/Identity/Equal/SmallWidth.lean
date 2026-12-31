/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! At widths zero and one the neighboring differences and the cut mark vanish. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

private theorem equal_height_of_layered_one {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk 1 i j p) : u.2 0 = v.2 0 := by
  induction p with
  | nil => rfl
  | @cons u x v h p ih =>
    let e : (latticeGraph 1).Dart := ⟨(u, x), h⟩
    have hc : u.1 ≠ x.1 := fun hh =>
      (hp.1 e List.mem_cons_self).1 ⟨hh, one_dvd _⟩
    have hd : u.2 0 = x.2 0 := by
      rcases latticeGraph_adj.mp h with rfl | rfl | ⟨_, rfl | rfl⟩
      · simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
      · simp only [Prod.snd_sub, Pi.sub_apply, Pi.zero_apply, sub_zero]
      · exact (hc (add_zero _).symm).elim
      · exact (hc (sub_zero _).symm).elim
    exact hd.trans (ih ⟨fun d hd => hp.1 d (List.mem_cons_of_mem _ hd),
      (List.pairwise_cons.mp hp.2).2⟩)

private theorem equal_arrival_one_top (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (i : ℕ) {y : ℤ} (hy : y ∉ pr.grp J) :
    arrival μ t 1 pr J ω i y = ⊤ := by
  rw [arrival_eq_iInf_layeredWalk]
  apply top_unique
  refine le_iInf fun x => le_iInf₂ fun p hp => ?_
  have hxy : x = y := equal_height_of_layered_one p hp
  subst x
  classical
  simp only [arrival, ite_eq_right hy, EReal.top_add_coe, le_refl]

private theorem equal_zero_kernelCost (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {i j : ℤ} (hi : 1 ≤ i) {u v : Vertex 1} (q : (latticeGraph 1).Walk u v)
    (hq : IsLayeredWalk 0 i j q) : kernelCost μ t ω q = 0 := by
  cases q with
  | nil => exact options_kernelCost_nil μ t ω _
  | cons h r =>
    have hd := hq.1 _ (by rw [Walk.darts_cons]; exact List.mem_cons_self)
    simp only [layerOf, Nat.cast_zero, Int.ediv_zero] at hd
    omega

private theorem equal_zero_kernel (μ : PtNorm 1) (t : ℝ) {i : ℤ} (hi : 1 ≤ i)
    (ω : Config 1) (y w : ℤ) :
    layerKernel μ t 0 i ω y w = if y = w then 0 else ⊤ := by
  rw [options_layerKernel_eq]
  split
  · rename_i h
    subst w
    have he : cutSite 0 i y = cutSite 0 (i + 1) y := by simp only [cutSite, Nat.cast_zero, mul_zero]
    let p : (latticeGraph 1).Walk (cutSite 0 i y) (cutSite 0 (i + 1) y) := Walk.nil.copy rfl he
    have hp : IsLayeredWalk 0 i (i + 1) p := by simp [IsLayeredWalk, p]
    have hn (q : OptionsLayerWalk 0 i (i + 1) y y) : (kernelCost μ t ω q.val : EReal) = 0 := by
      rw [equal_zero_kernelCost μ t ω hi q.val q.property, EReal.coe_zero]
    exact (iInf_le_of_le ⟨p, hp⟩ (hn ⟨p, hp⟩).le).antisymm (le_iInf fun q => (hn q).ge)
  · rename_i h
    apply top_unique
    exact le_iInf fun q => (h (options_layerWalk_height_eq (by decide) hi q.val q.property)).elim

private theorem equal_zero_continuation (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (ω : Config 1) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ pr.m) (y : ℤ) :
    continuation μ t 0 pr ω i y = ((-((pr.q - deriv (slopeCost μ) t) * y) : ℝ) : EReal) := by
  rw [continuation_eq_iInf_layeredWalk μ t 0 pr ω i him]
  have he : cutSite 0 i y = cutSite 0 pr.m y := by simp only [cutSite, Nat.cast_zero, mul_zero]
  let p : (latticeGraph 1).Walk (cutSite 0 i y) (cutSite 0 pr.m y) := Walk.nil.copy rfl he
  have hp : IsLayeredWalk 0 i pr.m p := by simp [IsLayeredWalk, p]
  apply le_antisymm
  · refine (iInf_le_of_le y (iInf₂_le p hp)).trans ?_
    rw [equal_zero_kernelCost μ t ω (by omega : (1 : ℤ) ≤ i) p hp, EReal.coe_zero, zero_add]
  · refine le_iInf fun w => le_iInf₂ fun q hq => ?_
    have hw : y = w := options_layerWalk_height_eq (by decide) (by omega : (1 : ℤ) ≤ i) q hq
    subst w
    rw [equal_zero_kernelCost μ t ω (by omega : (1 : ℤ) ≤ i) q hq, EReal.coe_zero, zero_add]

private theorem equal_zero_arrival_step (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (ω : Config 1) (J : Cls) {i : ℕ} (hi : 1 ≤ i) (y : ℤ) :
    arrival μ t 0 pr J ω (i + 1) y = arrival μ t 0 pr J ω i y := by
  simp only [arrival, equal_zero_kernel μ t (by omega : (1 : ℤ) ≤ i)]
  apply le_antisymm
  · exact (iInf_le _ y).trans_eq (by rw [ite_eq_left rfl, add_zero])
  · apply le_iInf
    intro w
    split
    · rename_i h
      rw [h, add_zero]
    · rw [EReal.add_top_of_ne_bot (options_arrival_ne_bot μ t 0 pr J ω i w)]
      exact le_top

private theorem equal_zero_vMinus (μ : PtNorm 1) (t : ℝ) (d n : ℕ) (pr : LayerProblem)
    (ω : RSample) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ pr.m) (b : ℝ) :
    vMinus μ t 0 d n pr ω i b = vPlus μ t 0 d pr ω i b := by
  have hlabel (y : ℤ) : LabelOne μ t 0 pr (primaryField ω) (i + 1) b y ↔
      LabelOne μ t 0 pr (primaryField ω) i b y := by
    simp only [LabelOne, ne_eq, show ¬ i = 0 by omega, show ¬ i + 1 = 0 by omega,
      false_and, false_or, true_and, not_false_eq_true,
      equal_zero_arrival_step μ t pr (primaryField ω) _ hi]
  have hshift (y : ℤ) : labelShift μ t 0 d pr (primaryField ω) (i + 1) b y =
      labelShift μ t 0 d pr (primaryField ω) i b y := by
    classical
    simp only [labelShift, hlabel]
  simp only [vMinus, vPlus, dispMin, hshift, classMin,
    equal_zero_arrival_step μ t pr (primaryField ω) _ hi, equal_zero_continuation μ t pr
      (primaryField ω) (show 1 ≤ i + 1 by omega) him]
  refine iInf_congr fun y => ?_
  let z := y - labelShift μ t 0 d pr (primaryField ω) i b y
  let A := min (arrival μ t 0 pr .A (primaryField ω) i y)
      (arrival μ t 0 pr .B (primaryField ω) i y + (b : EReal))
  have hA : A ≠ ⊥ := by
    apply ne_of_gt
    apply lt_min
    · exact bot_lt_iff_ne_bot.mpr (options_arrival_ne_bot μ t 0 pr .A (primaryField ω) i y)
    · exact bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr
        ⟨options_arrival_ne_bot μ t 0 pr .B (primaryField ω) i y, EReal.coe_ne_bot b⟩)
  simp only [equal_zero_kernel μ t (by omega : (1 : ℤ) ≤ i)]
  change (⨅ w : ℤ, A + (if z = w then 0 else ⊤) +
      ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal)) =
    A + ((-((pr.q - deriv (slopeCost μ) t) * z) : ℝ) : EReal)
  apply le_antisymm
  · exact (iInf_le _ z).trans_eq (by rw [ite_eq_left rfl, add_zero])
  · refine le_iInf fun w => ?_
    by_cases hw : z = w
    · rw [ite_eq_left hw, add_zero, hw]
    · rw [ite_eq_right hw, EReal.add_top_of_ne_bot hA, EReal.top_add_coe]
      exact le_top

theorem equal_siteX_zero_of_small_width (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (hL : L < 2)
    (pr : LayerProblem) (bL : ℝ) (ω : RSample) (o : Site) (ho : 1 ≤ o.1)
    (hom : o.1 + 1 ≤ pr.m) :
    siteX μ t L d n pr bL ω o = 0 ∧ siteXabs μ t L d n pr bL ω o = 0 := by
  have hR (v : ℝ) : siteR μ t L d n pr bL ω o v = 0 := by
    rcases (show L = 0 ∨ L = 1 by omega) with rfl | rfl
    · rw [siteR]
      split
      · rw [dStar, equal_zero_vMinus μ t d n pr ω ho hom, sub_self]
      · rfl
    · rw [siteR, ite_eq_right]
      rintro ⟨⟨z, _, _, hstrict, _⟩, _⟩
      obtain ⟨y, hy⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ
        (pr.grp .A ∪ pr.grp .B)
      have ha : y ∉ pr.grp .A := fun ha => hy.2 (Finset.mem_union.mpr (Or.inl ha))
      have hb : y ∉ pr.grp .B := fun hb => hy.2 (Finset.mem_union.mpr (Or.inr hb))
      exact hstrict y (by rw [equal_arrival_one_top μ t pr .A _ _ ha,
        equal_arrival_one_top μ t pr .B _ _ hb, EReal.top_add_coe])
  simp only [siteX, siteXabs, hR, abs_zero, intervalIntegral.integral_zero, mul_zero, and_self]

private theorem equal_zero_walkCutHeight {m : ℕ} (W : FullWalk 0 m)
    {i : ℕ} (hi : 1 ≤ i) : walkCutHeight 0 i W.walk = W.y₁ := by
  let f (e : (latticeGraph 1).Dart) := decide ((i : ℤ) ≤ layerOf 0 ⟨e.edge, e.edge_mem⟩)
  have he : W.walk.darts.findIdx f = W.walk.darts.length := by
    apply List.findIdx_eq_length_of_false
    intro e _
    exact decide_eq_false (by simp only [layerOf, Nat.cast_zero, Int.ediv_zero]; omega)
  change (W.walk.getVert (W.walk.darts.findIdx f)).2 0 = W.y₁
  rw [he, Walk.length_darts, Walk.getVert_length]
  rfl

private theorem equal_one_getVert_height {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk 1 i j p) (k : ℕ) :
    (p.getVert k).2 0 = v.2 0 := by
  induction p generalizing k with
  | nil => simp only [Walk.getVert_nil]
  | @cons u x v h p ih =>
    cases k with
    | zero => simpa only [Walk.getVert_zero] using equal_height_of_layered_one (.cons h p) hp
    | succ k =>
      exact ih ⟨fun d hd => hp.1 d (List.mem_cons_of_mem _ hd),
        (List.pairwise_cons.mp hp.2).2⟩ k

theorem equal_siteY_zero_of_small_width (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (hL : L < 2)
    (pr : LayerProblem) (ω : RSample) (o : Site) (ho : 1 ≤ o.1) :
    siteY μ t L d pr ω o = 0 := by
  rw [siteY, ite_eq_right]
  rintro ⟨WA, WB, _, _, hne, heq, _⟩
  apply hne o.1 le_rfl
  rcases (show L = 0 ∨ L = 1 by omega) with rfl | rfl
  · rw [equal_zero_walkCutHeight WA ho, equal_zero_walkCutHeight WB ho]
    change walkCutHeight 0 ((↑(o.1 + 1) : ℤ)) WA.walk =
      walkCutHeight 0 ((↑(o.1 + 1) : ℤ)) WB.walk at heq
    simpa only [equal_zero_walkCutHeight WA (show 1 ≤ o.1 + 1 by omega),
      equal_zero_walkCutHeight WB (show 1 ≤ o.1 + 1 by omega)] using heq
  · simp only [walkCutHeight, equal_one_getVert_height _ WA.layered,
      equal_one_getVert_height _ WB.layered] at heq ⊢
    exact heq

end FPPCurvature
