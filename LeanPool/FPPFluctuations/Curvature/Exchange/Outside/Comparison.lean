/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import Mathlib.Tactic.Linarith

/-! Priced comparisons for replacing an outside portion of an approaching walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- An option with a finite upper bound starts in the class under consideration. -/
theorem outside_option_start_mem {L d : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω aux : Config 1) {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ)
    {M : EReal} (hM : M ≠ ⊤) (h : optionValue μ t L d pr J ω aux W ≤ M) :
    W.y₀ ∈ pr.grp J := by
  by_contra hm
  simp only [optionValue, arrival, ite_eq_right hm, EReal.top_add_coe] at h
  exact hM (top_unique h)

/-- The selected prefix expressed through a layered split at its transition cut. -/
theorem outside_witPrefix_append {L : ℕ} {pr : LayerProblem} {c : ℤ}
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

/-- A witness's decomposed real value is the sum of its priced prefix and suffix. -/
theorem outside_realValue_eq {L : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (W : FullWalk L pr.m) (c : ℤ) :
    sepRealValue μ t pr J ω W = witPrefix μ t L pr J ω W c + witSuffix μ t L pr ω W c := by
  have h := sep_kernelCost_append μ t ω
    (W.walk.take (cutIndex L c W.walk)) (W.walk.drop (cutIndex L c W.walk))
  rw [Walk.append_take_drop_eq] at h
  unfold sepRealValue witPrefix witSuffix
  linarith only [h]

private theorem outside_passTestWalk {L d ρ : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (o : Site) (z : RSample) (j : Fin 2) (V : FullWalk L pr.m) {D₁ D₀ ξ : ℝ}
    (hξ : ξ ≤ 1) (hD : D₁ ≤ D₀) (hr : 0 < (ρ : ℝ) * L) (hW : 0 < scaleW μ (ρ * L) t)
    (hcenter : CenterBound μ t L d pr o (ρ * L) D₁ z)
    (hvisit : |scaledU (siteVertex L d o) (ρ * L) (cutPoint L o.1 V.walk)| ≤ 1 / 16 ∧
      |scaledY μ t (siteVertex L d o) (ρ * L) (cutPoint L o.1 V.walk)| ≤ 1)
    (hprice : pricedCost μ t L 0 pr.m (problemInitPrice μ t pr j) (problemFinalPrice μ t pr j)
      (primaryField z) V.walk = fullValue μ t L pr (problemCls j) (primaryField z) V)
    (hmin : layeredValue μ t L 0 pr.m (problemInitPrice μ t pr j) (problemFinalPrice μ t pr j)
      (primaryField z) = levelMin μ t L pr (problemCls j) (primaryField z))
    (hstart : V.y₀ ∈ pr.grp (problemCls j)) (hQ : 0 ≤ scaleR μ (ρ * L) t)
    (hslack : fullValue μ t L pr (problemCls j) (primaryField z) V ≤
      levelMin μ t L pr (problemCls j) (primaryField z) + (↑(ξ * scaleR μ (ρ * L) t) : EReal)) :
    IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr j) (problemFinalPrice μ t pr j)
      ξ D₀ 4 ρ (siteVertex L d o) (primaryField z) V.walk := by
  have hcost : fullValue μ t L pr (problemCls j) (primaryField z) V ≤
      levelMin μ t L pr (problemCls j) (primaryField z) + (scaleR μ (ρ * L) t : EReal) := by
    refine hslack.trans (add_le_add_right ?_ _)
    exact EReal.coe_le_coe_iff.mpr (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ hQ)
  have hc := (hcenter (problemCls j) V hcost ⟨o.1, hvisit⟩).1
  refine ⟨V.layered, ?_, ?_, by rwa [hprice, hmin], ?_⟩
  · rw [hprice, sep_fullValue_coe _ _ _ _ _ _ hstart]
    exact EReal.coe_ne_top _
  · rw [hprice, sep_fullValue_coe _ _ _ _ _ _ hstart]
    exact EReal.coe_ne_bot _
  · intro v hv htime
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hu : |scaledU (siteVertex L d o) (ρ * L) (V.walk.getVert n)| ≤ 8 := by
      rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      norm_num at htime
      simpa only [Int.cast_sub] using htime
    have hy := (hc n hn hu).trans hD
    rw [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at hy
    exact hy

/-- A competitor following the other approaching witness on the test interval exceeds the
shared-edge test's slack. -/
theorem outside_gap_of_disjoint {L d ρ : ℕ} (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (o : Site) (z : RSample) (j : Fin 2) (V W : FullWalk L pr.m) {D₁ D₀ ξ : ℝ}
    (hξ : ξ ≤ 1) (hD : D₁ ≤ D₀) (hr : 0 < (ρ : ℝ) * L) (hW : 0 < scaleW μ (ρ * L) t)
    (hQ : 0 ≤ scaleR μ (ρ * L) t)
    (hcenter : CenterBound μ t L d pr o (ρ * L) D₁ z)
    (hvisit : ∀ U ∈ ({V, W} : Set (FullWalk L pr.m)),
      |scaledU (siteVertex L d o) (ρ * L) (cutPoint L o.1 U.walk)| ≤ 1 / 16 ∧
      |scaledY μ t (siteVertex L d o) (ρ * L) (cutPoint L o.1 U.walk)| ≤ 1)
    (hprice : ∀ U : FullWalk L pr.m,
      pricedCost μ t L 0 pr.m (problemInitPrice μ t pr j) (problemFinalPrice μ t pr j)
        (primaryField z) U.walk = fullValue μ t L pr (problemCls j) (primaryField z) U)
    (hmin : layeredValue μ t L 0 pr.m (problemInitPrice μ t pr j) (problemFinalPrice μ t pr j)
      (primaryField z) = levelMin μ t L pr (problemCls j) (primaryField z))
    (hstarts : V.y₀ ∈ pr.grp (problemCls j) ∧ W.y₀ ∈ pr.grp (problemCls j))
    (hslack : fullValue μ t L pr (problemCls j) (primaryField z) W ≤
      levelMin μ t L pr (problemCls j) (primaryField z) + (↑(ξ * scaleR μ (ρ * L) t) : EReal))
    (htest : RadiusSharesEdges μ t L 0 pr.m (problemInitPrice μ t pr)
      (problemFinalPrice μ t pr) ξ D₀ (1 / 16) 4 ρ (siteVertex L d o) (primaryField z))
    {a b : ℤ}
    (ha : ((siteVertex L d o).1 : ℝ) - 4 * (ρ * L) ≤ ((a * L : ℤ) : ℝ))
    (hb : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d o).1 : ℝ) + 4 * (ρ * L))
    (hlab : (1 / 16 : ℝ) * (ρ * L) ≤ (((b - a) * L : ℤ) : ℝ))
    (hdisj : ∀ x ∈ walkEdgeSet V.walk, x ∈ walkEdgeSet W.walk →
      a ≤ layerOf L x → layerOf L x < b → False) :
    levelMin μ t L pr (problemCls j) (primaryField z) + (↑(ξ * scaleR μ (ρ * L) t) : EReal) <
      fullValue μ t L pr (problemCls j) (primaryField z) V := by
  by_contra! h
  have hV := outside_passTestWalk μ t pr o z j V hξ hD hr hW hcenter
    (hvisit V (Set.mem_insert _ _)) (hprice V) hmin hstarts.1 hQ h
  have hW' := outside_passTestWalk μ t pr o z j W hξ hD hr hW hcenter
    (hvisit W (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (hprice W) hmin hstarts.2 hQ hslack
  obtain ⟨x, hola, hWmem, hlo, hhi⟩ :=
    htest j V.y₀ V.y₁ W.y₀ W.y₁ V.walk W.walk hV hW' a b ha hb hlab
  exact hdisj x hola hWmem hlo hhi

/-- A prefix ending on a witness at a cut extends to a competitor with the same later walk. -/
theorem outside_extend_prefix {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) {c : ℤ}
    (hc : 0 ≤ c) (hcm : c ≤ pr.m) {y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L c (walkCutHeight L c W.walk)))
    (hp : IsLayeredWalk L 0 c p) :
    ∃ V : FullWalk L pr.m, V.y₀ = y ∧
      (∀ j : ℤ, c ≤ j → cutPoint L j V.walk = cutPoint L j W.walk) ∧
      (∀ x ∈ walkEdgeSet V.walk, c ≤ layerOf L x → x ∈ walkEdgeSet W.walk) ∧
      sepRealValue μ t pr J ω V = pr.price J y + (pr.q - deriv (slopeCost μ) t) * y +
        kernelCost μ t ω p + witSuffix μ t L pr ω W c := by
  obtain ⟨p₀, q, hw, hp₀, hq⟩ :=
    exists_append_walkCutHeight hL hc hcm W.walk W.layered
  let V : FullWalk L pr.m := ⟨y, W.y₁, p.append q, hp.append hc hcm hq⟩
  refine ⟨V, rfl, ?_, ?_, ?_⟩
  · intro j hj
    conv_rhs => rw [hw]
    exact (sep_cutPoint_append_suffix p q hp hj).trans
      (sep_cutPoint_append_suffix p₀ q hp₀ hj).symm
  · intro x hx hxc
    change x.val ∈ V.walk.edges at hx
    change x.val ∈ W.walk.edges
    rw [Walk.edges_eq_map_darts, List.mem_map] at hx ⊢
    obtain ⟨d, hd, he⟩ := hx
    change d ∈ (p.append q).darts at hd
    rw [Walk.darts_append, List.mem_append] at hd
    have hex : (⟨d.edge, d.edge_mem⟩ : Edge 1) = x := Subtype.ext he
    have hqmem : d ∈ q.darts := by
      refine hd.resolve_left fun h => ?_
      exact (not_le_of_gt (hp.1 _ h).2.2) (hex.symm ▸ hxc)
    exact ⟨d, by rw [hw, Walk.darts_append, List.mem_append]; exact Or.inr hqmem, he⟩
  · rw [sep_witSuffix_append μ t ω W p₀ q hp₀ hq hw]
    simp only [sepRealValue, V, sep_kernelCost_append]
    ring

/-- A suffix starting on a witness at a cut extends to a full walk of that witness's class. -/
theorem outside_extend_suffix {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) {c : ℤ}
    (hc : 0 ≤ c) (hcm : c ≤ pr.m) {y : ℤ}
    (q : (latticeGraph 1).Walk (cutSite L c (walkCutHeight L c W.walk)) (cutSite L pr.m y))
    (hq : IsLayeredWalk L c pr.m q) :
    ∃ V : FullWalk L pr.m, V.y₀ = W.y₀ ∧
      sepRealValue μ t pr J ω V = witPrefix μ t L pr J ω W c + kernelCost μ t ω q -
        (pr.q - deriv (slopeCost μ) t) * y := by
  obtain ⟨p, q₀, hw, hp, hq₀⟩ :=
    exists_append_walkCutHeight hL hc hcm W.walk W.layered
  let V : FullWalk L pr.m := ⟨W.y₀, y, p.append q, hp.append hc hcm hq⟩
  refine ⟨V, rfl, ?_⟩
  rw [outside_witPrefix_append μ t J ω W p q₀ hp hq₀ hw]
  simp only [sepRealValue, V, sep_kernelCost_append]
  ring

/-- Cut-minimum continuity replaces a layered walk with nearby transverse endpoints. -/
theorem outside_walk_of_near_cut_minima {L : ℕ} (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {i j y w y' w' : ℤ} {S S' E δ : ℝ} (hδ : 0 < δ)
    (hS : cutReduced μ t L ω i j y w = (S : EReal))
    (hS' : cutReduced μ t L ω i j y' w' = (S' : EReal)) (hchange : |S' - S| ≤ E)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hp : IsLayeredWalk L i j p)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    ∃ q : (latticeGraph 1).Walk (cutSite L i y') (cutSite L j w'), IsLayeredWalk L i j q ∧
      kernelCost μ t ω q ≤ kernelCost μ t ω p + (E + δ) := by
  have hmin := compact_cutReduced_le_walk μ t ω p hp
  rw [hS, EReal.coe_le_coe_iff, ← sep_kernelCost_eq_reducedCost μ t ω p htangent] at hmin
  obtain ⟨q, hq, hcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS' hδ
  rw [← sep_kernelCost_eq_reducedCost μ t ω q htangent] at hcost
  exact ⟨q, hq, by linarith only [hmin, (abs_le.mp hchange).2, hcost]⟩

end FPPCurvature
