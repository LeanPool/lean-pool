/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Prices
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

/-! Cutting restored layered walks at the larger cylinder faces. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Split at an intermediate cut even when an endpoint lies inside a layer. -/
theorem project_layered_transition_split {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ}
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hπ : IsLayeredWalk L i j π)
    (hu : u.1 ≤ k * L) (hv : k * L ≤ v.1) :
    ∃ (x : Vertex 1) (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v),
      x.1 = k * L ∧ π = p.append q ∧ IsLayeredWalk L i k p ∧ IsLayeredWalk L k j q := by
  have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  induction π with
  | nil =>
    exact ⟨_, .nil, .nil, hu.antisymm hv, rfl, by simp [IsLayeredWalk], by simp [IsLayeredWalk]⟩
  | @cons u z v h π ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, z), h⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have hd : d ∈ (π.cons h).darts := List.mem_cons_self
    have hstrip := (inLayer_iff_mem_stripEdgeSet hL l ⟨d.edge, d.edge_mem⟩).mp
      ⟨(hπ.1 d hd).1, rfl⟩
    have hpair := hπ.2
    rw [Walk.darts_cons, List.map_cons, List.pairwise_cons] at hpair
    by_cases hkl : k ≤ l
    · have hleft := (hstrip.1 u (Sym2.mem_mk_left u z)).1
      refine ⟨u, .nil, π.cons h, hu.antisymm ?_, rfl, by simp [IsLayeredWalk], ⟨?_, hπ.2⟩⟩
      · exact (mul_le_mul_of_nonneg_right hkl hL₀).trans hleft
      · intro e he
        obtain ⟨hn, _, hj⟩ := hπ.1 e he
        refine ⟨hn, ?_, hj⟩
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hkl
        · exact hkl.trans (hpair.1 _ (List.mem_map_of_mem he))
    · have htail : IsLayeredWalk L i j π :=
        ⟨fun e he => hπ.1 e (List.mem_cons_of_mem _ he), hpair.2⟩
      have hright := (hstrip.1 z (Sym2.mem_mk_right u z)).2
      have hz := hright.trans (mul_le_mul_of_nonneg_right (show l + 1 ≤ k by omega) hL₀)
      obtain ⟨x, p, q, hx, hpq, hp, hq⟩ := ih htail hz hv
      refine ⟨x, p.cons h, q, hx, congrArg (Walk.cons h) hpq, ⟨?_, ?_⟩, hq⟩
      · intro e he
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨(hπ.1 d hd).1, (hπ.1 d hd).2.1, lt_of_not_ge hkl⟩
        · exact hp.1 e he
      · rw [Walk.darts_cons, List.map_cons, List.pairwise_cons]
        refine ⟨fun l' hl' => ?_, hp.2⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl'
        have hmem : e ∈ π.darts := by
          rw [hpq, Walk.darts_append]
          exact List.mem_append_left _ he
        exact hpair.1 _ (List.mem_map_of_mem hmem)

theorem project_cutHeight_append_left {L : ℕ} {a b k : ℤ} {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hq : IsLayeredWalk L a b q) (hk : k ≤ a) :
    walkCutHeight L k (p.append q) = walkCutHeight L k p := by
  let f (d : (latticeGraph 1).Dart) := decide (k ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have he : q.darts.findIdx f = 0 := by
    cases q with
    | nil => rfl
    | cons h q =>
      have hd := (hq.1 ⟨(_, _), h⟩ List.mem_cons_self).2.1
      rw [Walk.darts_cons, List.findIdx_cons]
      exact ite_eq_left (decide_eq_true (hk.trans hd))
  change ((p.append q).getVert ((p.append q).darts.findIdx f)).2 0 =
    (p.getVert (p.darts.findIdx f)).2 0
  have hn : p.darts.findIdx f ≤ p.length := by simpa only [Walk.length_darts] using
    (List.findIdx_le_length (xs := p.darts) (p := f))
  rw [Walk.darts_append, List.findIdx_append, he, zero_add]
  have hidx : (if p.darts.findIdx f < p.darts.length then p.darts.findIdx f else p.darts.length) =
      p.darts.findIdx f := by
    have := List.findIdx_le_length (xs := p.darts) (p := f)
    split <;> omega
  rw [hidx, Walk.getVert_append', ite_eq_left hn]

theorem project_cutHeight_append_right {L : ℕ} {a b k : ℤ} {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L a b p) (hbk : b ≤ k) :
    walkCutHeight L k (p.append q) = walkCutHeight L k q := by
  let f (d : (latticeGraph 1).Dart) := decide (k ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have he : p.darts.findIdx f = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd =>
      decide_eq_false (not_le_of_gt ((hp.1 d hd).2.2.trans_le hbk))
  change ((p.append q).getVert ((p.append q).darts.findIdx f)).2 0 =
    (q.getVert (q.darts.findIdx f)).2 0
  rw [Walk.darts_append, List.findIdx_append, he]
  simp only [lt_irrefl, ite_false, Walk.length_darts, Walk.getVert_append,
    not_lt_of_ge (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem project_walkEdgeSet_layer_bounds {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p) {e : Edge 1}
    (he : e ∈ walkEdgeSet p) : a ≤ layerOf L e ∧ layerOf L e < b :=
  let hr := approach_walkEdgeSet_subset_regionEdges (R := Set.univ)
    ⟨hp, fun _ _ => mem_univ _⟩ he
  ⟨hr.2.1, hr.2.2.1⟩

theorem project_cost_eq_outside_layers (μ : PtNorm 1) (t : ℝ) {L : ℕ} {a b c d : ℤ}
    (R : Set (Vertex 1)) (ω ξ : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsLayeredWalk L a b p) (hab : b ≤ c ∨ d ≤ a) :
    reducedCost μ t (deriv (slopeCost μ) t) (refill (regionEdges L c d R) ω ξ) p =
      reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  apply renew_cost_eq_of_avoids
  intro e he hm
  obtain ⟨_, hl, hh, _⟩ := hm
  obtain ⟨_, hp₀, hp₁⟩ := hp.1 e he
  rcases hab with hab | hab <;> omega

/-- Every subwalk supported between the controlled columns inherits the cost bound. -/
theorem project_controlled_subwalk_cost {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {c₀ c₁ : ℤ} {z : Vertex 1} {W Q : ℝ} {u v u' v' : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk u' v'}
    (hCtl : WalkControlled μ t ω c₀ c₁ z W Q p) (hq : q.IsSubwalk p)
    (hcol : ∀ w ∈ q.support, c₀ ≤ w.1 ∧ w.1 ≤ c₁) :
    |reducedCost μ t (deriv (slopeCost μ) t) ω q| ≤ Q := by
  obtain ⟨l, r, h⟩ := hq
  exact hCtl.2 _ _ l q r (h.trans (Walk.append_assoc ..).symm) hcol

/-- Restrict the controlled columns and increase the allowed offset. -/
theorem project_walkControlled_mono {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {a b c d : ℤ} {z : Vertex 1} {W W' Q : ℝ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : WalkControlled μ t ω a b z W Q p)
    (ha : a ≤ c) (hb : d ≤ b) (hW : W ≤ W') :
    WalkControlled μ t ω c d z W' Q p :=
  ⟨fun z hz h₀ h₁ => (hp.1 z hz (ha.trans h₀) (h₁.trans hb)).trans hW,
    fun u v l m r h hcol => hp.2 u v l m r h fun z hz =>
      ⟨ha.trans (hcol z hz).1, (hcol z hz).2.trans hb⟩⟩

/-- Cut a walk between two faces, keeping its oriented middle subwalk. -/
theorem project_clip_layers {L : ℕ} (hL : 1 ≤ L) {i j c d a b : ℤ}
    (hic : i ≤ c) (hcd : c ≤ d) (hdj : d ≤ j)
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b)) (hp : IsLayeredWalk L i j p) :
    ∃ (x y : ℤ) (l : (latticeGraph 1).Walk (cutSite L i a) (cutSite L c x))
      (m : (latticeGraph 1).Walk (cutSite L c x) (cutSite L d y))
      (r : (latticeGraph 1).Walk (cutSite L d y) (cutSite L j b)),
      p = l.append (m.append r) ∧ IsLayeredWalk L i c l ∧
        IsLayeredWalk L c d m ∧ IsLayeredWalk L d j r := by
  obtain ⟨l, v, hpq, hl, hv⟩ := exists_append_walkCutHeight hL hic (hcd.trans hdj) p hp
  obtain ⟨m, r, hvr, hm, hr⟩ := exists_append_walkCutHeight hL hcd hdj v hv
  exact ⟨_, _, l, m, r, hpq.trans (congrArg (l.append) hvr), hl, hm, hr⟩

private theorem project_split_arbitrary_ends {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ}
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hπ : IsLayeredWalk L i j π)
    (hu : u.1 ≤ k * L) (hv : k * L ≤ v.1) :
    ∃ (y : ℤ) (p : (latticeGraph 1).Walk u (cutSite L k y))
      (q : (latticeGraph 1).Walk (cutSite L k y) v),
      π = p.append q ∧ IsLayeredWalk L i k p ∧ IsLayeredWalk L k j q := by
  obtain ⟨z, p, q, hz, he, hp, hq⟩ := project_layered_transition_split hL π hπ hu hv
  have heq : cutSite L k (z.2 0) = z := by
    refine Prod.ext hz.symm ?_
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    rfl
  refine ⟨z.2 0, ?_⟩
  rw [heq]
  exact ⟨p, q, he, hp, hq⟩

/-- Clip a three-piece splice at cuts lying in the first and last pieces. The middle cost
is bounded by the two old subwalk budgets plus the full connector cost. -/
theorem project_clip_splice {μ : PtNorm 1} {t : ℝ} {ω η : Config 1} {L : ℕ} (hL : 1 ≤ L)
    {i j c d b₁ a₂ b₂ a₃ a b : ℤ} {u v u₁ v₁ u₃ v₃ z : Vertex 1} {W Q₁ Q₂ Q₃ : ℝ}
    (p : (latticeGraph 1).Walk (cutSite L i a) u)
    (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v (cutSite L j b))
    {P₁ : (latticeGraph 1).Walk u₁ v₁} {P₃ : (latticeGraph 1).Walk u₃ v₃}
    (hp : IsLayeredWalk L i b₁ p) (hq : IsLayeredWalk L a₂ b₂ q)
    (hr : IsLayeredWalk L a₃ j r) (hfull : IsLayeredWalk L i j (p.append (q.append r)))
    (hic : i ≤ c) (hdj : d ≤ j) (hcd : c ≤ d) (hc₂ : c ≤ a₂) (hd₂ : b₂ ≤ d)
    (hc₃ : c ≤ a₃) (hd₁ : b₁ ≤ d) (hu : c * L ≤ u.1) (hv : v.1 ≤ d * L)
    (hP₁ : p.IsSubwalk P₁) (hP₃ : r.IsSubwalk P₃)
    (hCtl₁ : WalkControlled μ t ω (c * L) (d * L) z W Q₁ P₁)
    (hCtl₃ : WalkControlled μ t ω (c * L) (d * L) z W Q₃ P₃)
    (hEq₁ : ∀ {x y : Vertex 1} (s : (latticeGraph 1).Walk x y), s.IsSubwalk p →
      reducedCost μ t (deriv (slopeCost μ) t) η s = reducedCost μ t (deriv (slopeCost μ) t) ω s)
    (hEq₃ : ∀ {x y : Vertex 1} (s : (latticeGraph 1).Walk x y), s.IsSubwalk r →
      reducedCost μ t (deriv (slopeCost μ) t) η s = reducedCost μ t (deriv (slopeCost μ) t) ω s)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) η q ≤ Q₂)
    (hwidth : ∀ w ∈ q.support, |lineOffset t 0 (w - z)| ≤ W) :
    ∃ (x y : ℤ) (l : (latticeGraph 1).Walk (cutSite L i a) (cutSite L c x))
      (m : (latticeGraph 1).Walk (cutSite L c x) (cutSite L d y))
      (s : (latticeGraph 1).Walk (cutSite L d y) (cutSite L j b)),
      p.append (q.append r) = l.append (m.append s) ∧ IsLayeredWalk L i c l ∧
      IsLayeredWalk L c d m ∧ IsLayeredWalk L d j s ∧
      (∀ w ∈ m.support, |lineOffset t 0 (w - z)| ≤ W) ∧
      reducedCost μ t (deriv (slopeCost μ) t) η m ≤ Q₁ + Q₂ + Q₃ := by
  have hL₀ := Int.natCast_nonneg L
  obtain ⟨x, l, p', hpEq, hl, hp'⟩ := project_split_arbitrary_ends hL p hp
    (mul_le_mul_of_nonneg_right hic hL₀) hu
  obtain ⟨y, r', s, hrEq, hr', hs⟩ := project_split_arbitrary_ends hL r hr hv
    (mul_le_mul_of_nonneg_right hdj hL₀)
  let m := p'.append (q.append r')
  have heq : p.append (q.append r) = l.append (m.append s) := by
    simp only [hpEq, hrEq, m, Walk.append_assoc]
  have hsub₁ : p'.IsSubwalk p := ⟨l, .nil, by simpa only [Walk.append_nil] using hpEq⟩
  have hsub₃ : r'.IsSubwalk r := ⟨.nil, s, by simpa only [Walk.nil_append] using hrEq⟩
  have hm : IsLayeredWalk L c d m := by
    have hh := approach_layered_sublist (heq ▸ hfull)
      (show m.darts.Sublist (l.append (m.append s)).darts by
        simp only [Walk.darts_append]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    refine ⟨?_, hh.2⟩
    intro e he
    simp only [m, Walk.darts_append, List.mem_append] at he
    rcases he with he | he | he
    · exact (hp'.mono le_rfl hd₁).1 e he
    · exact (hq.mono hc₂ hd₂).1 e he
    · exact (hr'.mono hc₃ le_rfl).1 e he
  have hCols := renew_support_columns hL m hm
    ⟨le_rfl, mul_le_mul_of_nonneg_right hcd hL₀⟩
  have hb₁ := project_controlled_subwalk_cost hCtl₁ (hsub₁.trans hP₁) (fun w hw =>
    hCols w (Walk.support_subset_support_append_left _ _ hw))
  have hb₃ := project_controlled_subwalk_cost hCtl₃ (hsub₃.trans hP₃) (fun w hw =>
    hCols w (Walk.support_subset_support_append_right _ _ (Walk.support_subset_support_append_right
    _ _ hw)))
  refine ⟨x, y, l, m, s, heq, hl, hm, hs, ?_, ?_⟩
  · intro w hw
    obtain ⟨hw₀, hw₁⟩ := hCols w hw
    simp only [m, Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw | hw
    · exact hCtl₁.1 w ((hsub₁.trans hP₁).support_subset hw) hw₀ hw₁
    · exact hwidth w hw
    · exact hCtl₃.1 w ((hsub₃.trans hP₃).support_subset hw) hw₀ hw₁
  · calc
      _ = reducedCost μ t (deriv (slopeCost μ) t) ω p' +
          (reducedCost μ t (deriv (slopeCost μ) t) η q +
            reducedCost μ t (deriv (slopeCost μ) t) ω r') := by
        rw [show m = p'.append (q.append r') from rfl, reducedCost_append, reducedCost_append,
          hEq₁ p' hsub₁, hEq₃ r' hsub₃]
      _ ≤ Q₁ + Q₂ + Q₃ := by
        linarith only [(abs_le.mp hb₁).2, hcost, (abs_le.mp hb₃).2]

theorem project_clipped_height {L : ℕ} {i j c d a b x y k : ℤ}
    (l : (latticeGraph 1).Walk (cutSite L i a) (cutSite L c x))
    (m : (latticeGraph 1).Walk (cutSite L c x) (cutSite L d y))
    (s : (latticeGraph 1).Walk (cutSite L d y) (cutSite L j b))
    (hl : IsLayeredWalk L i c l) (hs : IsLayeredWalk L d j s) (hc : c ≤ k) (hd : k ≤ d) :
    walkCutHeight L k (l.append (m.append s)) = walkCutHeight L k m := by
  rw [project_cutHeight_append_right l _ hl hc, project_cutHeight_append_left m s hs hd]

section

variable {μ : PtNorm 1} {t : ℝ} {L ρ T : ℕ} {κ y i₀ i₁ : ℤ}
  {D σ M₀ : ℝ} {f g : ℤ → EReal} {ω : Config 1}

local notation "lo" => (κ - T * ρ : ℤ)
local notation "hi" => (κ + T * ρ : ℤ)
local notation "V" => layeredValue μ t L i₀ i₁ f g ω
local notation "rc" => reducedCost μ t (deriv (slopeCost μ) t) ω

/-- The middle part of a near-minimizing full walk passes the priced middle test when its
range and unpriced cost satisfy the test bounds. -/
theorem project_middleTest_of_full (hL : 2 ≤ L) (h₀ : i₀ < lo) (h₁ : hi < i₁) (horder : lo ≤ hi)
    (hV : V ≠ ⊤ ∧ V ≠ ⊥) {a b u v : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L lo u))
    (q : (latticeGraph 1).Walk (cutSite L lo u) (cutSite L hi v))
    (r : (latticeGraph 1).Walk (cutSite L hi v) (cutSite L i₁ b))
    (hp : IsLayeredWalk L i₀ lo p) (hq : IsLayeredWalk L lo hi q) (hr : IsLayeredWalk L hi i₁ r)
    (hslack : pricedCost μ t L i₀ i₁ f g ω (p.append (q.append r)) ≤
      V + ((2 * σ * scaleR μ (ρ * L) t : ℝ) : EReal))
    (hR : ∀ z ∈ q.support, z ∈ resampleCylinder μ t L ρ T (D - 1) κ y)
    (hQ : rc q ≤ M₀ * scaleR μ (ρ * L) t) :
    IsMiddleTestWalk μ t L i₀ i₁ f g ρ T D σ M₀ κ y ω q := by
  have hArr u := (project_exterior_values_finite hL h₀ (horder.trans_lt h₁) hV u).1
  have hCon v := (project_exterior_values_finite hL (h₀.trans_le horder) h₁ hV v).2
  have hle : V ≤ crossingValue μ t L i₀ i₁ f g ρ T D κ y ω :=
    le_iInf fun u' => le_iInf fun v' => le_iInf fun q' => le_iInf fun hq' =>
      project_layeredValue_le_priced_middle h₀.le horder h₁.le q' hq'.1 (hArr u').2 (hCon v').2
  refine ⟨hq, hR, ?_, hQ⟩
  have ha := project_arrivalValue_le (μ := μ) (t := t) (f := f) (ω := ω) p hp
  have hb := project_continuationValue_le (μ := μ) (t := t) (g := g) (ω := ω) r hr
  refine le_trans (b := pricedCost μ t L i₀ i₁ f g ω (p.append (q.append r))) ?_
    (hslack.trans (add_le_add_left hle _))
  rw [pricedCost, reducedCost_append, reducedCost_append, EReal.coe_add, EReal.coe_add]
  calc
    _ ≤ (f a + (rc p : EReal) + (rc q : EReal)) + ((rc r : EReal) + g b) :=
      add_le_add (add_le_add_left ha _) hb
    _ = _ := by simp only [add_assoc]

end

end FPPCurvature
