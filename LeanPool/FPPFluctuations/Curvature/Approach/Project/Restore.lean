/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Costs
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! The two renewal splices with their constituent walks and connector bounds. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

section

variable {μ : PtNorm 1} {t : ℝ} {L ρ T : ℕ} {D Creg CD : ℝ} {κ y i₀ i₁ : ℤ}
  {f g : ℤ → EReal} {ω ξ : Config 1}

local notation "leftCut" => (κ - 2 * T * ρ : ℤ)
local notation "rightCut" => (κ + 2 * T * ρ : ℤ)
local notation "lo" => (κ - T * ρ : ℤ)
local notation "hi" => (κ + T * ρ : ℤ)
local notation "cyl" => resampleCylinder μ t L ρ T D κ y
local notation "hole" => resampleCylinderEdges μ t L ρ T D κ y
local notation "new" => refill hole ω ξ
local notation "Q" => scaleR μ (ρ * L : ℕ) t
local notation "W" => scaleW μ (ρ * L : ℕ) t
local notation "rc" => reducedCost μ t (deriv (slopeCost μ) t)
local notation "val" => layeredValue μ t L i₀ i₁ f g
local notation "pc" => pricedCost μ t L i₀ i₁ f g

private theorem project_left_cost_eq {a x : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L leftCut x))
    (hp : IsLayeredWalk L i₀ leftCut p) :
    rc new p = rc ω p := by
  apply renew_cost_eq_of_avoids
  intro d hd he
  have hh := (hp.1 d hd).2.2
  have hl := he.2.1
  have hnon := mul_nonneg (Int.natCast_nonneg T) (Int.natCast_nonneg ρ)
  change κ - (T : ℤ) * ρ ≤ _ at hl
  change _ < κ - 2 * (T : ℤ) * ρ at hh
  linarith only [hh, hl, hnon]

private theorem project_right_cost_eq {b x : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L rightCut x) (cutSite L i₁ b))
    (hp : IsLayeredWalk L rightCut i₁ p) :
    rc new p = rc ω p := by
  apply renew_cost_eq_of_avoids
  intro d hd he
  have hh := (hp.1 d hd).2.1
  have hl := he.2.2.1
  have hnon := mul_nonneg (Int.natCast_nonneg T) (Int.natCast_nonneg ρ)
  change _ < κ + (T : ℤ) * ρ at hl
  change κ + 2 * (T : ℤ) * ρ ≤ _ at hh
  linarith only [hh, hl, hnon]

variable (hL : 1 ≤ L) (hm : 0 < (T : ℤ) * ρ) (h₀ : i₀ < (κ - 2 * (T : ℤ) * ρ)) (h₁ : (κ + 2 * (T :
  ℤ) * ρ) < i₁)
  (hQ : 0 ≤ (scaleR μ (ρ * L : ℕ) t)) (hCD : 0 ≤ CD) (B : ℝ) (hB : 0 ≤ B)
  (hU : layeredValue μ t L i₀ i₁ f g ω ≠ ⊤ ∧ layeredValue μ t L i₀ i₁ f g ω ≠ ⊥)
  (hcon : CylinderConnections μ t L ρ T D Creg CD κ y ω)
  (hcon' : CylinderConnections μ t L ρ T D Creg CD κ y (refill (resampleCylinderEdges μ t L ρ T D κ
    y) ω ξ))
  {a b x x' : ℤ}
  (p₁ : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L (κ - 2 * (T : ℤ) * ρ) x))
  (p₃ : (latticeGraph 1).Walk (cutSite L (κ + 2 * (T : ℤ) * ρ) x') (cutSite L i₁ b))
  (hp₁ : IsLayeredWalk L i₀ (κ - 2 * (T : ℤ) * ρ) p₁) (hp₃ : IsLayeredWalk L (κ + 2 * (T : ℤ) * ρ)
    i₁ p₃)
  (hx : |lineOffset t 0 (cutSite L (κ - 2 * (T : ℤ) * ρ) x - cutSite L κ y)| ≤ Creg * (scaleW μ (ρ
    * L : ℕ) t))
  (hx' : |lineOffset t 0 (cutSite L (κ + 2 * (T : ℤ) * ρ) x' - cutSite L κ y)| ≤ Creg * (scaleW μ
    (ρ * L : ℕ) t))
  (hfa : f a ≠ ⊤ ∧ f a ≠ ⊥) (hgb : g b ≠ ⊤ ∧ g b ≠ ⊥)

local notation "lc" => (EReal.toReal (f a) + rc ω p₁)
local notation "yc" => (rc ω p₃ + EReal.toReal (g b))

include hm h₀ h₁ hU hcon hp₃ hx hx' hgb in
private theorem project_prefix_lower {u : Vertex 1} {l a' : ℤ}
    (hu : u ∈ cyl) (hla : lo ≤ l) (hlb : l < hi)
    (hu₀ : l * L ≤ u.1) (hu₁ : u.1 ≤ (l + 1) * L)
    (p : (latticeGraph 1).Walk (cutSite L i₀ a') u)
    (hp : IsLayeredWalk L i₀ (l + 1) p) (hfp : f a' ≠ ⊤ ∧ f a' ≠ ⊥) :
    (val ω).toReal - yc - CD * Q ≤ (f a').toReal + rc ω p := by
  obtain ⟨_, q, hq, hc, _⟩ := hcon x x' u l (by simpa only [Nat.cast_mul] using hx)
    (by simpa only [Nat.cast_mul] using hx') hu hla hlb hu₀ hu₁
  have hl₀ : i₀ ≤ l := by linarith only [h₀, hla, hm]
  have hl₁ : l < rightCut := by linarith only [hlb, hm]
  have hrw := approach_append_overlapping_layer hl₀ hl₁ hp hq
  have h := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := ω)
    ((p.append q).append p₃) (hrw.append (by omega) h₁.le hp₃)
  rw [renew_pricedCost_real _ hfp hgb, ← EReal.coe_toReal hU.1 hU.2, EReal.coe_le_coe_iff,
    reducedCost_append, reducedCost_append] at h
  rw [← Nat.cast_mul] at hc
  linarith only [h, hc]

include hm h₀ h₁ hU hcon hp₁ hx hx' hfa in
private theorem project_suffix_lower {u : Vertex 1} {l b' : ℤ}
    (hu : u ∈ cyl) (hla : lo ≤ l) (hlb : l < hi)
    (hu₀ : l * L ≤ u.1) (hu₁ : u.1 ≤ (l + 1) * L)
    (q : (latticeGraph 1).Walk u (cutSite L i₁ b'))
    (hq : IsLayeredWalk L l i₁ q) (hgq : g b' ≠ ⊤ ∧ g b' ≠ ⊥) :
    (val ω).toReal - lc - CD * Q ≤ rc ω q + (g b').toReal := by
  obtain ⟨⟨p, hp, hc, _⟩, _⟩ := hcon x x' u l (by simpa only [Nat.cast_mul] using hx)
    (by simpa only [Nat.cast_mul] using hx') hu hla hlb hu₀ hu₁
  have hl₀ : leftCut ≤ l := by linarith only [hla, hm]
  have hl₁ : l < i₁ := by linarith only [hlb, hm, h₁]
  have hrw := approach_append_overlapping_layer hl₀ hl₁ hp hq
  have h := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := ω)
    (p₁.append (p.append q)) (hp₁.append h₀.le (hl₀.trans hl₁.le) hrw)
  rw [renew_pricedCost_real _ hfa hgq, ← EReal.coe_toReal hU.1 hU.2, EReal.coe_le_coe_iff,
    reducedCost_append, reducedCost_append] at h
  rw [← Nat.cast_mul] at hc
  linarith only [h, hc]

include hU in
private theorem project_pair_finite_of_priced_ne_top {η : Config 1} {a' b' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b'))
    (hp : IsLayeredWalk L i₀ i₁ p) (htop : pc η p ≠ ⊤) :
    (f a' ≠ ⊤ ∧ f a' ≠ ⊥) ∧ (g b' ≠ ⊤ ∧ g b' ≠ ⊥) := by
  have hf := approach_price_ne_bot_left (ω := ω) (f := f) (g := g) p hp hU.2
  have hg := approach_price_ne_bot_right (ω := ω) (f := f) (g := g) p hp hU.2
  obtain ⟨hf', hg'⟩ := approach_prices_finite p hf hg htop
  exact ⟨⟨hf', hf⟩, ⟨hg', hg⟩⟩

private theorem project_transfer_slack {U V A A' : EReal} {q C C' : ℝ}
    (hU : U ≠ ⊤ ∧ U ≠ ⊥) (hV : V ≠ ⊤ ∧ V ≠ ⊥)
    (hA : A ≠ ⊥) (hval : U.toReal - V.toReal ≤ C * q)
    (hcost : A' ≤ A + ((C' * q : ℝ) : EReal)) :
    A' ≤ V + (A - U) + (((C + C') * q : ℝ) : EReal) := by
  lift U to ℝ using hU
  lift V to ℝ using hV
  simp only [EReal.toReal_coe] at hval
  by_cases hat : A = ⊤
  · rw [hat, EReal.top_sub_coe, EReal.coe_add_top, EReal.top_add_coe]
    exact le_top
  lift A to ℝ using ⟨hat, hA⟩
  apply hcost.trans
  rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith only [hval]

private theorem project_layered_split_at_dart {A u v B : Vertex 1}
    (pre : (latticeGraph 1).Walk A u) (post : (latticeGraph 1).Walk v B)
    (e : (latticeGraph 1).Adj u v) (hp : IsLayeredWalk L i₀ i₁ (pre.append (post.cons e))) :
    let l := layerOf L (⟨Dart.edge ⟨(u, v), e⟩, Dart.edge_mem _⟩ : Edge 1)
    IsLayeredWalk L i₀ (l + 1) pre ∧ IsLayeredWalk L l i₁ (post.cons e) ∧
    IsLayeredWalk L i₀ (l + 1) (pre.append (Walk.nil.cons e)) ∧ IsLayeredWalk L l i₁ post := by
  let d : (latticeGraph 1).Dart := ⟨(u, v), e⟩
  let l := layerOf L ⟨d.edge, d.edge_mem⟩
  let one := Walk.nil.cons e
  have he : d ∈ (post.cons e).darts := List.mem_cons_self
  have hp' : IsLayeredWalk L i₀ i₁ (pre.append (one.append post)) := hp
  have hleft := approach_layered_sublist hp (q := pre) (by
    rw [Walk.darts_append]; exact List.sublist_append_left _ _)
  have hright := approach_layered_sublist hp (q := post.cons e) (by
    rw [Walk.darts_append]; exact List.sublist_append_right _ _)
  have hpost := approach_layered_sublist hright (q := post) (by
    rw [Walk.darts_cons]; exact List.sublist_cons_self _ _)
  have hbefore : IsLayeredWalk L i₀ (l + 1) pre :=
    ⟨fun z hz => ⟨(hleft.1 z hz).1, (hleft.1 z hz).2.1, Int.lt_add_one_iff.mpr
      (approach_dart_layers_ordered hp hz he)⟩, hleft.2⟩
  have hafter : IsLayeredWalk L l i₁ post := by
    refine ⟨fun z hz => ⟨(hpost.1 z hz).1, ?_, (hpost.1 z hz).2.2⟩, hpost.2⟩
    rw [Walk.append_assoc] at hp'
    exact approach_dart_layers_ordered hp' (by
      rw [Walk.darts_append]; exact List.mem_append_right _ List.mem_cons_self) hz
  have hd := hright.1 d he
  have hone : IsLayeredWalk L l (l + 1) one := by
    refine ⟨fun z hz => ?_, by simp only [one, Walk.darts_cons, Walk.darts_nil, List.map_cons,
      List.map_nil, List.pairwise_singleton]⟩
    have hz' : z = d := by simpa only [one, Walk.darts_cons, Walk.darts_nil,
      List.mem_singleton] using hz
    subst z
    exact ⟨hd.1, le_rfl, lt_add_one l⟩
  have hpreone := approach_append_overlapping_layer hd.2.1 (lt_add_one l) hbefore hone
  have honepost := approach_append_overlapping_layer (le_refl l) hd.2.2 hone hafter
  exact ⟨hbefore, honepost, hpreone, hafter⟩

include hL hm h₀ h₁ hQ hCD hB hU hcon hcon' hp₁ hp₃ hx hx' hfa hgb in
/-- The first resampled edge determines a splice that keeps the old prefix and then takes
a controlled connector to the right collar, followed by the encounter witness. -/
theorem project_restore_left
    (hext : lc + yc - (val ω).toReal ≤ B * Q)
    (hV : val new ≠ ⊤ ∧ val new ≠ ⊥)
    (Cval : ℝ) (hval : (val ω).toReal - (val new).toReal ≤ Cval * Q)
    {a' b' : ℤ} (π : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b'))
    (hπ : IsLayeredWalk L i₀ i₁ π) (hfinite : pc ω π ≠ ⊤) :
    ((∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ hole) ∧
      pc new π ≤ val new + (pc ω π - val ω) +
        (((Cval + (B + 2 * CD)) * Q : ℝ) : EReal)) ∨
    ∃ (l : ℤ) (u : Vertex 1) (pre : (latticeGraph 1).Walk (cutSite L i₀ a') u)
      (post : (latticeGraph 1).Walk u (cutSite L i₁ b'))
      (s : (latticeGraph 1).Walk u (cutSite L rightCut x')),
      π = pre.append post ∧ lo ≤ l ∧ l < hi ∧ l * L ≤ u.1 ∧
      IsLayeredWalk L i₀ (l + 1) pre ∧ IsLayeredWalk L l i₁ post ∧
      IsLayeredWalk L l rightCut s ∧
      (∀ d ∈ pre.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ hole) ∧
      rc new s ≤ CD * Q ∧
      (∀ w ∈ s.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ CD * W) ∧
      IsLayeredWalk L i₀ i₁ (pre.append (s.append p₃)) ∧
      pc new (pre.append (s.append p₃)) ≤ val new + (pc ω π - val ω) +
        (((Cval + (B + 2 * CD)) * Q : ℝ) : EReal) := by
  have hA : pc ω π ≠ ⊥ := fun h =>
    hU.2 (le_bot_iff.mp (h ▸ approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g)
      (ω := ω) π hπ))
  by_cases h : ∃ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole
  · obtain ⟨u, w, e, pre, post, hπeq, he, hpre⟩ :=
      approach_split_first_dart π (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole) h
    let d : (latticeGraph 1).Dart := ⟨(u, w), e⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have huE : u ∈ d.edge := Sym2.mem_mk_left _ _
    have hu : u ∈ cyl := he.2.2.2 _ huE
    have hl : lo ≤ l := he.2.1
    have hl' : l < hi := he.2.2.1
    obtain ⟨hu₀, hu₁⟩ := approach_dart_endpoints hL d he.1 huE
    have hπ' : IsLayeredWalk L i₀ i₁ (pre.append (post.cons e)) := hπeq ▸ hπ
    obtain ⟨hp', hpost, _, _⟩ := project_layered_split_at_dart pre post e hπ'
    obtain ⟨_, s, hs, hsC, hsW⟩ := hcon' x x' u l (by simpa only [Nat.cast_mul] using hx)
      (by simpa only [Nat.cast_mul] using hx') hu hl hl' hu₀ hu₁
    have hsNew := approach_append_overlapping_layer
      (show i₀ ≤ l by linarith only [h₀, hm, hl])
      (show l < rightCut by linarith only [hl', hm]) hp' hs
    have hwalk : IsLayeredWalk L i₀ i₁ (pre.append (s.append p₃)) := by
      rw [Walk.append_assoc]
      exact hsNew.append (by linarith only [h₀, hm]) h₁.le hp₃
    rw [← Nat.cast_mul] at hsC
    refine Or.inr ⟨l, u, pre, post.cons e, s, hπeq, hl, hl', hu₀, hp', hpost, hs, hpre, hsC,
      by simpa only [Nat.cast_mul] using hsW, hwalk, project_transfer_slack hU hV hA hval ?_⟩
    obtain ⟨hf, hg⟩ := project_pair_finite_of_priced_ne_top hU _ hπ hfinite
    have hbnd := project_suffix_lower hm h₀ h₁ hU hcon p₁ hp₁ hx hx' hfa
      hu hl hl' hu₀ hu₁ (post.cons e) hpost hg
    have hsame : rc new pre = rc ω pre := renew_cost_eq_of_avoids μ t ω ξ _ hpre
    rw [renew_pricedCost_real _ hf hgb, renew_pricedCost_real _ hf hg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hπeq, reducedCost_append, reducedCost_append,
      reducedCost_append, hsame, project_right_cost_eq p₃ hp₃]
    nlinarith only [hext, hbnd, hsC]
  · have hpre : ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ hole := fun d hd he => h ⟨d, hd,
  he⟩
    have hs := renew_cost_eq_of_avoids μ t ω ξ π hpre
    refine Or.inl ⟨hpre, project_transfer_slack hU hV hA hval ?_⟩
    unfold pricedCost
    rw [hs]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity : 0 ≤ (B + 2 * CD) * Q))

include hL hm h₀ h₁ hQ hCD hB hU hcon hcon' hp₁ hp₃ hx hx' hfa hgb in
/-- The last resampled edge determines a splice that takes the encounter witness to the left
collar, then uses a controlled connector followed by the old suffix. -/
theorem project_restore_right
    (hext : lc + yc - (val ω).toReal ≤ B * Q)
    (hV : val new ≠ ⊤ ∧ val new ≠ ⊥)
    (Cval : ℝ) (hval : (val ω).toReal - (val new).toReal ≤ Cval * Q)
    {a' b' : ℤ} (π : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b'))
    (hπ : IsLayeredWalk L i₀ i₁ π) (hfinite : pc ω π ≠ ⊤) :
    ((∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ hole) ∧
      pc new π ≤ val new + (pc ω π - val ω) +
        (((Cval + (B + 2 * CD)) * Q : ℝ) : EReal)) ∨
    ∃ (l : ℤ) (u : Vertex 1) (pre : (latticeGraph 1).Walk (cutSite L i₀ a') u)
      (post : (latticeGraph 1).Walk u (cutSite L i₁ b'))
      (s : (latticeGraph 1).Walk (cutSite L leftCut x) u),
      π = pre.append post ∧ lo ≤ l ∧ l < hi ∧ u.1 ≤ (l + 1) * L ∧
      IsLayeredWalk L i₀ (l + 1) pre ∧ IsLayeredWalk L l i₁ post ∧
      IsLayeredWalk L leftCut (l + 1) s ∧
      (∀ d ∈ post.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ hole) ∧
      rc new s ≤ CD * Q ∧
      (∀ w ∈ s.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ CD * W) ∧
      IsLayeredWalk L i₀ i₁ (p₁.append (s.append post)) ∧
      pc new (p₁.append (s.append post)) ≤ val new + (pc ω π - val ω) +
        (((Cval + (B + 2 * CD)) * Q : ℝ) : EReal) := by
  have hA : pc ω π ≠ ⊥ := fun h =>
    hU.2 (le_bot_iff.mp (h ▸ approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g)
      (ω := ω) π hπ))
  by_cases h : ∃ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole
  · obtain ⟨u, w, e, pre, post, hπeq, he, hpost'⟩ :=
      approach_split_last_dart π (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole) h
    let d : (latticeGraph 1).Dart := ⟨(u, w), e⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have hwE : w ∈ d.edge := Sym2.mem_mk_right _ _
    have hw : w ∈ cyl := he.2.2.2 _ hwE
    have hl : lo ≤ l := he.2.1
    have hl' : l < hi := he.2.2.1
    obtain ⟨hw₀, hw₁⟩ := approach_dart_endpoints hL d he.1 hwE
    have hπ' : IsLayeredWalk L i₀ i₁ (pre.append (post.cons e)) := hπeq ▸ hπ
    obtain ⟨_, _, hpre, hpost⟩ := project_layered_split_at_dart pre post e hπ'
    obtain ⟨⟨s, hs, hsC, hsW⟩, _⟩ := hcon' x x' w l (by simpa only [Nat.cast_mul] using hx)
      (by simpa only [Nat.cast_mul] using hx') hw hl hl' hw₀ hw₁
    have hsNew := approach_append_overlapping_layer
      (show leftCut ≤ l by linarith only [hl, hm])
      (show l < i₁ by linarith only [hl', hm, h₁]) hs hpost
    have hwalk : IsLayeredWalk L i₀ i₁ (p₁.append (s.append post)) :=
      hp₁.append h₀.le (by linarith only [h₁, hm]) hsNew
    rw [← Nat.cast_mul] at hsC
    have hsplit : π = (pre.append (Walk.nil.cons e)).append post := by
      rw [← Walk.append_assoc, hπeq]
      rfl
    refine Or.inr ⟨l, w, pre.append (Walk.nil.cons e), post, s, hsplit, hl, hl', hw₁, hpre, hpost,
      hs, hpost', hsC, by simpa only [Nat.cast_mul] using hsW, hwalk,
      project_transfer_slack hU hV hA hval ?_⟩
    obtain ⟨hf, hg⟩ := project_pair_finite_of_priced_ne_top hU _ hπ hfinite
    have hbnd := project_prefix_lower hm h₀ h₁ hU hcon p₃ hp₃ hx hx' hgb
      hw hl hl' hw₀ hw₁ (pre.append (Walk.nil.cons e)) hpre hf
    have hsame : rc new post = rc ω post := renew_cost_eq_of_avoids μ t ω ξ _ hpost'
    rw [renew_pricedCost_real _ hfa hg, renew_pricedCost_real _ hf hg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hsplit, reducedCost_append, reducedCost_append,
      reducedCost_append, hsame, project_left_cost_eq p₁ hp₁]
    nlinarith only [hext, hbnd, hsC]
  · have hpost : ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ hole := fun d hd he => h ⟨d, hd,
  he⟩
    have hs := renew_cost_eq_of_avoids μ t ω ξ π hpost
    refine Or.inl ⟨hpost, project_transfer_slack hU hV hA hval ?_⟩
    unfold pricedCost
    rw [hs]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity : 0 ≤ (B + 2 * CD) * Q))

end

end FPPCurvature
