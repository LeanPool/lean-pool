/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Exterior prices and the deterministic value and slack comparisons for renewal. -/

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

theorem renew_pricedCost_real {η : Config 1} {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (hf : f a ≠ ⊤ ∧ f a ≠ ⊥) (hg : g b ≠ ⊤ ∧ g b ≠ ⊥) :
    pc η p = (( (f a).toReal + rc η p + (g b).toReal : ℝ) : EReal) := by
  rw [pricedCost, EReal.coe_add, EReal.coe_add, EReal.coe_toReal hf.1 hf.2,
    EReal.coe_toReal hg.1 hg.2]

private theorem renew_left_cost_eq {a x : ℤ}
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

private theorem renew_right_cost_eq {b x : ℤ}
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
  (hlow : CylinderLowerBounds μ t L ρ T D Creg CD κ y (refill (resampleCylinderEdges μ t L ρ T D κ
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
private theorem renew_prefix_lower {u : Vertex 1} {l a' : ℤ}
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
private theorem renew_suffix_lower {u : Vertex 1} {l b' : ℤ}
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
private theorem renew_pair_finite_of_priced_ne_top {η : Config 1} {a' b' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b'))
    (hp : IsLayeredWalk L i₀ i₁ p) (htop : pc η p ≠ ⊤) :
    (f a' ≠ ⊤ ∧ f a' ≠ ⊥) ∧ (g b' ≠ ⊤ ∧ g b' ≠ ⊥) := by
  have hf := approach_price_ne_bot_left (ω := ω) (f := f) (g := g) p hp hU.2
  have hg := approach_price_ne_bot_right (ω := ω) (f := f) (g := g) p hp hU.2
  obtain ⟨hf', hg'⟩ := approach_prices_finite p hf hg htop
  exact ⟨⟨hf', hf⟩, ⟨hg', hg⟩⟩

include hL hm h₀ h₁ hQ hCD hB hU hcon hlow hp₁ hp₃ hx hx' hfa hgb in
theorem renew_value_comparison
    (hext : |lc + yc - (val ω).toReal| ≤ B * Q)
    (p₂ : (latticeGraph 1).Walk (cutSite L leftCut x) (cutSite L rightCut x'))
    (hp₂ : IsLayeredWalk L leftCut rightCut p₂) (hc₂ : rc new p₂ ≤ 2 * CD * Q) :
    val new ≠ ⊤ ∧ val new ≠ ⊥ ∧
    |(val new).toReal - (val ω).toReal| ≤ (B + 3 * CD) * Q := by
  have hE := abs_le.mp hext
  have hBQ := mul_nonneg hB hQ
  have hCDQ := mul_nonneg hCD hQ
  have hlowV : (((val ω).toReal - (B + 3 * CD) * Q : ℝ) : EReal) ≤ val new := by
    apply approach_le_layeredValue
    intro a' b' p hp
    by_cases htop : pc new p = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨hf, hg⟩ := renew_pair_finite_of_priced_ne_top hU p hp htop
    by_cases h : ∃ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole
    · obtain ⟨u, v, pre, mid, post, hmid, rfl, hpre, hpost, hd, he⟩ :=
        renew_split_regionEdges p h
      obtain ⟨l, k, hl, hlk, hk, hu, hv, hu₀, hu₁, hv₀, hv₁, hp', hm', hq'⟩ :=
        renew_split_layer_bounds hL cyl pre mid post hp hmid hd he
      have hleft := renew_prefix_lower hm h₀ h₁ hU hcon p₃ hp₃ hx hx' hgb
        hu hl (hlk.trans_lt hk) hu₀ hu₁ pre hp' hf
      have hright := renew_suffix_lower hm h₀ h₁ hU hcon p₁ hp₁ hx hx' hfa
        hv (hl.trans hlk) hk hv₀ hv₁ post hq' hg
      have hmCost : -(CD * Q) ≤ rc new mid := by
        simpa only [Nat.cast_mul] using hlow.1 _ _ mid hm' hu hv
      rw [renew_pricedCost_real _ hf hg, EReal.coe_le_coe_iff, reducedCost_append,
        reducedCost_append,
        renew_cost_eq_of_avoids μ t (S := hole) ω ξ pre hpre, renew_cost_eq_of_avoids μ t (S :=
          hole) ω ξ post hpost]
      nlinarith only [hleft, hright, hmCost, hE.2]
    · have hSame := renew_cost_eq_of_avoids μ t ω ξ p (fun d hd he => h ⟨d, hd, he⟩)
      have hval := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := ω) p hp
      rw [renew_pricedCost_real _ hf hg, ← EReal.coe_toReal hU.1 hU.2, EReal.coe_le_coe_iff] at hval
      rw [renew_pricedCost_real _ hf hg, hSame, EReal.coe_le_coe_iff]
      nlinarith only [hval, hBQ, hCDQ]
  have hab : leftCut ≤ rightCut := by linarith only [hm]
  have hhighV := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := new)
    (p₁.append (p₂.append p₃)) (hp₁.append h₀.le (hab.trans h₁.le) (hp₂.append hab h₁.le hp₃))
  rw [renew_pricedCost_real _ hfa hgb, reducedCost_append, reducedCost_append,
    renew_left_cost_eq p₁ hp₁, renew_right_cost_eq p₃ hp₃] at hhighV
  have htop : val new ≠ ⊤ := ne_of_lt (hhighV.trans_lt (EReal.coe_lt_top _))
  have hbot : val new ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hlowV)
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlowV hhighV
  refine ⟨htop, hbot, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlowV]
  · nlinarith only [hhighV, hE.2, hc₂, hCDQ]

private theorem renew_transfer_slack {U V A A' : EReal} {q C C' : ℝ}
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

private theorem renew_layered_split_at_dart {A u v B : Vertex 1}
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

private theorem renew_append_avoids {u v w : Vertex 1} {p : (latticeGraph 1).Walk u v}
    {q : (latticeGraph 1).Walk v w} {S : Set (Edge 1)}
    (hp : ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ S)
    (hq : ∀ d ∈ q.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ S) :
    ∀ d ∈ (p.append q).darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ S := by
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  exact hd.elim (hp d) (hq d)

include hL hm h₀ h₁ hQ hCD hB hU hcon hcon' hp₁ hp₃ hx hx' hfa hgb in
theorem renew_restore_prefix
    (hext : lc + yc - (val ω).toReal ≤ B * Q)
    (hV : val new ≠ ⊤ ∧ val new ≠ ⊥)
    (hval : (val ω).toReal - (val new).toReal ≤ (B + 3 * CD) * Q)
    {a' b' : ℤ} {v : Vertex 1}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a') v)
    (q : (latticeGraph 1).Walk v (cutSite L i₁ b'))
    (hpq : IsLayeredWalk L i₀ i₁ (p.append q))
    (hpre : ∀ z ∈ p.support, z ∈ cyl → z = v) :
    ∃ (b'' : ℤ) (q' : (latticeGraph 1).Walk v (cutSite L i₁ b'')),
      IsLayeredWalk L i₀ i₁ (p.append q') ∧
      pc new (p.append q') ≤ val new + (pc ω (p.append q) - val ω) +
        (((B + 3 * CD + (B + 2 * CD)) * Q : ℝ) : EReal) := by
  have hA : pc ω (p.append q) ≠ ⊥ := fun h =>
    hU.2 (le_bot_iff.mp (h ▸ approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g)
      (ω := ω) (p.append q) hpq))
  have hBudget : 0 ≤ (B + 2 * CD) * Q := by positivity
  have hKeep := renew_avoids_of_unique_site p (L := L) (a := lo) (b := hi) hpre
  by_cases ht : pc ω (p.append q) = ⊤
  · refine ⟨b', q, hpq, renew_transfer_slack hU hV hA hval ?_⟩
    rw [ht, EReal.top_add_coe]
    exact le_top
  by_cases h : ∃ d ∈ q.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole
  · obtain ⟨u, w, e, pre, post, hq, he, hpre'⟩ :=
      approach_split_first_dart q (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole) h
    let d : (latticeGraph 1).Dart := ⟨(u, w), e⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have huE : u ∈ d.edge := Sym2.mem_mk_left _ _
    have hu : u ∈ cyl := he.2.2.2 _ huE
    have hl : lo ≤ l := he.2.1
    have hl' : l < hi := he.2.2.1
    obtain ⟨hu₀, hu₁⟩ := approach_dart_endpoints hL d he.1 huE
    have hpq' : IsLayeredWalk L i₀ i₁ ((p.append pre).append (post.cons e)) := by
      rwa [← Walk.append_assoc, ← hq]
    obtain ⟨hp', hpost, _, _⟩ := renew_layered_split_at_dart (p.append pre) post e hpq'
    obtain ⟨_, s, hs, hsC, _⟩ := hcon' x x' u l (by simpa only [Nat.cast_mul] using hx)
      (by simpa only [Nat.cast_mul] using hx') hu hl hl' hu₀ hu₁
    have hsNew := approach_append_overlapping_layer
      (show i₀ ≤ l by linarith only [h₀, hm, hl])
      (show l < rightCut by linarith only [hl', hm]) hp' hs
    have hwalk : IsLayeredWalk L i₀ i₁ (p.append (pre.append (s.append p₃))) := by
      rw [Walk.append_assoc, Walk.append_assoc]
      exact hsNew.append (by linarith only [h₀, hm]) h₁.le hp₃
    refine ⟨b, pre.append (s.append p₃), hwalk, renew_transfer_slack hU hV hA hval ?_⟩
    obtain ⟨hf, hg⟩ := renew_pair_finite_of_priced_ne_top hU _ hpq ht
    have hbnd := renew_suffix_lower hm h₀ h₁ hU hcon p₁ hp₁ hx hx' hfa
      hu hl hl' hu₀ hu₁ (post.cons e) hpost hg
    have hsame : rc new (p.append pre) = rc ω (p.append pre) :=
      renew_cost_eq_of_avoids μ t ω ξ _ (renew_append_avoids hKeep hpre')
    rw [renew_pricedCost_real _ hf hgb, renew_pricedCost_real _ hf hg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hq, Walk.append_assoc, Walk.append_assoc, Walk.append_assoc]
    rw [reducedCost_append μ t _ new ((p.append pre).append s) p₃,
      reducedCost_append μ t _ new (p.append pre) s, hsame, renew_right_cost_eq p₃ hp₃,
      reducedCost_append μ t _ ω (p.append pre) (post.cons e)]
    rw [← Nat.cast_mul] at hsC
    nlinarith only [hext, hbnd, hsC]
  · have hs : rc new (p.append q) = rc ω (p.append q) :=
      renew_cost_eq_of_avoids μ t ω ξ _ (renew_append_avoids hKeep (fun d hd he => h ⟨d, hd, he⟩))
    refine ⟨b', q, hpq, renew_transfer_slack hU hV hA hval ?_⟩
    unfold pricedCost
    rw [hs]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr hBudget)

include hL hm h₀ h₁ hQ hCD hB hU hcon hcon' hp₁ hp₃ hx hx' hfa hgb in
theorem renew_restore_suffix
    (hext : lc + yc - (val ω).toReal ≤ B * Q)
    (hV : val new ≠ ⊤ ∧ val new ≠ ⊥)
    (hval : (val ω).toReal - (val new).toReal ≤ (B + 3 * CD) * Q)
    {a' b' : ℤ} {v : Vertex 1}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a') v)
    (q : (latticeGraph 1).Walk v (cutSite L i₁ b'))
    (hpq : IsLayeredWalk L i₀ i₁ (p.append q))
    (hpost : ∀ z ∈ q.support, z ∈ cyl → z = v) :
    ∃ (a'' : ℤ) (p' : (latticeGraph 1).Walk (cutSite L i₀ a'') v),
      IsLayeredWalk L i₀ i₁ (p'.append q) ∧
      pc new (p'.append q) ≤ val new + (pc ω (p.append q) - val ω) +
        (((B + 3 * CD + (B + 2 * CD)) * Q : ℝ) : EReal) := by
  have hA : pc ω (p.append q) ≠ ⊥ := fun h =>
    hU.2 (le_bot_iff.mp (h ▸ approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g)
      (ω := ω) (p.append q) hpq))
  have hBudget : 0 ≤ (B + 2 * CD) * Q := by positivity
  have hKeep := renew_avoids_of_unique_site q (L := L) (a := lo) (b := hi) hpost
  by_cases ht : pc ω (p.append q) = ⊤
  · refine ⟨a', p, hpq, renew_transfer_slack hU hV hA hval ?_⟩
    rw [ht, EReal.top_add_coe]
    exact le_top
  by_cases h : ∃ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole
  · obtain ⟨u, w, e, pre, post, hp, he, hpost'⟩ :=
      approach_split_last_dart p (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ hole) h
    let d : (latticeGraph 1).Dart := ⟨(u, w), e⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have hwE : w ∈ d.edge := Sym2.mem_mk_right _ _
    have hw : w ∈ cyl := he.2.2.2 _ hwE
    have hl : lo ≤ l := he.2.1
    have hl' : l < hi := he.2.2.1
    obtain ⟨hw₀, hw₁⟩ := approach_dart_endpoints hL d he.1 hwE
    have hpq' : IsLayeredWalk L i₀ i₁ (pre.append ((post.append q).cons e)) := by
      change IsLayeredWalk L i₀ i₁ (pre.append ((post.cons e).append q))
      rwa [Walk.append_assoc, ← hp]
    obtain ⟨_, _, hpre, hpost₁⟩ := renew_layered_split_at_dart pre (post.append q) e hpq'
    obtain ⟨⟨s, hs, hsC, _⟩, _⟩ := hcon' x x' w l (by simpa only [Nat.cast_mul] using hx)
      (by simpa only [Nat.cast_mul] using hx') hw hl hl' hw₀ hw₁
    have hsNew := approach_append_overlapping_layer
      (show leftCut ≤ l by linarith only [hl, hm])
      (show l < i₁ by linarith only [hl', hm, h₁]) hs hpost₁
    have hwalk : IsLayeredWalk L i₀ i₁ ((p₁.append (s.append post)).append q) := by
      rw [← Walk.append_assoc, ← Walk.append_assoc]
      exact hp₁.append h₀.le (by linarith only [h₁, hm]) hsNew
    refine ⟨a, p₁.append (s.append post), hwalk, renew_transfer_slack hU hV hA hval ?_⟩
    obtain ⟨hf, hg⟩ := renew_pair_finite_of_priced_ne_top hU _ hpq ht
    have hbnd := renew_prefix_lower hm h₀ h₁ hU hcon p₃ hp₃ hx hx' hgb
      hw hl hl' hw₀ hw₁ (pre.append (Walk.nil.cons e)) hpre hf
    have hsame : rc new (post.append q) = rc ω (post.append q) :=
      renew_cost_eq_of_avoids μ t ω ξ _ (renew_append_avoids hpost' hKeep)
    have hsplit : p.append q = (pre.append (Walk.nil.cons e)).append (post.append q) := by
      rw [← Walk.append_assoc, hp, ← Walk.append_assoc]
      rfl
    rw [renew_pricedCost_real _ hfa hg, renew_pricedCost_real _ hf hg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hsplit, ← Walk.append_assoc, ← Walk.append_assoc,
      reducedCost_append μ t _ new p₁ (s.append (post.append q)),
      renew_left_cost_eq p₁ hp₁, reducedCost_append μ t _ new s (post.append q), hsame,
      reducedCost_append μ t _ ω (pre.append (Walk.nil.cons e)) (post.append q)]
    rw [← Nat.cast_mul] at hsC
    nlinarith only [hext, hbnd, hsC]
  · have hs : rc new (p.append q) = rc ω (p.append q) :=
      renew_cost_eq_of_avoids μ t ω ξ _ (renew_append_avoids (fun d hd he => h ⟨d, hd, he⟩) hKeep)
    refine ⟨a', p, hpq, renew_transfer_slack hU hV hA hval ?_⟩
    unfold pricedCost
    rw [hs]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr hBudget)


include hp₁ hp₃ hfa hgb in
theorem renew_witness_slack
    (hext : lc + yc - (val ω).toReal ≤ B * Q)
    (hV : val new ≠ ⊤ ∧ val new ≠ ⊥)
    (hval : (val ω).toReal - (val new).toReal ≤ (B + 3 * CD) * Q)
    (p₂ : (latticeGraph 1).Walk (cutSite L leftCut x) (cutSite L rightCut x'))
    (hc₂ : rc new p₂ ≤ 2 * CD * Q) :
    pc new (p₁.append (p₂.append p₃)) ≤ val new +
      (((B + 3 * CD + (B + 2 * CD)) * Q : ℝ) : EReal) := by
  rw [renew_pricedCost_real _ hfa hgb, reducedCost_append, reducedCost_append,
    renew_left_cost_eq p₁ hp₁, renew_right_cost_eq p₃ hp₃,
    ← EReal.coe_toReal hV.1 hV.2, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith only [hext, hval, hc₂]


end

end FPPCurvature
