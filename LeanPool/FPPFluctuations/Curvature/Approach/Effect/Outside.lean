/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Old costs outside the modified portion, and the old lower bound for band segments
(pl:3951–3955). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

theorem approach_pricedCost_coe {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i j : ℤ} {f g : ℤ → EReal}
    {ω : Config 1} {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (hf : f a ≠ ⊤ ∧ f a ≠ ⊥) (hg : g b ≠ ⊤ ∧ g b ≠ ⊥) :
    pricedCost μ t L i j f g ω p =
      (( (f a).toReal + reducedCost μ t (deriv (slopeCost μ) t) ω p + (g b).toReal : ℝ) : EReal) :=
        by
  rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal hf.1 hf.2, EReal.coe_toReal hg.1 hg.2]
  rfl

theorem approach_witness_prices {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i j : ℤ} {f g : ℤ → EReal}
    {ω : Config 1} {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (hp : IsLayeredWalk L i j p) (hU : layeredValue μ t L i j f g ω ≠ ⊥)
    (hc : pricedCost μ t L i j f g ω p ≠ ⊤) :
    (f a ≠ ⊤ ∧ f a ≠ ⊥) ∧ (g b ≠ ⊤ ∧ g b ≠ ⊥) := by
  have ha := approach_price_ne_bot_left p hp hU
  have hb := approach_price_ne_bot_right p hp hU
  obtain ⟨ha', hb'⟩ := approach_prices_finite p ha hb hc
  exact ⟨⟨ha', ha⟩, ⟨hb', hb⟩⟩

theorem approach_value_toReal_le {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i j : ℤ} {f g : ℤ → EReal}
    {ω : Config 1} {a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b)) (hp : IsLayeredWalk L i j p)
    (hU : layeredValue μ t L i j f g ω ≠ ⊥)
    (hf : f a ≠ ⊤ ∧ f a ≠ ⊥) (hg : g b ≠ ⊤ ∧ g b ≠ ⊥) :
    (layeredValue μ t L i j f g ω).toReal ≤
      (f a).toReal + reducedCost μ t (deriv (slopeCost μ) t) ω p + (g b).toReal := by
  have h := approach_layeredValue_le (μ := μ) (t := t) (ω := ω) (f := f) (g := g) p hp
  rw [approach_pricedCost_coe p hf hg] at h
  exact EReal.toReal_coe _ ▸ EReal.toReal_le_toReal h hU (EReal.coe_ne_top _)

theorem approach_old_outside_bounds (μ : PtNorm 1) (t : ℝ) {L ρ b : ℕ}
    (hL : 1 ≤ L) (hb : b ≤ ρ) (hW : 0 ≤ scaleW μ (ρ * L) t) {i j κ y : ℤ}
    (hi : i ≤ κ - 2 * ρ) (hj : κ + 2 * ρ ≤ j)
    {f g : Fin 2 → ℤ → EReal} {C : ℝ} {ω : Config 1}
    (hQ : 0 ≤ C * scaleR μ (ρ * L) t)
    (hfin : ∀ J, layeredValue μ t L i j (f J) (g J) ω ≠ ⊤ ∧
      layeredValue μ t L i j (f J) (g J) ω ≠ ⊥)
    (hE : ω ∈ approachEvent μ t L i j f g ρ C κ y) (J : Fin 2) :
    (∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      u ∈ bandRegion μ t L ρ b κ y 3 → v ∈ bandRegion μ t L ρ b κ y 3 →
      IsLayeredWalk L κ (κ + b) p →
      -4 * (C * scaleR μ (ρ * L) t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p) ∧
    ∀ (a b' : ℤ) (u v : Vertex 1)
      (p : (latticeGraph 1).Walk (cutSite L i a) u) (q : (latticeGraph 1).Walk u v)
      (r : (latticeGraph 1).Walk v (cutSite L j b')),
      u ∈ bandRegion μ t L ρ b κ y 3 → v ∈ bandRegion μ t L ρ b κ y 3 →
      (f J a ≠ ⊤ ∧ f J a ≠ ⊥) → (g J b' ≠ ⊤ ∧ g J b' ≠ ⊥) →
      (∀ d ∈ q.darts, κ ≤ layerOf L ⟨d.edge, d.edge_mem⟩ ∧ layerOf L ⟨d.edge, d.edge_mem⟩ < κ + b) →
      IsLayeredWalk L i j (p.append (q.append r)) → ¬q.Nil →
      (layeredValue μ t L i j (f J) (g J) ω).toReal - 4 * (C * scaleR μ (ρ * L) t) ≤
        (f J a).toReal + reducedCost μ t (deriv (slopeCost μ) t) ω p +
        reducedCost μ t (deriv (slopeCost μ) t) ω r + (g J b').toReal := by
  let B := C * scaleR μ (ρ * L) t
  let U := (layeredValue μ t L i j (f J) (g J) ω).toReal
  let A {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :=
    reducedCost μ t (deriv (slopeCost μ) t) ω p
  obtain ⟨a, d, π, hπ, _, _, hsplit⟩ := hE
  obtain ⟨y₁, y₂, p₁, p₂, p₃, hdec, hp₁, _, hp₃, hp₂, hconn⟩ := hsplit J
  obtain ⟨hπL, hπC⟩ := hπ J
  have hfinite := pricedCost_finite_of_le_layeredValue_add μ t L i j (f J) (g J) ω
    (π J) hπL B (hfin J) hπC
  obtain ⟨hf, hg⟩ := approach_witness_prices (π J) hπL (hfin J).2 hfinite.1
  let lc := (f J (a J)).toReal + A p₁
  let rc := A p₃ + (g J (d J)).toReal
  have hov : lc + rc ≤ U + 2 * B := by
    rw [approach_pricedCost_coe (π J) hf hg, hdec, reducedCost_append, reducedCost_append,
      ← EReal.coe_toReal (hfin J).1 (hfin J).2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hπC
    dsimp only [lc, rc, A, U, B]
    linarith
  have hbn : (b : ℤ) ≤ ρ := by exact_mod_cast hb
  have hs : bandRegion μ t L ρ b κ y 3 ⊆ approachBox μ t L ρ κ y :=
    approach_band_subset_box hb (by norm_num) hW
  constructor
  · intro u v p hu hv hp
    by_cases hn : p.Nil
    · obtain rfl := hn.eq
      rw [hn.eq_nil]
      have hzero : reducedCost μ t (deriv (slopeCost μ) t) ω (Walk.nil : (latticeGraph 1).Walk u u)
        = 0 := by
        simp [reducedCost, walkCost, tangentLine]
      rw [hzero]
      linarith
    have hpn : IsLayeredWalk L κ (κ + b) ((Walk.nil : (latticeGraph 1).Walk u u).append
        (p.append Walk.nil)) := by simpa only [Walk.nil_append, Walk.append_nil] using hp
    obtain ⟨l, k, hl, hlk, hk, hu₀, hu₁, hv₀, hv₁, _, hp', _⟩ :=
      approach_split_layer_bounds hL Walk.nil p Walk.nil hpn hn
    obtain ⟨left, _, hleft, _, hleftC, _, _, _⟩ :=
      hconn u l (hs hu) hl (by omega) hu₀ hu₁
    obtain ⟨_, right, _, hright, _, hrightC, _, _⟩ :=
      hconn v k (hs hv) (hl.trans hlk) (by omega) hv₀ hv₁
    have hm := approach_append_overlapping_layer (show κ - 2 * ρ ≤ l by omega) (by omega)
      hleft (approach_append_overlapping_layer hlk (show k < κ + 2 * ρ by omega) hp' hright)
    have h₁₂ : κ - 2 * (ρ : ℤ) ≤ κ + 2 * ρ := by omega
    have hfull := IsLayeredWalk.append hi (h₁₂.trans hj) hp₁
      (IsLayeredWalk.append h₁₂ hj hm hp₃)
    have hcost := approach_value_toReal_le (μ := μ) (t := t) (ω := ω) _ hfull (hfin J).2 hf hg
    simp only [reducedCost_append] at hcost
    dsimp only [lc, rc, A, U, B] at hov
    linarith
  · intro a' b' u v p q r hu hv hf' hg' hband hfull hnil
    obtain ⟨l, k, hl, hlk, hk, hu₀, hu₁, hv₀, hv₁, hp, hq, hr⟩ :=
      approach_split_layer_bounds hL p q r hfull hnil
    have hd := q.firstDart_mem_darts hnil
    have hband' := hband _ hd
    have hq' := (hq.1 _ hd).2
    let l' : ℤ := max l κ
    let k' : ℤ := min k (κ + b - 1)
    have hll : l ≤ l' := le_max_left _ _
    have hl₀ : κ ≤ l' := le_max_right _ _
    have hkk : k' ≤ k := min_le_left _ _
    have hk₁ : k' < κ + b := (min_le_right _ _).trans_lt (by omega)
    have hlk' : l' ≤ k' := by
      exact max_le (le_min hlk (by omega)) (le_min (by omega) (by omega))
    have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
    have hu₀' : l' * L ≤ u.1 := by
      rcases le_total l κ with h | h
      · simpa only [l', max_eq_right h] using hu.1
      · simpa only [l', max_eq_left h] using hu₀
    have hu₁' : u.1 ≤ (l' + 1) * L :=
      hu₁.trans (mul_le_mul_of_nonneg_right (by omega) hL₀)
    have hv₀' : k' * L ≤ v.1 := (mul_le_mul_of_nonneg_right hkk hL₀).trans hv₀
    have hv₁' : v.1 ≤ (k' + 1) * L := by
      rcases le_total k (κ + (b : ℤ) - 1) with h | h
      · simpa only [k', min_eq_left h] using hv₁
      · simpa only [k', min_eq_right h, sub_add_cancel] using hv.2.1
    have hp' := hp.mono le_rfl (show l + 1 ≤ l' + 1 by omega)
    have hr' := hr.mono hkk le_rfl
    obtain ⟨_, right, _, hright, _, hrightC, _, _⟩ :=
      hconn u l' (hs hu) hl₀ (by omega) hu₀' hu₁'
    obtain ⟨left, _, hleft, _, hleftC, _, _, _⟩ :=
      hconn v k' (hs hv) (hl₀.trans hlk') (by omega) hv₀' hv₁'
    have hpre := approach_append_overlapping_layer (hl.trans hll)
      (show l' < κ + 2 * ρ by omega) hp' hright
    have hpre' := IsLayeredWalk.append (hi.trans (by omega)) hj hpre hp₃
    have hpost := approach_append_overlapping_layer (show κ - 2 * ρ ≤ k' by omega)
      (hkk.trans_lt hk) hleft hr'
    have hpost' := IsLayeredWalk.append hi (show κ - 2 * ρ ≤ j by omega) hp₁ hpost
    have hleftBound := approach_value_toReal_le (μ := μ) (t := t) (ω := ω) _ hpre' (hfin J).2 hf' hg
    have hrightBound := approach_value_toReal_le (μ := μ) (t := t) (ω := ω) _ hpost' (hfin J).2 hf
      hg'
    simp only [reducedCost_append] at hleftBound hrightBound
    dsimp only [lc, rc, A, U, B] at hov
    linarith

end FPPCurvature
