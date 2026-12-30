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
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Outside
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! A maximizing saving can be inserted in each witness while preserving the old prefixes
(pl:3963–3967). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem approach_column_of_layered {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {e : Edge 1} (he : e ∈ walkEdgeSet p) : i * L ≤ edgeColumn e := by
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp (show e.val ∈ p.darts.map Dart.edge from he)
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  rw [← he']
  exact (mul_le_mul_of_nonneg_right (hp.1 d hd).2.1 (Int.natCast_nonneg L)).trans
    (approach_dart_column_ge hL d)

theorem approach_insert_saving_witnesses (μ : PtNorm 1) (t : ℝ) {L ρ b : ℕ}
    (hL : 1 ≤ L) (hb : b ≤ ρ) (hW : 0 ≤ scaleW μ (ρ * L) t) {i j κ y : ℤ}
    (hi : i ≤ κ - 2 * ρ) (hj : κ + 2 * ρ ≤ j)
    {f g : Fin 2 → ℤ → EReal} {C H : ℝ} (hC : 3 ≤ C) (hH : 0 < H) {ω ω' : Config 1}
    (hle : ω' ≤ ω)
    (hfin : ∀ J, layeredValue μ t L i j (f J) (g J) ω ≠ ⊤ ∧
      layeredValue μ t L i j (f J) (g J) ω ≠ ⊥)
    (hE : ω ∈ approachEvent μ t L i j f g ρ C κ y)
    {u v : Vertex 1} (m : (latticeGraph 1).Walk u v)
    (hm : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) m)
    (hmC : -reducedCost μ t (deriv (slopeCost μ) t) ω' m = H) :
    ∃ (a b' : Fin 2 → ℤ)
      (π : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i (a J)) (cutSite L j (b' J))),
      (∀ J, IsLayeredWalk L i j (π J) ∧
        pricedCost μ t L i j (f J) (g J) ω' (π J) ≤
          (((layeredValue μ t L i j (f J) (g J) ω).toReal +
            4 * (C * scaleR μ (ρ * L) t) - H : ℝ) : EReal)) ∧
      (∀ e ∈ walkEdgeSet (π 0), e ∈ walkEdgeSet (π 1) → (κ - 4 * ρ) * L ≤ edgeColumn e) ∧
      (∀ J, ∀ z ∈ (π J).support, (κ - 20 * ρ) * L ≤ z.1 → z.1 ≤ (κ + 20 * ρ) * L →
        |lineOffset t 0 (z - cutSite L κ y)| ≤ C * scaleW μ (ρ * L) t) := by
  classical
  have hn : ¬m.Nil := by
    intro hn
    obtain rfl := hn.eq
    rw [hn.eq_nil] at hmC
    simp [reducedCost, walkCost, tangentLine] at hmC
    linarith
  have hm' : IsLayeredWalk L κ (κ + b) ((Walk.nil : (latticeGraph 1).Walk u u).append
      (m.append Walk.nil)) := by simpa only [Walk.nil_append, Walk.append_nil] using hm.1
  obtain ⟨l, k, hl, hlk, hk, hu₀, hu₁, hv₀, hv₁, _, hmL, _⟩ :=
    approach_split_layer_bounds hL Walk.nil m Walk.nil hm' hn
  have hbox := approach_band_subset_box (μ := μ) (t := t) (L := L) (κ := κ) (y := y) hb
    (show (3 : ℝ) ≤ 4 by norm_num) hW
  have hu := hbox (hm.2 u m.start_mem_support)
  have hv := hbox (hm.2 v m.end_mem_support)
  have hbn : (b : ℤ) ≤ ρ := by exact_mod_cast hb
  obtain ⟨a, d, π, hπ, hd, hw, hs⟩ := hE
  choose ya yb p₁ p₂ p₃ heq hp₁ hp₂ hp₃ h₂ hconn using hs
  have hconnLeft (J : Fin 2) := hconn J u l hu hl (show l < κ + ρ by omega) hu₀ hu₁
  have hconnRight (J : Fin 2) := hconn J v k hv (hl.trans hlk) (show k < κ + ρ by omega) hv₀ hv₁
  choose left _ hleft _ hleftC _ hleftW _ using hconnLeft
  choose _ right _ hright _ hrightC _ hrightW using hconnRight
  let mid (J : Fin 2) := (left J).append (m.append (right J))
  let tail (J : Fin 2) := (mid J).append (p₃ J)
  let new (J : Fin 2) := (p₁ J).append (tail J)
  have h₁₂ : κ - 2 * (ρ : ℤ) ≤ κ + 2 * ρ := by omega
  have htail (J : Fin 2) : IsLayeredWalk L (κ - 2 * ρ) j (tail J) := by
    have hmJ := approach_append_overlapping_layer (show κ - 2 * ρ ≤ l by omega)
      (show l < κ + 2 * ρ by omega) (hleft J)
      (approach_append_overlapping_layer hlk (show k < κ + 2 * ρ by omega) hmL (hright J))
    exact IsLayeredWalk.append h₁₂ hj hmJ (hp₃ J)
  refine ⟨a, d, new, ?_, ?_, ?_⟩
  · intro J
    obtain ⟨hπL, hπC⟩ := hπ J
    have hπfin := pricedCost_finite_of_le_layeredValue_add μ t L i j (f J) (g J) ω
      (π J) hπL _ (hfin J) hπC
    obtain ⟨ha, hb⟩ := approach_witness_prices (π J) hπL (hfin J).2 hπfin.1
    refine ⟨IsLayeredWalk.append hi (h₁₂.trans hj) (hp₁ J) (htail J), ?_⟩
    rw [approach_pricedCost_coe (π J) ha hb, heq J, reducedCost_append, reducedCost_append,
      ← EReal.coe_toReal (hfin J).1 (hfin J).2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hπC
    rw [approach_pricedCost_coe (new J) ha hb, EReal.coe_le_coe_iff]
    simp only [new, tail, mid, reducedCost_append]
    have hp₁' := approach_reducedCost_mono μ t (deriv (slopeCost μ) t) hle (p₁ J)
    have hp₃' := approach_reducedCost_mono μ t (deriv (slopeCost μ) t) hle (p₃ J)
    have hl' := (approach_reducedCost_mono μ t (deriv (slopeCost μ) t) hle (left J)).trans (hleftC
      J)
    have hr' := (approach_reducedCost_mono μ t (deriv (slopeCost μ) t) hle (right J)).trans
      (hrightC J)
    linarith only [hπC, h₂ J, hmC, hp₁', hp₃', hl', hr']
  · have hpre (J : Fin 2) (e : Edge 1) (he : e ∈ walkEdgeSet (new J))
        (hsmall : edgeColumn e < (κ - 4 * ρ) * L) : e ∈ walkEdgeSet (π J) := by
      change e ∈ walkEdgeSet ((p₁ J).append (tail J)) at he
      rw [approach_walkEdgeSet_append] at he
      have h := (mul_le_mul_of_nonneg_right (show κ - 4 * (ρ : ℤ) ≤ κ - 2 * ρ by omega)
        (Int.natCast_nonneg L))
      have he₁ : e ∈ walkEdgeSet (p₁ J) :=
        he.resolve_right (fun hr => (not_le_of_gt hsmall) (h.trans (approach_column_of_layered hL
          (htail J) hr)))
      rw [heq J, approach_walkEdgeSet_append]
      exact Or.inl he₁
    intro e he he'
    by_contra! h
    exact h.not_ge (hd e (hpre 0 e he h) (hpre 1 e he' h))
  · intro J z hz hz₀ hz₁
    have hloc : z ∈ (π J).support →
        |lineOffset t 0 (z - cutSite L κ y)| ≤ C * scaleW μ (ρ * L) t :=
      fun h => hw J z h hz₀ hz₁
    simp only [new, tail, mid, Walk.mem_support_append_iff] at hz
    rcases hz with hp | ((hp | hp | hp) | hp)
    · apply hloc
      rw [heq J, Walk.mem_support_append_iff]
      exact Or.inl hp
    · exact hleftW J z hp
    · exact (hm.2 z hp).2.2.trans (mul_le_mul_of_nonneg_right hC hW)
    · exact hrightW J z hp
    · apply hloc
      rw [heq J, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      exact Or.inr (Or.inr hp)

end FPPCurvature
