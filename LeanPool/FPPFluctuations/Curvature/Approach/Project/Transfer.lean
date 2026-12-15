/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Restore
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Clip
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Geometry
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! A restored walk yields a bounded crossing preserving the selected side of the failure. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

section

variable {μ : PtNorm 1} {t : ℝ} {L ρ ρ' T : ℕ} {D Creg CD σ M₀ : ℝ}
  {i₀ i₁ κ κ' y y' : ℤ} {f g : ℤ → EReal} {ω ξ : Config 1}
  {a b x x' a' b' : ℤ}

local notation "c" => (κ - T * ρ : ℤ)
local notation "d" => (κ + T * ρ : ℤ)
local notation "lo" => (κ' - T * ρ' : ℤ)
local notation "hi" => (κ' + T * ρ' : ℤ)
local notation "xl" => (κ' - 2 * T * ρ' : ℤ)
local notation "xr" => (κ' + 2 * T * ρ' : ℤ)
local notation "z" => cutSite L κ y
local notation "z'" => cutSite L κ' y'
local notation "W" => (scaleW μ (ρ * L : ℕ) t)
local notation "W'" => (scaleW μ (ρ' * L : ℕ) t)
local notation "Q" => (scaleR μ (ρ * L : ℕ) t)
local notation "Q'" => (scaleR μ (ρ' * L : ℕ) t)
local notation "hole" => resampleCylinderEdges μ t L ρ' T D κ' y'
local notation "η" => refill hole ω ξ
local notation "rc" => (fun ω' => @reducedCost μ t (deriv (slopeCost μ) t) ω')
local notation "V" => layeredValue μ t L i₀ i₁ f g
local notation "pc" => pricedCost μ t L i₀ i₁ f g

private theorem project_subwalk_cost_unchanged
    {u v : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (havoid : ∀ e ∈ p.darts, (⟨e.edge, e.edge_mem⟩ : Edge 1) ∉ hole)
    {w w' : Vertex 1} (s : (latticeGraph 1).Walk w w') (hs : s.IsSubwalk p) :
    rc η s = rc ω s :=
  renew_cost_eq_of_avoids μ t ω ξ s fun e he => havoid e (hs.darts_subset he)

private theorem project_subwalk_cost_of_layers
    {j k : ℤ} {u v : Vertex 1} {p : (latticeGraph 1).Walk u v}
    (hp : IsLayeredWalk L j k p) (hsep : k ≤ lo ∨ hi ≤ j)
    {w w' : Vertex 1} (s : (latticeGraph 1).Walk w w') (hs : s.IsSubwalk p) :
    rc η s = rc ω s :=
  project_cost_eq_outside_layers μ t _ ω ξ s
    (approach_layered_sublist hp hs.darts_isInfix.sublist) hsep

private theorem project_middleTest_clipped (hL : 2 ≤ L) (hic : i₀ < c) (hdj : d < i₁)
    (hcd : c ≤ d) (hV : V η ≠ ⊤ ∧ V η ≠ ⊥) {a b u v : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L c u))
    (q : (latticeGraph 1).Walk (cutSite L c u) (cutSite L d v))
    (r : (latticeGraph 1).Walk (cutSite L d v) (cutSite L i₁ b))
    (hp : IsLayeredWalk L i₀ c p) (hq : IsLayeredWalk L c d q) (hr : IsLayeredWalk L d i₁ r)
    (hslack : pc η (p.append (q.append r)) ≤ V η + ((2 * σ * Q : ℝ) : EReal))
    (hwidth : ∀ w ∈ q.support, |lineOffset t 0 (w - z)| ≤ (D - 1) * W)
    (hcost : rc η q ≤ M₀ * Q) :
    IsMiddleTestWalk μ t L i₀ i₁ f g ρ T D σ M₀ κ y η q := by
  apply project_middleTest_of_full hL hic hdj hcd hV p q r hp hq hr
  · simpa only [Nat.cast_mul] using hslack
  · intro w hw
    obtain ⟨h₀, h₁⟩ := renew_support_columns (by omega : 1 ≤ L) q hq
      ⟨le_rfl, mul_le_mul_of_nonneg_right hcd (Int.natCast_nonneg L)⟩ w hw
    exact ⟨h₀, h₁, by simpa only [Nat.cast_mul] using hwidth w hw⟩
  · simpa only [Nat.cast_mul] using hcost

/-- The selected retained side of an old walk agrees with the projection in height and
every edge of the projection on that side belongs to the old walk. -/
theorem project_restored_middle (left : Bool) (hL : 2 ≤ L) (hm : 0 < (T : ℤ) * ρ')
    (hic : i₀ < c) (hcx : c ≤ xl) (hxd : xr ≤ d) (hdj : d < i₁)
    (hQ' : 0 ≤ Q') (hCD : 0 ≤ CD) (B Cval : ℝ) (hB : 0 ≤ B)
    (hU : V ω ≠ ⊤ ∧ V ω ≠ ⊥) (hV : V η ≠ ⊤ ∧ V η ≠ ⊥)
    (hval : (V ω).toReal - (V η).toReal ≤ Cval * Q')
    (hcon : CylinderConnections μ t L ρ' T D Creg CD κ' y' ω)
    (hcon' : CylinderConnections μ t L ρ' T D Creg CD κ' y' η)
    (p₁ : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L xl x))
    (p₂ : (latticeGraph 1).Walk (cutSite L xl x) (cutSite L xr x'))
    (p₃ : (latticeGraph 1).Walk (cutSite L xr x') (cutSite L i₁ b))
    (hp₁ : IsLayeredWalk L i₀ xl p₁) (hp₃ : IsLayeredWalk L xr i₁ p₃)
    (hx : |lineOffset t 0 (cutSite L xl x - z')| ≤ Creg * W')
    (hx' : |lineOffset t 0 (cutSite L xr x' - z')| ≤ Creg * W')
    (hfa : f a ≠ ⊤ ∧ f a ≠ ⊥) (hgb : g b ≠ ⊤ ∧ g b ≠ ⊥)
    (hext : (f a).toReal + rc ω p₁ + (rc ω p₃ + (g b).toReal) - (V ω).toReal ≤ B * Q')
    (hwit : WalkControlled μ t ω (c * L) (d * L) z ((D - 1) * W) (Creg * Q)
      (p₁.append (p₂.append p₃)))
    (π : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b'))
    (hπ : IsLayeredWalk L i₀ i₁ π) (hfinite : pc ω π ≠ ⊤)
    (hold : pc ω π ≤ V ω + ((σ * Q : ℝ) : EReal))
    (hCtl : WalkControlled μ t ω (c * L) (d * L) z ((D - 1) * W) (Creg * Q) π)
    (hSl : (Cval + (B + 2 * CD)) * Q' ≤ σ * Q)
    (hQ : Creg * Q + CD * Q' + Creg * Q ≤ M₀ * Q)
    (hQ₀ : Creg * Q ≤ M₀ * Q)
    (hW : CD * W' + (W + W') ≤ (D - 1) * W)
    (hcenter : |lineOffset t 0 (z' - z)| ≤ W + W') :
    ∃ (u v : ℤ) (q : (latticeGraph 1).Walk (cutSite L c u) (cutSite L d v)),
      IsMiddleTestWalk μ t L i₀ i₁ f g ρ T D σ M₀ κ y η q ∧
      (∀ k : ℤ, c ≤ k → k ≤ d → (if left then k ≤ lo else hi ≤ k) →
        walkCutHeight L k q = walkCutHeight L k π) ∧
      (∀ e ∈ walkEdgeSet q, (if left then layerOf L e < lo else hi ≤ layerOf L e) →
        e ∈ walkEdgeSet π) := by
  have hL₁ : 1 ≤ L := by omega
  have hc : i₀ < xl := hic.trans_le hcx
  have hd : xr < i₁ := hxd.trans_lt hdj
  have hco : xl ≤ xr := by linarith only [hm]
  have hcd : c ≤ d := hcx.trans (hco.trans hxd)
  have hsl {a₁ b₁ : ℤ}
      (W₁ : (latticeGraph 1).Walk (cutSite L i₀ a₁) (cutSite L i₁ b₁))
      (hs : pc η W₁ ≤ V η + (pc ω π - V ω) +
        (((Cval + (B + 2 * CD)) * Q' : ℝ) : EReal)) :
      pc η W₁ ≤ V η + ((2 * σ * Q : ℝ) : EReal) := by
    have hu := EReal.sub_le_of_le_add' hold
    have hh := add_le_add (add_le_add_right hu (V η)) (EReal.coe_le_coe_iff.mpr hSl)
    refine hs.trans (hh.trans_eq ?_)
    rw [add_assoc, ← EReal.coe_add, ← two_mul]
    ring_nf
  have hunchanged (ha : ∀ e ∈ π.darts, (⟨e.edge, e.edge_mem⟩ : Edge 1) ∉ hole)
      (hs : pc η π ≤ V η + (pc ω π - V ω) +
        (((Cval + (B + 2 * CD)) * Q' : ℝ) : EReal)) :
      ∃ (u v : ℤ) (q : (latticeGraph 1).Walk (cutSite L c u) (cutSite L d v)),
        IsMiddleTestWalk μ t L i₀ i₁ f g ρ T D σ M₀ κ y η q ∧
        (∀ k : ℤ, c ≤ k → k ≤ d → (if left then k ≤ lo else hi ≤ k) →
          walkCutHeight L k q = walkCutHeight L k π) ∧
        (∀ e ∈ walkEdgeSet q, (if left then layerOf L e < lo else hi ≤ layerOf L e) →
          e ∈ walkEdgeSet π) := by
    obtain ⟨u, v, p, q, r, he, hp, hq, hr⟩ := project_clip_layers hL₁ hic.le hcd hdj.le π hπ
    have hsub : q.IsSubwalk π := ⟨p, r, he.trans (Walk.append_assoc ..)⟩
    have hcols := renew_support_columns hL₁ q hq
      ⟨le_rfl, mul_le_mul_of_nonneg_right hcd (Int.natCast_nonneg L)⟩
    have hwidth w hw := hCtl.1 w (hsub.support_subset hw) (hcols w hw).1 (hcols w hw).2
    have hcost := ((abs_le.mp (project_controlled_subwalk_cost hCtl hsub hcols)).2).trans hQ₀
    have hcost' : rc η q ≤ M₀ * Q :=
      (project_subwalk_cost_unchanged ha q hsub).trans_le hcost
    refine ⟨u, v, q, project_middleTest_clipped hL hic hdj hcd hV p q r hp hq hr
      (he ▸ hsl π hs) hwidth hcost', ?_, ?_⟩
    · intro k hk hk' _
      rw [he, project_clipped_height p q r hp hr hk hk']
    · exact fun _ he _ => hsub.edges_subset he
  have hconnWidth {u v : Vertex 1} {s : (latticeGraph 1).Walk u v}
      (hs : ∀ w ∈ s.support, |lineOffset t 0 (w - z')| ≤ CD * W') :
      ∀ w ∈ s.support, |lineOffset t 0 (w - z)| ≤ (D - 1) * W := fun w hw =>
    (project_abs_offset_trans t w z' z).trans ((add_le_add (hs w hw) hcenter).trans hW)
  cases left with
  | true =>
    rcases project_restore_left hL₁ hm hc hd hQ' hCD B hB hU hcon hcon' p₁ p₃ hp₁ hp₃
        hx hx' hfa hgb hext hV Cval hval π hπ hfinite with ⟨ha, hs⟩ | h
    · exact hunchanged ha hs
    obtain ⟨k, u, pre, post, s, he, hl, hh, hu, hpre, hpost, hs, hav, hcost, hwidth, hw, hslack⟩ :=
    h
    have hpreSub : pre.IsSubwalk π := ⟨.nil, post, by simpa only [Walk.nil_append] using he⟩
    have hpostSub : p₃.IsSubwalk (p₁.append (p₂.append p₃)) :=
      ⟨p₁.append p₂, .nil, by simp only [Walk.append_nil, Walk.append_assoc]⟩
    have hck : c ≤ k := by linarith only [hcx, hl, hm]
    have hkd : k + 1 ≤ d := (Int.add_one_le_iff.mpr hh).trans (by linarith only [hxd, hm])
    have huc : c * L ≤ u.1 := (mul_le_mul_of_nonneg_right hck (Int.natCast_nonneg L)).trans hu
    obtain ⟨u, v, p, q, r, hclip, hp, hq, hr, hWclip, hQclip⟩ := project_clip_splice hL₁ pre s p₃
      hpre hs hp₃ hw hic.le hdj.le hcd hck hxd (hcx.trans hco) hkd huc
      (mul_le_mul_of_nonneg_right hxd (Int.natCast_nonneg L)) hpreSub hpostSub hCtl hwit
      (project_subwalk_cost_unchanged hav) (project_subwalk_cost_of_layers hp₃ (Or.inr (by linarith
      only [hm])))
      hcost (hconnWidth hwidth)
    have hs₃ := hs.append (by linarith only [hh, hm] : k ≤ xr) hd.le hp₃
    refine ⟨u, v, q, project_middleTest_clipped hL hic hdj hcd hV p q r hp hq hr
      (hclip ▸ hsl _ hslack) hWclip (hQclip.trans hQ), ?_, ?_⟩
    · intro l hc hd hl'
      have hlk : l ≤ k := hl'.trans hl
      rw [← project_clipped_height p q r hp hr hc hd, ← hclip, he,
        project_cutHeight_append_left _ _ hs₃ hlk, project_cutHeight_append_left _ _ hpost hlk]
    · intro e heq hle
      have hh' : e ∈ walkEdgeSet (p.append (q.append r)) := by
        simp only [approach_walkEdgeSet_append, mem_union]
        exact Or.inr (Or.inl heq)
      rw [← hclip, approach_walkEdgeSet_append, mem_union] at hh'
      rw [he, approach_walkEdgeSet_append, mem_union]
      exact Or.inl (hh'.resolve_right fun he' =>
        (not_lt_of_ge ((project_walkEdgeSet_layer_bounds hs₃ he').1)) (hle.trans_le hl))
  | false =>
    rcases project_restore_right hL₁ hm hc hd hQ' hCD B hB hU hcon hcon' p₁ p₃ hp₁ hp₃
        hx hx' hfa hgb hext hV Cval hval π hπ hfinite with ⟨ha, hs⟩ | h
    · exact hunchanged ha hs
    obtain ⟨k, u, pre, post, s, he, hl, hh, hu, hpre, hpost, hs, hav, hcost, hwidth, hw, hslack⟩ :=
    h
    have hpreSub : p₁.IsSubwalk (p₁.append (p₂.append p₃)) := ⟨.nil, p₂.append p₃, by simp⟩
    have hpostSub : post.IsSubwalk π := ⟨pre, .nil, by simpa only [Walk.append_nil] using he⟩
    have hck : c ≤ k := by linarith only [hcx, hl, hm]
    have hkd : k + 1 ≤ d := (Int.add_one_le_iff.mpr hh).trans (by linarith only [hxd, hm])
    have hud : u.1 ≤ d * L := hu.trans (mul_le_mul_of_nonneg_right hkd (Int.natCast_nonneg L))
    obtain ⟨u, v, p, q, r, hclip, hp, hq, hr, hWclip, hQclip⟩ := project_clip_splice hL₁ p₁ s post
      hp₁ hs hpost hw hic.le hdj.le hcd hcx hkd hck (hco.trans hxd)
      (mul_le_mul_of_nonneg_right hcx (Int.natCast_nonneg L)) hud hpreSub hpostSub hwit hCtl
      (project_subwalk_cost_of_layers hp₁ (Or.inl (by linarith only [hm])))
      (project_subwalk_cost_unchanged hav) hcost (hconnWidth hwidth)
    have h₁s := hp₁.append hc.le (by linarith only [hl, hm] : xl ≤ k + 1) hs
    refine ⟨u, v, q, project_middleTest_clipped hL hic hdj hcd hV p q r hp hq hr
      (hclip ▸ hsl _ hslack) hWclip (hQclip.trans hQ), ?_, ?_⟩
    · intro l hc hd hl'
      have hlk : k + 1 ≤ l := (Int.add_one_le_iff.mpr hh).trans hl'
      rw [← project_clipped_height p q r hp hr hc hd, ← hclip, Walk.append_assoc, he,
        project_cutHeight_append_right _ _ h₁s hlk, project_cutHeight_append_right _ _ hpre hlk]
    · intro e heq hle
      have hh' : e ∈ walkEdgeSet (p.append (q.append r)) := by
        simp only [approach_walkEdgeSet_append, mem_union]
        exact Or.inr (Or.inl heq)
      rw [← hclip, Walk.append_assoc, approach_walkEdgeSet_append, mem_union] at hh'
      rw [he, approach_walkEdgeSet_append, mem_union]
      exact Or.inr (hh'.resolve_left fun he' =>
        (not_lt_of_ge ((Int.add_one_le_iff.mpr hh).trans hle))
          (project_walkEdgeSet_layer_bounds h₁s he').2)

end

end FPPCurvature
