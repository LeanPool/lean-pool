/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Finiteness
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Exterior infima and the comparison between constrained and full layered values. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped ENNReal

section

variable {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b c d : ℤ} {f g : ℤ → EReal} {ω : Config 1}

local notation "rc" => reducedCost μ t (deriv (slopeCost μ) t) ω
local notation "V" => layeredValue μ t L a b f g ω
local notation "A" => arrivalValue μ t L a f c ω
local notation "B" => continuationValue μ t L b g d ω

private theorem project_exists_layered (ω : Config 1) (hL : 2 ≤ L) {i j : ℤ} (hij : i < j) (u v :
  ℤ) :
    Nonempty (OptionsLayerWalk L i j u v) := by
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp (layeredTime_lt_top hL hij ω u v)
  obtain ⟨hp, _⟩ := iInf_lt_iff.mp hp
  exact ⟨⟨p, hp⟩⟩

private theorem project_finite_end_prices (hV : V ≠ ⊤ ∧ V ≠ ⊥) :
    ∃ u v : ℤ, (f u ≠ ⊤ ∧ f u ≠ ⊥) ∧ (g v ≠ ⊤ ∧ g v ≠ ⊥) := by
  have h : V < ⊤ := lt_top_iff_ne_top.mpr hV.1
  unfold layeredValue at h
  obtain ⟨u, h⟩ := iInf_lt_iff.mp h
  obtain ⟨v, h⟩ := iInf_lt_iff.mp h
  obtain ⟨p, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hp, h⟩ := iInf_lt_iff.mp h
  have hf := approach_price_ne_bot_left p hp hV.2
  have hg := approach_price_ne_bot_right p hp hV.2
  have htop := approach_prices_finite p hf hg h.ne
  exact ⟨u, v, ⟨htop.1, hf⟩, ⟨htop.2, hg⟩⟩

theorem project_arrivalValue_le {u y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a u) (cutSite L c y))
    (hp : IsLayeredWalk L a c p) : A y ≤ f u + (rc p : EReal) :=
  iInf_le_of_le u (iInf_le_of_le p (iInf_le _ hp))

theorem project_continuationValue_le {v y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L d y) (cutSite L b v))
    (hp : IsLayeredWalk L d b p) : B y ≤ (rc p : EReal) + g v :=
  iInf_le_of_le v (iInf_le_of_le p (iInf_le _ hp))

private theorem project_arrival_iInf (y : ℤ) :
    A y = ⨅ p : (u : ℤ) × OptionsLayerWalk L a c u y, f p.1 + (rc p.2.val : EReal) := by
  rw [iInf_sigma]
  unfold arrivalValue
  congr 1
  funext x
  symm
  exact options_walk_iInf (fun p => f x + (rc p : EReal))

private theorem project_continuation_iInf (y : ℤ) :
    B y = ⨅ p : (v : ℤ) × OptionsLayerWalk L d b y v, (rc p.2.val : EReal) + g p.1 := by
  rw [iInf_sigma]
  unfold continuationValue
  congr 1
  funext x
  symm
  exact options_walk_iInf (fun p => (rc p : EReal) + g x)

/-- Finiteness of the full layered problem forces finite arrival and continuation prices
at every height on any strictly interior cut. -/
theorem project_exterior_values_finite (hL : 2 ≤ L) (hac : a < c) (hcb : c < b)
    (hV : V ≠ ⊤ ∧ V ≠ ⊥) (y : ℤ) :
    (A y ≠ ⊤ ∧ A y ≠ ⊥) ∧
      (continuationValue μ t L b g c ω y ≠ ⊤ ∧ continuationValue μ t L b g c ω y ≠ ⊥) := by
  obtain ⟨u, v, hfu, hgv⟩ := project_finite_end_prices hV
  obtain ⟨⟨p, hp⟩⟩ := project_exists_layered ω hL hac u y
  obtain ⟨⟨q, hq⟩⟩ := project_exists_layered ω hL hcb y v
  refine ⟨⟨ne_top_of_le_ne_top (EReal.add_ne_top hfu.1 (EReal.coe_ne_top _))
      (project_arrivalValue_le p hp), ?_⟩,
    ⟨ne_top_of_le_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hgv.1)
      (project_continuationValue_le q hq), ?_⟩⟩
  · have hlower : V ≤ A y + ((rc q + (g v).toReal : ℝ) : EReal) := by
      rw [project_arrival_iInf, options_iInf_add_coe]
      refine le_iInf fun ⟨u', p'⟩ => (approach_layeredValue_le (p'.val.append q)
        (p'.property.append hac.le hcb.le hq)).trans_eq ?_
      rw [pricedCost, reducedCost_append, EReal.coe_add, EReal.coe_add,
        EReal.coe_toReal hgv.1 hgv.2]
      simp only [add_assoc]
    intro hbot
    rw [hbot, EReal.bot_add, le_bot_iff] at hlower
    exact hV.2 hlower
  · have hlower : V ≤ (continuationValue μ t L b g c ω y) +
        (((f u).toReal + rc p : ℝ) : EReal) := by
      rw [project_continuation_iInf, options_iInf_add_coe]
      refine le_iInf fun ⟨v', q'⟩ => (approach_layeredValue_le (p.append q'.val)
        (hp.append hac.le hcb.le q'.property)).trans_eq ?_
      rw [pricedCost, reducedCost_append, EReal.coe_add, EReal.coe_add,
        EReal.coe_toReal hfu.1 hfu.2]
      ac_rfl
    intro hbot
    rw [hbot, EReal.bot_add, le_bot_iff] at hlower
    exact hV.2 hlower

/-- Substituting optimal exterior prices leaves the priced middle walk bounded below by the
full layered value. -/
theorem project_layeredValue_le_priced_middle (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {y z : ℤ} (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L d z))
    (hq : IsLayeredWalk L c d q) (ha : A y ≠ ⊥) (hb : B z ≠ ⊥) :
    V ≤ A y + (rc q : EReal) + B z := by
  rw [project_arrival_iInf] at ha
  rw [project_continuation_iInf] at hb
  rw [project_arrival_iInf, project_continuation_iInf, options_iInf_add_coe,
    options_add_iInf_of_ne_bot _ _ _ hb]
  · refine le_iInf fun ⟨u, p⟩ => le_iInf fun ⟨v, s⟩ =>
      (approach_layeredValue_le (p.val.append (q.append s.val))
        (IsLayeredWalk.append hac (hcd.trans hdb) p.property (IsLayeredWalk.append hcd hdb hq
        s.property))).trans_eq ?_
    rw [pricedCost, reducedCost_append, reducedCost_append, EReal.coe_add, EReal.coe_add]
    simp only [add_assoc]
  · rw [← options_iInf_add_coe]
    exact EReal.add_ne_bot_iff.mpr ⟨ha, EReal.coe_ne_bot _⟩

end

end FPPCurvature
