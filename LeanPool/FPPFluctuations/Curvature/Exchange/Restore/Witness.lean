/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! The center test controls the unchanged tails and the two witness anchors of restoration. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An approaching witness satisfies the support and motion estimates of the original sample's
center test as soon as its cost and center displacement fit the radius scales. -/
theorem restore_witness_center {L d : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r D₁ : ℝ) (pr : LayerProblem) (o : Site) (z : RSample)
    (π : Cls → FullWalk L pr.m) {ρQ ρW : ℝ}
    (ho : o.1 ≤ pr.m) (hW : 0 < scaleW μ r t)
    (hQ' : ρQ ≤ scaleR μ r t) (hW' : ρW ≤ scaleW μ r t)
    (hπ : IsApproachWitness μ t L d pr o ρQ ρW z π)
    (hc : CenterBound μ t L d pr o r D₁ z) (J : Cls)
    (hM : levelMin μ t L pr J (primaryField z) ≠ ⊤) :
    let U := scaledU (siteVertex L d o) r
    let Y := scaledY μ t (siteVertex L d o) r
    (π J).y₀ ∈ pr.grp J ∧
    (∀ x ∈ (π J).walk.support, |U x| ≤ 8 → |Y x| ≤ D₁) ∧
    (∀ a b : ℤ,
      |U (cutPoint L a (π J).walk)| ≤ 8 → |U (cutPoint L b (π J).walk)| ≤ 8 →
      ∀ v : ℝ, v ≤ 1 →
      |U (cutPoint L b (π J).walk) - U (cutPoint L a (π J).walk)| ≤ v →
      |Y (cutPoint L b (π J).walk) - Y (cutPoint L a (π J).walk)| ≤
        D₁ * (v + L / r) ^ (1 / 20 : ℝ)) := by
  dsimp only
  have hcost := (hπ.1 J).1.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hQ') _)
  have hcU : scaledU (siteVertex L d o) r (cutPoint L o.1 (π J).walk) = 0 := by
    rw [sep_cutPoint_eq hL _ (Int.natCast_nonneg _) (by exact_mod_cast ho),
      sep_scaledU_cutSite, sub_self, Int.cast_zero, zero_mul, zero_div]
  have hcY : |scaledY μ t (siteVertex L d o) r (cutPoint L o.1 (π J).walk)| ≤ 1 := by
    rw [scaledY, abs_div, abs_of_pos hW, div_le_one hW]
    exact (hπ.1 J).2.trans hW'
  obtain ⟨hheight, _, hmotion⟩ := hc J (π J) hcost ⟨o.1, by rw [hcU, abs_zero]; norm_num, hcY⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    simp only [fullValue, arrival, ite_eq_right hn, EReal.top_add_coe] at hcost
    exact (not_le_of_gt (EReal.add_lt_top hM (EReal.coe_ne_top _))) hcost
  · intro x hx hu
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    exact hheight n hn hu
  · intro a b ha hb v hv htime
    exact hmotion _ _ (sep_cutIndex_le_length _ _) (sep_cutIndex_le_length _ _) ha hb v hv htime

end FPPCurvature
