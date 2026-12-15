/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Direction.Defs
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric

/-! # A strip route through a boundary contact label -/

public section

open IsotropicVariance IsotropicVariance.Paper Set
open scoped ENNReal

namespace FPPFluctuations.BoundJ

open Strip Direction

/-- Concatenating two near-optimal curves through a contact label gives a route
from the first source whose excess cost is at most `(1 + 2 * M) * h + 1`. -/
theorem boundary_exists_route {m M h c R : ℝ} (Fr : Frame m M) {p : ℤ × ℤ}
    (hp : Fr.IsContact h c p) (hR : (1 + 2 * M) * h + 1 ≤ Real.sqrt R) :
    ∃ γ : RectifiableCurve (Pt 1), IsStripRoute M Fr.σ Fr.n Fr.a (Real.sqrt R) γ ∧
      γ.toFun (1 / 2) = label p := by
  obtain ⟨α, ha0, ha1, haS, haC⟩ :=
    Gate.exists_curve_le Fr (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a)
      hp.1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hlt : (⨅ y : terminal Fr.n, Fr.d (label p) y) < Fr.V (label p) + 1 / 2 :=
    lt_add_of_pos_right _ (by norm_num)
  let : Nonempty (terminal Fr.n) := ⟨⟨pt Fr.n 0, rfl⟩⟩
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hlt
  have hyS : (y : Pt 1) ∈ strip Fr.n := by
    have he : Pt.lon (y : Pt 1) = Fr.n := y.property
    exact ⟨by rw [he]; exact zero_le_one.trans Fr.one_le_n, he.le⟩
  obtain ⟨β, hb0, hb1, hbS, hbC⟩ :=
    Gate.exists_curve_le Fr hp.1 hyS (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨γ, hg0, hg1, hgL, hgR, hgC⟩ := Gate.exists_concat (m := m) (M := M)
    α β (ha1.trans hb0.symm)
  refine ⟨γ, ⟨hg0.trans ha0, hg1.trans hb1 ▸ y.property, ?_, ?_⟩, ?_⟩
  · intro t ht
    by_cases h : t ≤ 1 / 2
    · rw [hgL t ⟨ht.1, h⟩]
      exact haS _ ⟨by linarith only [ht.1], by linarith only [h]⟩
    · have h' := (le_of_not_ge h)
      rw [hgR t ⟨h', ht.2⟩]
      exact hbS _ ⟨by linarith only [h'], by linarith only [ht.2]⟩
  · rw [← ENNReal.ofReal_toReal (Gate.cost_ne_top Fr γ)]
    apply ENNReal.ofReal_le_ofReal
    change Gate.curveCost Fr γ ≤ Fr.Fa + Real.sqrt R
    rw [(hgC Fr).1]
    have hcontact := Fr.A_add_V_le_of_isContact hp
    change Gate.curveCost Fr α ≤ Fr.A (label p) + 1 / 4 at haC
    linarith only [haC, hbC, hy, hcontact, hR]
  · rw [hgL _ ⟨by norm_num, le_rfl⟩, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ha1]

end FPPFluctuations.BoundJ
