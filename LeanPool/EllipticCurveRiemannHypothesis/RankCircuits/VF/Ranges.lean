/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Region
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Ordering of the precision scales -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

theorem gS_brisk : gS < brisk := by trop
theorem brisk_pin : brisk < pin := by trop
theorem mist_gS : mist < gS := by trop

variable (z : Archive)

theorem pin_d : pin ≤ z.main.d := by trop
theorem pin_G : pin ≤ z.main.G := by trop
theorem brisk_G : brisk ≤ z.main.G := brisk_pin.le.trans (pin_G z)
theorem gS_G : gS ≤ z.main.G := gS_brisk.le.trans (brisk_G z)

theorem edge_v {G g : Scale} (h : g ≤ G) :
    g.v ≼ (G.res g.v).val ∧ (G.res g.v).val ≼ g.v := by
  trop -triggers only [Scale.res_approx (show G.Mod g.v from h),g.two_le,G.two_le]

section
theorem pin_f : pin ≤ z.vf.f :=
  QS_strictMono.monotone (by decide : 30000000 ≤ 40000001)

theorem f_r : z.vf.f ≤ z.main.r :=
  QS_strictMono.monotone (by decide : 40000001 ≤ 300000000)

theorem f_h : z.vf.f ≤ z.main.h :=
  QS_strictMono.monotone (by decide : 40000001 ≤ 400000000)

theorem f_u : z.vf.f ≤ z.main.u :=
  QS_strictMono.monotone (by decide : 40000001 ≤ 200000000)

theorem f_G : z.vf.f ≤ z.main.G :=
  by trop

end

namespace Region

variable {z} {a : Flank} (r : Region z a)

theorem base_pin : pin.Mod r.base.val ∧ pin.Mod r.base.val⁻¹ ∧
    r.unit ≼ r.base.val ∧ r.base.val ≼ r.unit := by
  have e := Scale.res_approx (r.unit_ok.2.1.mono (pin_G z))
  change r.unit =ₐ[_] r.base.val at e
  trop -triggers only [e,r.unit_ok,pin_G z]

theorem slot_f : r.slot.Good z.vf.f := by
  trop -triggers only [r.slot_good,pin_f z]

theorem geometry :
    r.slot.self ≺ₐ[brisk.v] r.unit ∧
    r.slot.mu * r.slot.nu ≺ₐ[brisk.v] r.unit ∧
    allowance r.slot ≺ Q 4300 * r.unit ∧
    r.unit ≺ₐ[brisk.v] r.s.nu * hiSlot.mu ∧
    wickRatio * r.slot.nu ≤ r.unit := by
  cases a
  · simp only [slot,unit]
    trop [r.low]
  · simp only [slot,unit]; trop [r.low]

theorem tax_small : z.vf.tax r.slot ≺ₐ[brisk.v] r.unit := by
  rw [z.vf.tax_eq]
  trop -triggers only [r.geometry.1,z.vf.K_bounds]

end Region
end OAI.NumberTheory.RankCircuits.VF
