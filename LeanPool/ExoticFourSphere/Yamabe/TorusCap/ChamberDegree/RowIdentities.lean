/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.ChamberDegree.RowFlagConditions
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TraceInterface
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TraceInterfaceMotion
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.LowModeAnalysis.CubicZero

/-! Support condition in relation to weak and flag exterior test rows.
Continuity of flag test over the chamber. -/

namespace ExoticFourSphere

public section
noncomputable section

namespace Yamabe.TorusCap.ChamberDegree
open Yamabe.Monopole Chambers

theorem supported_iff (t : TorusAngles) (u : TangentialTrace) :
    Supported t u ↔
      weakRow t u = 0 ∧
      0 ≤ lowModeCubic (TangentialTrace.transverseProjection t (u - referenceTrace t))
        (TangentialTrace.spinorProjection t (u - referenceTrace t)) := by
  rw [weakRow, weakLin_apply]
  constructor
  · rintro ⟨hn, hl, hx, hc⟩
    exact ⟨Prod.ext hn (Prod.ext hl hx), hc⟩
  · rintro ⟨h, hc⟩
    obtain ⟨hn, r⟩ := Prod.ext_iff.mp h
    obtain ⟨hl, hx⟩ := Prod.ext_iff.mp r
    exact ⟨hn, hl, hx, hc⟩

theorem supported_iff_weakRow {t : TorusAngles} (hn : t.res = ∅) (u : TangentialTrace) :
    Supported t u ↔ weakRow t u = 0 := by
  have := LowModes.subsingleton_spinorSpace hn
  rw [supported_iff, Subsingleton.elim (TangentialTrace.spinorProjection t _) 0, Submodule.coe_zero,
    lowModeCubic_zero_right, and_iff_left le_rfl]

theorem supported_of_flagRow (c : Chamber) {t : TorusAngles} (ht : t ∈ c.cell)
    {u : TangentialTrace} (hu : flagRow c t u = 0) : Supported t u := by
  rw [flagRow_apply] at hu
  obtain ⟨hWeak, r⟩ := Prod.ext_iff.mp hu
  obtain ⟨hw, hz⟩ := Prod.ext_iff.mp r
  exact (supported_iff ..).2 ⟨hWeak, ge_of_eq <| lowModeCubic_low_eq_zero ht
    (TangentialTrace.transverseProjection t _).property (TangentialTrace.spinorProjection t
        _).property hz hw⟩

theorem continuousOn_reject (c : Chamber) :
    ContinuousOn (fun t => reject c t) c.cell := by
  simp only [reject_eq]
  exact TangentialTrace.continuousOn_reject c

end Yamabe.TorusCap.ChamberDegree

end

end

end ExoticFourSphere
