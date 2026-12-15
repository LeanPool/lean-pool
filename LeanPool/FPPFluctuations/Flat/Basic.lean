/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import Mathlib.Probability.IdentDistrib
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation

/-! # Transverse stationarity of the free-terminal strip cost -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory
open FPPFluctuations.Strip FPPFluctuations.Shift
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flatRV_eq_comp_shiftBy (X : Setting.{u} 1) (M n a : ℝ) :
    flatRV X M n a = flatRV X M n 0 ∘ X.act (Proofs.Gain.shiftBy (pt 0 a)) := by
  let v := pt 0 a
  have hv : Pt.lon v = 0 := rfl
  let e : terminal n ≃ terminal n :=
    (Equiv.addRight v).subtypeEquiv fun x => by
      change Pt.lon x = n ↔ Pt.lon (x + v) = n
      rw [Pt.lon_add, hv, add_zero]
  have hstart : pt 0 0 + v = pt 0 a := by
    have hzero : pt 0 0 = 0 := by simp [pt, Pt.mk]
    rw [hzero, zero_add]
  funext ω
  change (⨅ y : terminal n, stripDist M (X.ρ ω) n (pt 0 a) y) =
    ⨅ y : terminal n, stripDist M (X.ρ (X.act (Proofs.Gain.shiftBy v) ω)) n (pt 0 0) y
  rw [← e.iInf_comp (g := fun y : terminal n => stripDist M (X.ρ ω) n (pt 0 a) y)]
  refine iInf_congr fun y => ?_
  change (e1Slab 0 n).passTime M (X.ρ ω) (pt 0 a) ((y : Pt 1) + v) =
    (e1Slab 0 n).passTime M (X.ρ (X.act (Proofs.Gain.shiftBy v) ω)) (pt 0 0) y
  rw [Proofs.Gain.e1Slab_passTime_translate hv 0 n M (Proofs.Gain.ρ_act_shiftBy X v ω),
    hstart]

/-- Transverse stationarity of `F` in law (used at l.428 and l.800). -/
theorem identDistrib_flatRV (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a : ℝ) (hn : 1 ≤ n) :
    ProbabilityTheory.IdentDistrib (flatRV X M n a) (flatRV X M n 0) X.P X.P := by
  have hmp := X.measurePreserving_act _ (Proofs.Gain.isProperRigidMotion_shiftBy (pt 0 a))
  have hF : ProbabilityTheory.HasLaw (flatRV X M n 0) (Measure.map (flatRV X M n 0) X.P) X.P :=
    ⟨measurable_flatRV X hm hX n 0 hn, rfl⟩
  rw [flatRV_eq_comp_shiftBy]
  exact (hF.comp hmp.hasLaw).identDistrib hF

end FPPFluctuations.Flat
