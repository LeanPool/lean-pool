/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Positions
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability of road cuts and their positions

Only the underlying measurable
road rule is used; no arbitrary sigma algebra is put on the walk subtype.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

/-- Borel measurable structure on the Euclidean plane. -/
local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {R : Ω → ParametrizedWalk}

theorem measurable_cutParameter (hR : Measurable (fun q => (R q).val)) (t : ℝ) :
    Measurable (fun q => cutParameter (R q) t) := by
  apply measurable_of_Iic
  intro u
  have he : (fun q => cutParameter (R q) t) ⁻¹' Iic u =
      {q | t ≤ (R q).val.2 u} := by
    ext q
    exact cutParameter_le_iff (R q) t u
  rw [he]
  exact measurableSet_le measurable_const
    ((continuous_eval_const u).measurable.comp (measurable_snd.comp hR))

theorem measurable_walkVertex (hR : Measurable (fun q => (R q).val))
    {k : Ω → ℤ} (hk : Measurable k) : Measurable (fun q => (R q).val.1 (k q)) := by
  have he : Measurable (fun p : (ℤ → ℤ × ℤ) × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact he.comp ((measurable_fst.comp hR).prodMk hk)

theorem measurable_walkPoint (hR : Measurable (fun q => (R q).val))
    {u : Ω → ℝ} (hu : Measurable u) : Measurable (fun q => walkPoint (R q) (u q)) := by
  have hf : Measurable (fun q => ⌊u q⌋) := Int.measurable_floor.comp hu
  have hc : Measurable (fun q => u q - (⌊u q⌋ : ℤ)) :=
    hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  have hv := (measurable_of_countable toPlane).comp (measurable_walkVertex hR hf)
  have hw := (measurable_of_countable toPlane).comp
    (measurable_walkVertex hR (hf.add_const 1))
  exact ((measurable_const.sub hc).smul hv).fun_add (hc.smul hw)

theorem measurable_cutPoint (hR : Measurable (fun q => (R q).val)) (t : ℝ) :
    Measurable (fun q => walkPoint (R q) (cutParameter (R q) t)) :=
  measurable_walkPoint hR (measurable_cutParameter hR t)

end AhlbergHoffman.Strict.Roads
