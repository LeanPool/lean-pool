/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: based on seed Archive.Record, new layout. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.Index
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.PNT
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Field
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Bands
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Pack

/-! # Ambient data and parameters for a job -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square

/-- Fixed archive foundations. -/
structure Filing where
  /-- The environment `EC.Env` underlying the filing. -/
  E : EC.Env
  effective : PNT.Effective
  /-- The nonempty index object whose cardinality is even. -/
  Spect : Obj.{0}
  [indices : HIdx Spect]
  [nonempty : Nonempty Spect]
  even : Even (hcard Spect)
  spect_mod : gS.Mod (hlog (hcard Spect))
  /-- The calibrated staff of the station field for `E`. -/
  staff : Staff E
  /-- A hyperreal constant `K0`, at least `1` and bounded by `1` in order of magnitude. -/
  K0 : ℝˢ
  bound_K0 : 1 ≤ K0 ∧ K0 ≼ 1

namespace Filing
attribute [instance] indices nonempty
attribute [trop_trigger hlog] spect_mod

variable (z : Filing)

/-- The field of the environment `z.E`. -/
abbrev k := field z.E
/-- The job of the environment `z.E`. -/
abbrev job := Igneous.job z.E
/-- The ambient data assembled from the field, kit and base field of `z`. -/
abbrev ambient : Ambient where
  k := z.k
  kit := z.staff.kit
  complex := by
    have h := field_complex z.E
    standardize with h; exact h
  K0 := z.K0
  bound_K0 := z.bound_K0

@[trop_trigger NF.kitCost] theorem kit_mod :
    (QS 200).Mod (z.k.kitCost z.staff.kit) := z.staff.kit_mod

-- For this one, explicit `trop [z.rd_mod]` when needed, as
-- `z.k` depends only on `z.E`.
theorem rd_mod : (QS 200).Mod z.k.rd := z.staff.rd_mod

/-- The parameters for a camp and label type `L`, with their fitting conditions. -/
abbrev paramsAt (s : Camp) (L : Obj.{0}) [HFinite L] [Nonempty L] : Params where
  toAmbient := z.ambient
  toSettings := s.settings z.E L
  fits := {
    log_dg := show s.u.Mod (hlog z.k.dg) from by cases s; trop
    rd := show s.u.Mod z.k.rd from by cases s; trop [z.rd_mod]
    kit := show s.u.Mod (z.k.kitCost z.staff.kit) from by cases s; trop
    ram := fun p h => s.bad_mem z.E p (z.staff.ram _ h)
  }

/-- Lane layout of the final archive. -/
abbrev lanes := z.Spect ×ᵢ (Active z.E ×ᵢ Pack z.E)

/-- The parameters for the main camp with the lanes of `z`. -/
abbrev params := z.paramsAt .main z.lanes

theorem spect_card :
    1 ≤ (hcard z.Spect : ℝˢ) ∧ (hcard z.Spect : ℝˢ) ≤ Cloud 680000000 :=
  Ramp.card_limits_step _ _ (by unfold Ramp.info; trop [z.spect_mod])

instance : Testable z.Spect := by
  rw [testable_iff_card]; trop [z.spect_card]

example : Testable z.lanes := inferInstance

theorem lanes_card : (hcard z.lanes : ℝˢ) ≤ Cloud 640000000 := by
  rw [lanes,card_prod,card_prod]
  trop [z.spect_card, active_card z.E, pack_card z.E]

end Filing
end OAI.NumberTheory.RankCircuits
