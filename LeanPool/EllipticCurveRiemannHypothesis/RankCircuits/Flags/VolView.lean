/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.View

/-!
# A legal regularized volume unit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable (V) {g : Scale}

/-- The unit `max V.dim (G.res G.v⁻¹)`. -/
def volumeUnit := max V.dim (G.res G.v⁻¹)

@[legal] theorem legal_volumeUnit : Legal (@volumeUnit G κ C) := by unfold volumeUnit; legal

theorem volumeUnit_pos : 0 < V.volumeUnit := by unfold volumeUnit; rtrop

theorem dim_le_volumeUnit : V.dim ≤ V.volumeUnit := le_max_left ..

theorem volumeUnit_eq (h : G.res G.v⁻¹ ≤ V.dim) : V.volumeUnit = V.dim :=
  max_eq_left h

/-- The view of `V` at scale `g ≤ G` with unit `V.volumeUnit`, which is positive and at least
`V.dim`. -/
abbrev volView (g : Scale) (l : g ≤ G) : C.View g :=
  ⟨V,V.volumeUnit,V.volumeUnit_pos,by
    have n : 0 ≤ V.dim / V.volumeUnit := div_nonneg V.dim_nonneg V.volumeUnit_pos.le
    have u := (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit
    rtrop,l⟩

@[legal] theorem legal_volView : Legal (fun V : C.Obj => V.volView g) := by unfold volView; legal

theorem mass_volView (l : g ≤ G) (h : V.volumeUnit = V.dim) :
    (V.volView g l).mass = 1 := by
  rw [Arena.Obj.mass_eq,Chart.read,Chart.rel]
  change g.res (V.dim / V.volumeUnit).val = 1
  rw [← h,div_self V.volumeUnit_pos.ne']; rtrop

end OAI.NumberTheory.RankCircuits.HX.Obj
