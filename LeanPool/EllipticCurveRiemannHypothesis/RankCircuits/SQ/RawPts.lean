/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.VolView

/-! # Points and normalised distances of a flag's views -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open Growth NSA Arena

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

open scoped Classical in
/-- Regularized probability, finest view. -/
abbrev unitView (V : C.Obj) : C.View G := V.volView G le_rfl

open scoped Classical in
@[legal] theorem legal_unitView : Legal (@unitView G κ C) := by unfold unitView; legal

variable (V)

open scoped Classical in
theorem carrier_unitView : V.unitView.carrier = V := rfl
open scoped Classical in
theorem unit_unitView : V.unitView.unit = V.volumeUnit := rfl

open scoped Classical in
theorem read_unitView (x) : V.unitView.read x = x / V.volumeUnit := by
  rw [Chart.read, Chart.rel, V.unit_unitView]
  rw [Scale.res_val]

open scoped Classical in
theorem mass_unitView : V.unitView.mass = V.dim / V.volumeUnit := by
  rw [Arena.Obj.mass_eq, V.read_unitView]

open scoped Classical in
theorem mass_unitView_le : V.unitView.mass ≤ 1 := by
  rw [V.mass_unitView]
  exact (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit

namespace Flag

variable {V} (X Y : V.Flag)
variable {a : ℝˢ}

open scoped Classical in
/-- The point of `X` in the fine view of `V`. -/
abbrev finePt := V.fine.project X X.fits_same

open scoped Classical in
@[legal] theorem legal_finePt : Legal (@finePt G κ C) := by unfold finePt; legal

open scoped Classical in
/-- The distance in the fine view between the points of `X` and `Y`. -/
@[trop_unfold] abbrev d := X.finePt.d Y.finePt
open scoped Classical in
@[cash_rule] theorem d_def : X.d Y = X.finePt.d Y.finePt := rfl
open scoped Classical in
@[legal] theorem legal_d : Legal (@d G κ C) := by unfold d; legal

open scoped Classical in
/-- The `owe` between the fine points of `X` and `Y`. -/
@[trop_unfold] abbrev owe := X.finePt.owe Y.finePt
open scoped Classical in
@[cash_rule] theorem owe_def (a) : X.owe Y a = X.finePt.owe Y.finePt a := rfl
open scoped Classical in
@[legal] theorem legal_owe : Legal (@owe G κ C) := by unfold owe; legal

open scoped Classical in
/-- The tail between the fine points of `X` and `Y`. -/
@[trop_unfold] abbrev tail := X.finePt.tail Y.finePt
open scoped Classical in
@[cash_rule] theorem tail_def (a) : X.tail Y a = X.finePt.tail Y.finePt a := rfl
open scoped Classical in
@[legal] theorem legal_tail : Legal (@tail G κ C) := by unfold tail; legal

open scoped Classical in
/-- The norm of the fine point of `X`. -/
@[trop_unfold] abbrev norm := X.finePt.norm
open scoped Classical in
@[cash_rule] theorem norm_def : X.norm = X.finePt.norm := rfl
open scoped Classical in
@[legal] theorem legal_norm : Legal (@norm G κ C) := by unfold norm; legal

open scoped Classical in
theorem finePt_zero : (0 : V.Flag).finePt = 0 := V.fine.project_zero

open scoped Classical in
theorem finePt_const (m : G.Mod a) : (V.const a m).finePt = V.fine.const (G.res a) :=
  V.fine.project_const m

open scoped Classical in
theorem finePt_inf : (X ⊓ Y).finePt = X.finePt ⊓ Y.finePt :=
  V.fine.project_inf X.fits_same Y.fits_same

open scoped Classical in
theorem finePt_sup : (X ⊔ Y).finePt = X.finePt ⊔ Y.finePt :=
  V.fine.project_sup X.fits_same Y.fits_same

open scoped Classical in
theorem finePt_add : (X + Y).finePt = X.finePt + Y.finePt :=
  V.fine.project_add X.fits_same Y.fits_same

open scoped Classical in
theorem finePt_scale (m : G.Mod a) :
    (X.scale a m).finePt = G.res a • X.finePt :=
  V.fine.project_scale X.fits_same m

open scoped Classical in
theorem finePt_shift (m : G.Mod a) :
    (X.shift a m).finePt = X.finePt.shift (G.res a) :=
  V.fine.project_shift X.fits_same m

open scoped Classical in
theorem finePt_seg (m : G.Mod a) :
    (X.seg Y a).finePt = X.finePt.seg Y.finePt (G.res a) :=
  V.fine.project_seg X.fits_same Y.fits_same m

open scoped Classical in
theorem finePt_clip (m : G.Mod a) (n : 0 ≤ a) :
    (X.clip a m).finePt = X.finePt.clip (G.res a) :=
  V.fine.project_clip X.fits_same m n

open scoped Classical in
theorem finePt_mono : Monotone (@finePt G κ C V) :=
  fun _ _ => V.fine.project_mono

open scoped Classical in
theorem box.finePt {X : V.Flag} (h : X.box a) (m : G.Mod a) :
    X.finePt.box (G.res a) :=
  V.fine.box_project m h

open scoped Classical in
/-- The point of `X` in the unit view of `V`. -/
abbrev unitPt := V.unitView.project X X.fits_same

open scoped Classical in
@[legal] theorem legal_unitPt : Legal (@unitPt G κ C) := by unfold unitPt; legal

open scoped Classical in
/-- The normalised distance between the unit points of `X` and `Y`. -/
@[trop_unfold] abbrev nd := X.unitPt.d Y.unitPt
open scoped Classical in
@[cash_rule] theorem nd_def : X.nd Y = X.unitPt.d Y.unitPt := rfl
open scoped Classical in
@[legal] theorem legal_nd : Legal (@nd G κ C) := by unfold nd; legal

open scoped Classical in
/-- The normalised distance `d₁` between the unit points of `X` and `Y`. -/
@[trop_unfold] abbrev nd₁ := X.unitPt.d₁ Y.unitPt
open scoped Classical in
@[cash_rule] theorem nd₁_def : X.nd₁ Y = X.unitPt.d₁ Y.unitPt := rfl
open scoped Classical in
@[legal] theorem legal_nd₁ : Legal (@nd₁ G κ C) := by unfold nd₁; legal

open scoped Classical in
/-- The pairing between the unit points of `X` and `Y`. -/
@[trop_unfold] abbrev npair := X.unitPt.pair Y.unitPt
open scoped Classical in
@[cash_rule] theorem npair_def : X.npair Y = X.unitPt.pair Y.unitPt := rfl
open scoped Classical in
@[legal] theorem legal_npair : Legal (@npair G κ C) := by unfold npair; legal

open scoped Classical in
/-- The `owe` between the unit points of `X` and `Y`. -/
@[trop_unfold] abbrev nowe := X.unitPt.owe Y.unitPt
open scoped Classical in
@[cash_rule] theorem nowe_def (a) : X.nowe Y a = X.unitPt.owe Y.unitPt a := rfl
open scoped Classical in
@[legal] theorem legal_nowe : Legal (@nowe G κ C) := by unfold nowe; legal

open scoped Classical in
/-- The tail between the unit points of `X` and `Y`. -/
@[trop_unfold] abbrev ntail := X.unitPt.tail Y.unitPt
open scoped Classical in
@[cash_rule] theorem ntail_def (a) : X.ntail Y a = X.unitPt.tail Y.unitPt a := rfl
open scoped Classical in
@[legal] theorem legal_ntail : Legal (@ntail G κ C) := by unfold ntail; legal

open scoped Classical in
/-- The norm of the unit point of `X`. -/
@[trop_unfold] abbrev nnorm := X.unitPt.norm
open scoped Classical in
@[cash_rule] theorem nnorm_def : X.nnorm = X.unitPt.norm := rfl
open scoped Classical in
@[legal] theorem legal_nnorm : Legal (@nnorm G κ C) := by unfold nnorm; legal

open scoped Classical in
/-- The trace of the unit point of `X`. -/
@[trop_unfold] abbrev ntr := X.unitPt.tr
open scoped Classical in
@[cash_rule] theorem ntr_def : X.ntr = X.unitPt.tr := rfl
open scoped Classical in
@[legal] theorem legal_ntr : Legal (@ntr G κ C) := by unfold ntr; legal

open scoped Classical in
theorem unitPt_zero : (0 : V.Flag).unitPt = 0 := V.unitView.project_zero

open scoped Classical in
theorem unitPt_const (m : G.Mod a) : (V.const a m).unitPt = V.unitView.const (G.res a) :=
  V.unitView.project_const m

open scoped Classical in
theorem unitPt_inf : (X ⊓ Y).unitPt = X.unitPt ⊓ Y.unitPt :=
  V.unitView.project_inf X.fits_same Y.fits_same

open scoped Classical in
theorem unitPt_sup : (X ⊔ Y).unitPt = X.unitPt ⊔ Y.unitPt :=
  V.unitView.project_sup X.fits_same Y.fits_same

open scoped Classical in
theorem unitPt_add : (X + Y).unitPt = X.unitPt + Y.unitPt :=
  V.unitView.project_add X.fits_same Y.fits_same

open scoped Classical in
theorem unitPt_scale (m : G.Mod a) :
    (X.scale a m).unitPt = G.res a • X.unitPt :=
  V.unitView.project_scale X.fits_same m

open scoped Classical in
theorem unitPt_shift (m : G.Mod a) :
    (X.shift a m).unitPt = X.unitPt.shift (G.res a) :=
  V.unitView.project_shift X.fits_same m

open scoped Classical in
theorem unitPt_seg (m : G.Mod a) :
    (X.seg Y a).unitPt = X.unitPt.seg Y.unitPt (G.res a) :=
  V.unitView.project_seg X.fits_same Y.fits_same m

open scoped Classical in
theorem unitPt_clip (m : G.Mod a) (n : 0 ≤ a) :
    (X.clip a m).unitPt = X.unitPt.clip (G.res a) :=
  V.unitView.project_clip X.fits_same m n

open scoped Classical in
theorem unitPt_mono : Monotone (@unitPt G κ C V) :=
  fun _ _ => V.unitView.project_mono

open scoped Classical in
theorem box.unitPt {X : V.Flag} (h : X.box a) (m : G.Mod a) :
    X.unitPt.box (G.res a) :=
  V.unitView.box_project m h

open scoped Classical in
theorem tr_finePt : X.finePt.tr = X.tr := by
  rw [finePt, Arena.Obj.tr_project, V.read_fine]
open scoped Classical in
theorem pair_finePt : X.finePt.pair Y.finePt = X.pair Y := by
  rw [finePt, finePt, Arena.Obj.pair_project, V.read_fine]
open scoped Classical in
theorem d₁_finePt : X.finePt.d₁ Y.finePt = X.d₁ Y := by
  rw [finePt, finePt, Arena.Obj.d₁_project, V.read_fine]

open scoped Classical in
theorem d_sq_pair : (X.d Y)^2 = X.pair X + Y.pair Y - 2 * X.pair Y := by
  rw [d, Pt.d_sq_pair, pair_finePt, pair_finePt, pair_finePt]

open scoped Classical in
theorem owe_zero : X.owe Y 0 = X.over Y := by
  rw [owe, finePt, finePt, Arena.Obj.owe_zero_project, V.read_fine]
open scoped Classical in
theorem owe_eq (m : G.Mod a) : X.owe Y (G.res a) = (X.shift a m).over Y := by
  rw [← owe_zero, owe, owe, finePt_shift, Pt.owe_shift, zero_add]
open scoped Classical in
theorem owe_eq_val (x : G.R) : X.owe Y x = (X.shift x x.mod).over Y := by
  simpa only [Scale.res_val] using X.owe_eq Y x.mod
open scoped Classical in
theorem tail_eq_val (x : G.R) : X.tail Y x = (X.shift x x.mod ⊔ Y).d Y := by
  rw [d, finePt_sup, finePt_shift, Scale.res_val]
  rfl
open scoped Classical in
theorem d_zero : X.d 0 = X.norm := by rw [d, finePt_zero]; rfl

open scoped Classical in
theorem ntr_eq : X.ntr = X.tr / V.volumeUnit := by
  rw [ntr, unitPt, Arena.Obj.tr_project, V.read_unitView]
open scoped Classical in
theorem npair_eq : X.npair Y = X.pair Y / V.volumeUnit := by
  rw [npair, unitPt, unitPt, Arena.Obj.pair_project, V.read_unitView]
open scoped Classical in
theorem nd₁_eq : X.nd₁ Y = X.d₁ Y / V.volumeUnit := by
  rw [nd₁, unitPt, unitPt, Arena.Obj.d₁_project, V.read_unitView]
open scoped Classical in
theorem nd_sq : (X.nd Y)^2 = (X.d Y)^2 / V.volumeUnit := by
  cash only [X.d_sq_pair Y, X.unitPt.d_sq_pair Y.unitPt, X.npair_eq X, Y.npair_eq Y, X.npair_eq Y]
open scoped Classical in
theorem nowe_zero : X.nowe Y 0 = X.over Y / V.volumeUnit := by
  rw [nowe, unitPt, unitPt, Arena.Obj.owe_zero_project, V.read_unitView]
open scoped Classical in
theorem nowe_eq (x : G.R) : X.nowe Y x = X.owe Y x / V.volumeUnit := by
  rw [owe_eq_val, ← nowe_zero, nowe, nowe, unitPt_shift, Pt.owe_shift, zero_add, Scale.res_val]
open scoped Classical in
theorem ntail_sq (x : G.R) : (X.ntail Y x)^2 = (X.tail Y x)^2 / V.volumeUnit := by
  rw [tail_eq_val, ←nd_sq, nd, unitPt_sup, unitPt_shift, Scale.res_val]
  rfl
open scoped Classical in
theorem nd_zero : X.nd 0 = X.nnorm := by rw [nd, unitPt_zero]; rfl
open scoped Classical in
theorem nnorm_sq : X.nnorm^2 = X.norm^2 / V.volumeUnit := by
  rw [← nd_zero, nd_sq, d_zero]

end Flag

end OAI.NumberTheory.RankCircuits.HX.Obj
