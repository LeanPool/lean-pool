/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Cab
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Cabinet.Dial
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Scalepan
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Cabinet.Fee
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Play and commutation of raw sounds in the harp cabinet -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally

namespace Archive

open MW Arena ScaleSeq
variable (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Sync Harp

omit [z.Ukulele] in
theorem harp_live : z.harpCab.z.Live hiSlot := by trop

omit [z.Ukulele] in
theorem works_bronze {u} (p : z.Bronze u) : z.harpCab.Works u := by
  rcases p with ⟨r,t,b,rfl⟩
  rw [show probeLine r t = z.harpCab.probe r t by standardize; rfl]
  exact z.harpCab.works_probe r b

theorem play_bronze {u} (p : z.Bronze u) : z.harpCab.play hiSlot u = z.rawSound u := by
  apply HX.Obj.Iso.hom_injective
  rw [z.rawSound_eq p, ← z.harpCab_mat]
  rcases p with ⟨r,t,b,rfl⟩
  rw [show probeLine r t = z.harpCab.probe r t by standardize; rfl]
  exact z.harpCab.probe_ver z.harp_live r b

theorem comm_rawSound {v} (w : z.harpCab.Works v) (u) (p : z.Bronze u) :
    Commute (z.harpCab.play hiSlot v) (z.rawSound u) := by
  rw [← z.play_bronze p]
  exact Cabinet.comm_play z.harp_live w (z.works_bronze p)

namespace Bale

variable {z} (x y : z.Bale)

omit [z.Ukulele] in
theorem d₁ :
    (x.flag.d₁ y.flag / z.Z.carrier.dim).val =ₐ[topS.v] (x.face.d₁ y.face).val := by
  have h : Shade (x.flag.d₁ y.flag / z.Z.carrier.dim) (x.loft.d₁ y.loft) :=
    z.harpStage.lens_u.d₁ x.fitsU y.fitsU
  have t := z.stairs.d₁ x.loft_fits y.loft_fits
  rw [stairs,stairs] at t
  rtrop only [h,t]

theorem fee_bronze {u} (p : z.Bronze u) :
    (z.harpCab.fee hiSlot x.flag u).val =ₐ[topS.v]
    ((z.sound u x.face).owe x.face 0).val := by
  have e := (x.move (z.harpCab.play hiSlot u)).d₁ x
  have f : ((x.move (z.harpCab.play hiSlot u)).flag.d₁ x.flag) / z.Z.carrier.dim
      = 2 * z.harpCab.fee hiSlot x.flag u :=
    Cabinet.fee_d₁ z.harp_live (z.works_bronze p)
  rw [f,move_face,z.play_bronze p] at e
  change _ =ₐ[_] ((z.sound u x.face).d₁ x.face).val at e
  rw [Pt.d₁] at e
  have t := (z.sound u x.face).owe_neg x.face 0
  rw [neg_zero,(z.sound u).tr] at t
  rtrop only [e,t]

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
