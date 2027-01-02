/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Loft
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Marker.SyncMetric
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.DeckMass
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Boxed flags (bales), their faces and costs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally

namespace Archive

open MW Arena ScaleSeq
variable (z : Archive)

open scoped Square.CastFees
local notation "ρ" => topS.res

open Sync

/-- The constant `Q 1080`. -/
@[trop_unfold] abbrev baleCap : ℝˢ := Q 1080

theorem len_mod_rail {x y : z.Z.Pt}
    (p : x.box (ρ baleCap)) (q : y.box (ρ baleCap)) :
    gS.Mod (len x y) := by
  unfold len; rtrop [p.norm_sq,q.norm_sq,x.d_le y, z.mass_Z]

/-- A flag on the carrier of `z.Z` boxed by `baleCap`. -/
structure Bale where
  /-- The flag on the carrier of `z.Z`, boxed by `baleCap`. -/
  flag : z.Z.carrier.Flag
  box : flag.box baleCap

namespace Bale

variable {z} (x y : z.Bale) (i : z.Z.carrier.Aut)

theorem fits : x.flag.Fits topS := x.box.fits (by trop)

theorem fitsU : x.flag.Fits z.main.u := x.box.fits (by trop)

/-- The projection of the bale's flag to the top scale. -/
def face := z.Z.project _ x.fits

/-- The projection of the bale's flag to the loft. -/
def loft := z.Loft.project _ x.fitsU

/-- The height of the bale's flag on the harp stage. -/
def cost := (z.harpStage.height x.flag).val

/-- The bale obtained by moving the flag by the automorphism `i`. -/
def move : z.Bale := ⟨i.move x.flag,HX.Obj.Flag.Within.move i x.box⟩

theorem cost_nn : 0 ≤ x.cost := by
  unfold cost; exact_mod_cast z.harpStage.height_nn x.flag

theorem face_box : x.face.box (ρ baleCap) := z.Z.box_project (by trop) x.box

theorem loft_box : x.loft.box (z.main.u.res baleCap) := z.Loft.box_project (by trop) x.box

theorem loft_fits : x.loft.Fits topS := x.loft_box.fits (by rtrop)

theorem stairs : z.stairs x.loft = x.face :=
  z.Z.drop_project z.attic_steps x.fits

theorem move_face : (x.move i).face = z.Z.act i x.face := by
  exact ((z.Z.projects_project x.flag x.fits).act i).eq

theorem move_loft : (x.move i).loft = z.Loft.act i x.loft := by
  exact ((z.Loft.projects_project x.flag x.fitsU).act (V:=z.Loft) i).eq

theorem len_mod : gS.Mod (len x.face y.face) :=
  z.len_mod_rail x.face_box y.face_box

theorem loft_owe (a) :
    Tracks (x.loft.owe y.loft (z.main.u.res (a : topS.R).val)) (x.face.owe y.face a) := by
  rw [← stairs,← stairs]
  exact z.stairs.owe x.loft_fits y.loft_fits (by rtrop)

theorem loft_cost : (z.ceiling x.loft).val =ₐ[z.main.u.v] x.cost := by
  have h : Shade (z.harpStage.height x.flag) (z.ceiling x.loft) :=
    z.harpStage.lens_u.shade x.fitsU
  unfold cost; exact h.2.symm

theorem loft_dist :
    (x.loft.d y.loft ^ 2).val =ₐ[topS.v] dsq x.face y.face := by
  have h := z.stairs.d x.loft_fits y.loft_fits
  rw [stairs,stairs] at h
  unfold dsq len
  xrtrop only [h]

theorem dist :
    (sqDist x.flag y.flag).val =ₐ[topS.v] dsq x.face y.face := by
  have h : Shade (sqDist x.flag y.flag) (x.loft.d y.loft ^ 2) :=
    z.harpStage.lens_u.dist x.fitsU y.fitsU
  rtrop only [h,x.loft_dist y]

theorem lift_start {p : z.Loft.Pt} (b : p.box (z.main.u.res baleCap)) :
    ∃ z' : z.Bale, z'.loft = p := by
  obtain ⟨_,r,h⟩ := b.lift_raw (t := baleCap) (by trop) (by rtrop)
  exact ⟨⟨_,h⟩,r.eq⟩

end Bale

theorem ClearHarp.bale {z : Archive} {p : z.Z.Pt} (h : z.ClearHarp p) (b : p.box (ρ baleCap)) :
    ∃ x : z.Bale, x.face = p ∧ gS.Tiny x.cost := by
  obtain ⟨_,r,b,t⟩ := h.recover b (by trop) (by trop)
  refine ⟨⟨_,b⟩,r.eq,?_⟩
  unfold Bale.cost; dsimp; rtrop only [t]

end Archive
end OAI.NumberTheory.RankCircuits
