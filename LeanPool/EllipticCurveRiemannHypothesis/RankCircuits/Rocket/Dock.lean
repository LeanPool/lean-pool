/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Reel.Into
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Glaze.Congruence
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Drive

/-! # Pilot actions above and below -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena
variable (z : Archive)

/-- The price test. -/
@[trop_unfold] def InBudget (A : ActiveMat z.E) :=
  NF.price A / z.main.n ≺ₐ[gS.v] hiSlot.mu

variable [z.Ukulele]

/-- The automorphism of `z.High` obtained by acting with the pilot element of the matrix `A`. -/
def atop (A : ActiveMat z.E) : z.High.Aut := z.High.act (z.pilotZ A)

@[legal] theorem legal_atop : Legal z.atop := by unfold atop; legal

/-- The automorphism of `z.Zg` obtained by acting with the pilot element of the matrix `A`. -/
def beneath (A : ActiveMat z.E) : z.Zg.Aut :=
  z.Zg.act (z.pilotZ A)

@[legal] theorem legal_beneath : Legal z.beneath := by unfold beneath; legal

variable {A : ActiveMat z.E}

lemma owe_atop (m : z.InBudget A) (h : NF.Full A) (x y : z.High.Pt) :
    (z.atop A x).owe y 0 = x.leak (z.main.ver hiSlot (z.mainLift A)) y := by
  have a : NF.Audition A := ⟨h,by trop⟩
  refine (Obj.leak_eq_owe (V := z.High) (W := z.High) (z.pilotZ A) rfl x y).symm.trans ?_
  rw [z.pilotZ_hom a]
  refine x.leak_congr_obs y (z.packed_eq_ver ?_ m)
  change hiSlot.mu ≼ₐ[gS.v] ((z.main.X hiSlot).volumeUnit).val
  have d : (z.main.X hiSlot).dim = _ := z.main.dim_V (by trop)
  rtrop [(z.main.X hiSlot).dim_le_volumeUnit]

lemma Zdrop_driveAux (A) {x : z.Z.Pt} (hx : x.Fits gS) :
    z.Zdrop (z.driveAux A x) = z.beneath A (z.Zdrop x) :=
  z.Zg.drop_act (h := topS) (by trop) hx (z.pilotZ A)

lemma into_beneath (_m : z.InBudget A) (_h : NF.Full A) (x) :
    z.into (z.beneath A x) = z.atop A (z.into x) := rfl

end OAI.NumberTheory.RankCircuits.Archive
