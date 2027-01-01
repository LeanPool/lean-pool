/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Solo
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Subaction
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Closure

/-! # Identity, product and sum of scalars -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

open HX Obj
attribute [local implicit_reducible] Knobs.prod FQ.Input.pairShape

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- The identity scalar `Housing.Stencil.Identity z.env z.stock`. -/
@[internal] def identity : z.Scalar := Housing.Stencil.Identity z.env z.stock
/-- The product of scalars `Housing.Stencil.Mul z.env z.stock u v`. -/
@[internal] def mul (u v : z.Scalar) : z.Scalar := Housing.Stencil.Mul z.env z.stock u v
/-- The sum of scalars `Housing.Stencil.Plus z.env z.stock u v`. -/
@[internal] def plus (u v : z.Scalar) : z.Scalar := Housing.Stencil.Plus z.env z.stock u v

theorem button_id :
    z.button m z.identity = .id _ := by
  have : z.Admits z.identity := by standardize; exact Housing.Scalar.identity
  have e : z.slot z.identity = Knobs.id _ := by pstd; exact P.stage.slotMul_identity _
  rw [z.button_eq m this,e]
  exact byMap_id _

theorem button_mul {u v} (hu : z.Admits u) (hv : z.Admits v) :
    z.button m (z.mul u v) = (z.button m u).comp (z.button m v) := by
  have h : z.Admits (z.mul u v) := by standardize with hu hv; exact hu.mul hv
  have e : z.slot (z.mul u v) = (z.slot u).comp (z.slot v) := by
    pstd with hu hv h; exact P.stage.slotMul_mul _ hu hv h
  rw [z.button_eq m h,z.button_eq m hu,z.button_eq m hv,e]
  exact byMap_comp (z.hall m) (z.hall m) (z.hall m) (z.slot v) (z.slot u)

theorem button_add {u v} (hu : z.Admits u) (hv : z.Admits v)
    (h : z.Admits (z.plus u v)) :
    z.button m (z.plus u v) = z.button m u + z.button m v := by
  have e : z.slot (z.plus u v) = z.slot u + z.slot v := by
    pstd; exact P.stage.slotMul_add ..
  rw [z.button_eq m h,z.button_eq m hu,z.button_eq m hv,e]
  exact byMap_add (z.hall m) (z.hall m) (z.slot u) (z.slot v)

/-- Lane action on hall. -/
abbrev channel (a : z.Lane) : z.hall m ⟶ₕ z.hall m :=
  (z.hall m).byMap _ (z.lane a)

theorem button_lane (u a) :
    (z.channel m a).comp (z.button m u) = (z.button m u).comp (z.channel m a) := by
  by_cases hu : z.Admits u
  · have e : (z.slot u).comp (z.lane a) = (z.lane a).comp (z.slot u) := by
      pstd; exact P.stage.slot_lane_comm ..
    rw [z.button_eq m hu, channel, ← byMap_comp, ← byMap_comp, e]
  · ext; simp [z.button_invalid m hu]

end OAI.NumberTheory.EllipticRank.Casting.Performance
