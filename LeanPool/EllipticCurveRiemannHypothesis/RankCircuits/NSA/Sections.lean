/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Opack

/-!
# Packing sections

For a dependent type indexed by an internal type. When the family is
internal (or equivalently -- by testability -- legal), internalizing
a dependent function allows further transfer. A common pattern will be

    -- I : Obj.{...}, x : ∀ i : I, A i, hx : Legal x
    obtain ⟨x,h,rfl⟩ := hx.sections
    standardize
    -- x : ∀ i, A i

where A is itself expressed with transferable syntax (or an arr);
thus the standard type of `x` has the expected meaning. As always see
the actual proofs (`dsimp` after standardizing to remove casts); the syntax of standardize is just
for convenience.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v

variable {I : Obj.{u}}

/-- The internal type of dependent functions (sections) of the packed internal family `opack A`. -/
@[internal, implicit_reducible] def ISections (A : I → Obj.{v}) : Obj := DArr (opack A)

variable {A : I → Obj.{v}}

/-- Evaluates an internal section at `i`, transporting the result to `A i` using legality of the
family `A`. -/
@[internal] def evalSec [Testable I] (x : ISections A) (h : Legal A) (i : I) : A i :=
  itransport _ _ (opack_apply h i)
    (deval (B := opack A) x i)

/-- The internal type of a dynamically typed value, the extension of the projection `x.type`. -/
@[internal] def Dyn.type (x : Dyn) : Obj := ★(x.type)

@[simp] theorem Dyn.type_ibox {B : Obj} (x : B) : type (ibox x) = B := by standardize; rfl

theorem Legal.boxed {x : ∀ i, A i} (hx : Legal x) : Legal (fun i => ibox (x i)) :=
  legal_fun fun _ _ hi => plot_ibox (hx.map hi)

theorem Legal.family {x : ∀ i, A i} (hx : Legal x) : Legal A := by
  have h := hx.boxed
  simpa using show Legal (fun i => Dyn.type (ibox (x i))) from by legal

/-- Turns an internal family of dynamic values with types `A i` into an internal section of `A`. -/
@[internal] def Dyn.unpack (A : I ⟶ᵢ fixed (Type v)) (f : I ⟶ᵢ Dyn.{v})
    (h : ∀ i, Dyn.type (f i) = A i) : DArr A :=
  ★(fun i => cast (h i) (f i).val)

theorem Dyn.unpack_apply (A : I ⟶ᵢ fixed (Type v)) (f : I ⟶ᵢ Dyn.{v})
    (h : ∀ i, Dyn.type (f i) = A i) (i : I) :
    ibox (unpack A f h i) = f i := by
  standardize
  change GermKit.D.mk (A i) (cast (h i) (f i).val) = _
  suffices ∀ T (e : (f i).type = T), GermKit.D.mk T (cast e (f i).val) = f i from this _ _
  rintro _ rfl; rfl

@[simp] theorem ibox_itransport (A B : Obj) (h : A = B) (x : A) :
    ibox (itransport _ _ h x) = ibox x := by subst B; rw [itransport_eq]

variable [Testable I]

/-- Internalizes a legal dependent function `x` as an element of `ISections A`. -/
@[internal] def packSec (x : ∀ i, A i) (hx : Legal x) : ISections A :=
  Dyn.unpack (opack A) (opack fun i => ibox (x i)) fun i => by
    rw [opack_apply hx.boxed, opack_apply hx.family, Dyn.type_ibox]

@[simp] theorem eval_pack_sec (x : ∀ i, A i) (hx : Legal x) (h : Legal A) (i : I) :
    evalSec (packSec x hx) h i = x i := by
  apply ibox_inj
  unfold evalSec packSec
  rw [ibox_itransport, Dyn.unpack_apply, opack_apply hx.boxed]

theorem evalSec_ext (h : Legal A) {x y : ISections A}
    (e : ∀ i, evalSec x h i = evalSec y h i) : x = y := by
  refine darr_ext (B := opack A) fun i => ibox_inj ?_
  simpa [evalSec] using congrArg ibox (e i)

theorem Legal.sections {x : ∀ i, A i} (hx : Legal x) :
    ∃ y : ISections A, ∃ h, x = evalSec y h :=
  ⟨packSec x hx, hx.family, funext fun _ => (eval_pack_sec ..).symm⟩

@[legal] theorem legal_evalSec :
    Legal (@evalSec.{u,v}) := by legal

@[legal] theorem legal_packSec :
    Legal (@packSec.{u,v}) := by legal

end OAI.NumberTheory.RankCircuits.NSA
