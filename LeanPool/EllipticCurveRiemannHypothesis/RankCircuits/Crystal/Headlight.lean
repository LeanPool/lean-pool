/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Lit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Cab
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.LensOn
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Cockpit.Pilot
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Lamps of cabinets at a prime -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

open Growth HX

namespace Cab
variable {k : NF} {I : NSA.Obj.{0}}

open scoped Classical in
/-- The internal map sending `v` and `σ` to the entry of `w` at the sighting of `v` and `σ`. -/
@[internal] def lamp (w : Cab k I) (p : HPrime) : k.fin p ⟶ᵢ k.Gal ⟶ᵢ k.mat I I :=
  opack fun v => opack fun σ => w (k.see v σ) σ

open scoped Classical in
@[legal] lemma legal_lamp : Legal (@lamp k I) := by
  legal_intro J w hw p hp
  obtain ⟨w,rfl⟩ := hw.internal
  obtain ⟨p,rfl⟩ := hp.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

open scoped Classical in
@[simp] lemma lamp_apply (w : Cab k I) (p : HPrime) (v σ) :
    w.lamp p v σ = w (k.see v σ) σ := by standardize; rfl

open scoped Classical in
lemma lamp_mul [HFinite I] (w w' : Cab k I) (p) :
    (w*w').lamp p = w.lamp p * w'.lamp p := by standardize; rfl
open scoped Classical in
lemma lamp_one (p) : (1 : Cab k I).lamp p = 1 := by standardize; rfl

open scoped Classical in
lemma focus (w : Cab k I) {p} (hp : ¬ k.Ram p) (v : k.fin p) (σ : k.Gal) :
    w.lamp p v σ = w.loToHi.lamp p v (k.asHigh v 1 σ) := by
  rw [lamp_apply,lamp_apply,NF.see_high,loToHi_apply]
  rw [show k.asHigh v 1 σ = (k.see v σ).up σ from ?_,NF.Iris.down_up]
  standardize with hp; rw [pow_one]; exact Focus.as_high hp v σ

open scoped Classical in
lemma lamp_congr {w w' : Cab k I} {p}
    (h : ∀ i : k.Iris, i.p = p → ∀ σ, w i σ = w' i σ) :
    w.lamp p = w'.lamp p := by
  standardize with h; funext v σ; exact h _ rfl σ

end Cab

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station)

open scoped Classical in
/-- Cabinets for the archive's field and index set. -/
abbrev Cabs := Cab z.k z.L

open scoped Classical in
lemma lamp_ok {w : z.Cabs} {p}
    (h : ∀ i : z.k.Iris, i.p = p → ∀ σ, i.Capped 1 (w i σ)) :
    z.OkLocal (w.lamp p) := by
  standardize with h; intro v σ x y
  have b := h (Focus.see v σ) rfl σ x y
  exact (focusEmb_norm (RingHom.comp v σ.toRingEquiv.toRingHom) _).symm.trans_le b

open scoped Classical in
lemma lamp_ok_of_ignites {w : z.Cabs} {p} (hw : w.Ignites p) : z.OkLocal (w.lamp p) :=
  z.lamp_ok (fun _ e _ => (hw _ e _).2.1)

open scoped Classical in
lemma lamp_branch (A : z.branch) (p) :
    (Cab.branch A).lamp p = z.atPrime p A := by standardize; rfl

open scoped Classical in
lemma lamp_vert (A : z.mat) (p) :
    (Cab.vert A).lamp p = z.vertical p A := by standardize; rfl

variable {p : HPrime} {w : z.Cabs}

open scoped Classical in
lemma flies_lamp (hp : ¬ z.k.Ram p) (hw : w.Ignites p) (s m) :
    z.Flies s p m m (w.lamp p) :=
  z.flies_coherent (z.lamp_ok_of_ignites hw) (z.coherent_unram hp _) le_rfl le_rfl s

open scoped Classical in
lemma readyPilotY_lamp (hp : ¬ z.k.Ram p) (hw : w.Ignites p) (s m) :
    z.ReadyPilotY s p m (w.lamp p) := by
  refine ⟨z.flies_lamp hp hw .., _, z.flies_lamp hp hw.back .., ?_⟩
  rw [← Cab.lamp_mul, ← Cab.lamp_one]
  apply Cab.lamp_congr
  intro i e σ
  rw [Cab.mul_apply,Cab.back_apply,Cab.one_apply,(hw i e σ).1.mul_inv]

end Station
end OAI.NumberTheory.RankCircuits.Square
