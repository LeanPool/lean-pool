/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Glaze.Spiral

/-! # Tape, roll and digit endomorphisms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX Glaze

variable {z : Station}
variable (p : z.Scope) {o : Obs z.G}

open scoped Classical in
/-- The vertex object of `z` at the wire `p.w`. -/
abbrev tape := z.V p.w
open scoped Classical in
/-- The triple product of the tape object. -/
abbrev tape3 := p.tape ×ₕ (p.tape ×ₕ p.tape)

open scoped Classical in
/-- Test matrices for pinning. -/
@[internal] def Affordable (M : z.intGrid) :=
  z.Scoped (2*p.pay) (z.gloss M)

open scoped Classical in
theorem Affordable.image {M} (h : p.Affordable M) :
    (z.v p.w).image (z.strut M) ≤ z.v p.triple := by
  refine image_strut h p.width (by trop) ?_
  rw [pay,mul_div_assoc,mul_div_cancel_left₀ _ (by trop)]
  trop

open scoped Classical in
/-- The map from the tape to `z.V p.triple` given by the vertex map of an affordable matrix. -/
def roll (M) (h : p.Affordable M) : p.tape ⟶ₕ z.V p.triple :=
  (z.v _).map _ _ (h.image p)

open scoped Classical in
theorem roll_val {M} (h) (x : p.tape.El o) :
    (z.v p.triple).val (p.roll M h x) =
    z.C.act (z.strut M) ((z.v p.w).val x) :=
  Zone.val_map ..

open scoped Classical in
/-- The map from the triple object to the tape given by the first projection. -/
def first : z.V p.triple ⟶ₕ p.tape :=
  (Hom.fst _ _).comp (p.wind (by trop : z.Width p.double)).symm.hom

open scoped Classical in
/-- The endomorphism of the tape given by `first` after `roll M`, or zero if `M` is not affordable.
-/
def head (M : z.intGrid) : p.tape.End :=
  if h : p.Affordable M then p.first.comp (p.roll M h) else 0

open scoped Classical in
/-- The endomorphism of the tape given by `middle` after `roll M`, or zero if `M` is not affordable.
-/
def neck (M : z.intGrid) : p.tape.End :=
  if h : p.Affordable M then p.middle.comp (p.roll M h) else 0

open scoped Classical in
/-- The map `head` for `false` and `neck` for `true`. -/
def digit : Bool → z.intGrid → p.tape.End
  | false => p.head
  | true => p.neck

open scoped Classical in
@[legal] theorem legal_head : Legal p.head := by unfold head roll; legal
open scoped Classical in
@[legal] theorem legal_neck : Legal p.neck := by unfold neck roll; legal
open scoped Classical in
@[legal] theorem legal_digit (b : Bool) : Legal (p.digit b) := by cases b <;> unfold digit <;> legal

open scoped Classical in
/-- The value in the ambient vertex module of a tape element. -/
abbrev val (x : p.tape.El o) := (z.v p.w).val x

variable {p} {M : z.intGrid}

open scoped Classical in
theorem digits_of (a : p.Affordable M) {x y w : p.tape.El o} (r : p.tape.El o)
    (e : z.C.act (z.strut M) (p.val x) =
      p.val y + p.raise (p.val w + p.raise (p.val r))) :
    p.head M x = y ∧ p.neck M x = w := by
  have e' : (p.wind (by trop : z.Width p.double)).symm (p.roll M a x) =
      y.pair (p.wind p.width (w.pair r)) := by
    apply (p.wind (by trop)).injective
    rw [HX.Obj.Iso.apply_symm_apply, ← Zone.val_inj, p.roll_val, wind_val]
    simp only [HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,wind_val]
    exact e
  simp [head,neck,a,first,middle,e']

open scoped Classical in
theorem digits_val (a : p.Affordable M) (x : p.tape.El o) :
    ∃ r : p.tape.El o, z.C.act (z.strut M) (p.val x) =
      p.val (p.head M x) + p.raise (p.val (p.neck M x) + p.raise (p.val r)) := by
  let d := p.wind (by trop : z.Width p.double)
  let y := d.symm (p.roll M a x)
  let w := (p.wind p.width).symm y.snd
  refine ⟨w.snd, ?_⟩
  rw [← p.roll_val a, head, neck, dite_eq_left a, dite_eq_left a]
  simp only [first,middle,Hom.comp_apply,Hom.fst_apply,Hom.snd_apply]
  change _ = p.val y.fst + p.raise (p.val w.fst + p.raise _)
  rw [← p.wind_val p.width w, show p.wind p.width w = y.snd from
    HX.Obj.Iso.apply_symm_apply .., ← p.wind_val (by trop) y]
  rw [show d y = _ from d.apply_symm_apply _]

open scoped Classical in
theorem digit_zero (p : z.Scope) (b : Bool) : p.digit b 0 = 0 := by
  ext x; rw [Hom.zero_apply]
  have a : p.Affordable 0 := by
    standardize
    simpa [pushZ] using Guard.zero (I := _) (K := ℝ) (J := _)
  have e := digits_of a (x := x) (y := 0) (w := 0) 0
    (by simp [val,raise,z.strut_zero])
  cases b
  · exact e.1
  · exact e.2

end OAI.NumberTheory.RankCircuits.Square.Station.Scope
