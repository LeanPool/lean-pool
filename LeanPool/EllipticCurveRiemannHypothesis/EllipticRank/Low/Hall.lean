/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.SpliceSig
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Sum

/-! # Halls of rooms and boxes over a reel -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open Cable

/-- An endpoint/respected zone. -/
structure Wall (r : Reel) (B : HX r.G r.K) (J : NSA.Obj.{0}) where
  /-- The zone of `B` at the core of wire `a`, for each index in `J`. -/
  get : ∀ a : r.sig.Wire, J → B.Zone (core a)
  legal_get : Legal get
  image {a b} (f : r.sig.Arr a b) (j) : (get a j).image (up f) ≤ get b j
  prod (a b j) : get (Knobs.prod a b) j = (get a j).prod (get b j)
  pi {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire} (j) (hA : Legal A) :
    get (Knobs.pi A) j = Zone.pi (fun i => get (A i) j)

attribute [legal] Wall.legal_get

/-- A reel complex with a small index type and, for each wire and index, numerator and denominator
walls `d ≤ n`. -/
structure Hall (r : Reel) where
  /-- The reel complex over which the walls of the hall are formed. -/
  B : HX r.G r.K
  /-- The small index type of the rooms of the hall. -/
  J : NSA.Obj.{0}
  [small : r.G.Small J]
  /-- The numerator wall of the hall. -/
  n : Wall r B J
  /-- The denominator wall, contained in `n` at every wire and index. -/
  d : Wall r B J
  le (a j) : d.get a j ≤ n.get a j

attribute [instance] Hall.small

attribute [local instance] topSmall

namespace Hall
variable {r : Reel} (h : Hall r) {a b c : r.sig.Wire}

/-- The object of `h.B` given by the numerator and denominator walls at wire `a` and index `j`. -/
abbrev room (a : r.sig.Wire) (j : h.J) : h.B.Obj :=
  ⟨core a,h.n.get a j,h.d.get a j,h.le a j⟩

@[legal] theorem legal_room : Legal h.room := by unfold room; legal

open Obj

theorem desc (f : r.sig.Arr a b) (j : h.J) :
    Descends (h.room a j) (h.room b j) (up f) :=
  ⟨h.n.image f j,h.d.image f j⟩

/-- The map between rooms at index `j` induced by the arrow `f`. -/
def step (f : r.sig.Arr a b) (j : h.J) : h.room a j ⟶ₕ h.room b j :=
  (h.desc f j).hom

@[legal] theorem legal_step : Legal (@step r h) := by unfold step; legal

@[simp] theorem step_view (f : r.sig.Arr a b) (j : h.J) {s : Obs r.G}
    (x : h.B.Pin s (h.room a j).wire) (hx : x ∈ₕ (h.room a j).num) :
    h.step f j ((h.room a j).view x hx) =
      (h.room b j).view (h.B.act (up f) x) ((h.desc f j).num hx) :=
  (h.desc f j).hom_view ..

@[simp] theorem step_id (j) : h.step (Knobs.id a) j = Hom.id _ := rfl
@[simp] theorem step_zero (j) : h.step (0 : r.sig.Arr a b) j = 0 := rfl

@[simp] theorem step_comp (g : r.sig.Arr b c) (f : r.sig.Arr a b) (j) :
    h.step (g.comp f) j = (h.step g j).comp (h.step f j) := by
  ext x
  induction x using El.ind
  simp [up_comp,HX.act_comp]

@[simp] theorem step_add (f g : r.sig.Arr a b) (j) :
    h.step (f + g) j = h.step f j + h.step g j := by
  ext x
  induction x using El.ind
  simp only [step_view, Hom.add_apply, add_view, view_eq]
  rw [up_add,HX.act_add_map]
  simp

/-- The product of the rooms at wire `a` over all indices. -/
abbrev box (a : r.sig.Wire) : h.B.Obj := Obj.pi (h.room a)

@[legal] theorem legal_box : Legal h.box := by unfold box; legal

/-- The map between boxes induced by `f`, acting blockwise by the step maps. -/
def shift (f : r.sig.Arr a b) : h.box a ⟶ₕ h.box b := Hom.block (h.step f)

@[legal] theorem legal_shift : Legal (@shift r h) := by unfold shift; legal

@[simp] theorem eval_shift (f : r.sig.Arr a b) {s : Obs r.G} (x : (h.box a).El s)
    (j : h.J) :
    (h.shift f x).eval j = h.step f j (x.eval j) := Hom.eval_block (by legal) (by legal) (by legal)

@[simp] theorem shift_id : h.shift (Knobs.id a) = Hom.id _ := by
  ext x j
  simp

@[simp] theorem shift_zero : h.shift (0 : r.sig.Arr a b) = 0 := by
  ext x j
  simp

@[simp] theorem shift_comp (g : r.sig.Arr b c) (f : r.sig.Arr a b) :
    h.shift (g.comp f) = (h.shift g).comp (h.shift f) := by
  ext x j
  simp

@[simp] theorem shift_add (f g : r.sig.Arr a b) :
    h.shift (f + g) = h.shift f + h.shift g := by
  ext x j
  simp only [eval_shift, Hom.add_apply, El.eval_add]
  rw [step_add]
  simp

/-- Packed action. Useful in cost calculations. -/
def boost (f : r.sig.Arr a b) : r.K.Arr (h.box a).wire (h.box b).wire :=
  Knobs.block (fun _ : h.J => up f)

@[legal] theorem legal_boost : Legal (@boost r h) := by unfold boost; legal

theorem packs (f : r.sig.Arr a b) : Descends (h.box a) (h.box b) (h.boost f) :=
  Descends.block (h.desc f)

theorem packs_hom (f : r.sig.Arr a b) :
    (h.packs f).hom = h.shift f :=
  Descends.hom_block (h.desc f)

end Hall

end OAI.NumberTheory.EllipticRank.Low
