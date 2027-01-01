/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Digest.Paint
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Bisq.Digest.Screen

/-! # Plus, minus, land and veil maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

namespace Smelt
variable (s : Smelt z)

/-- The map from strokesheets to ear signals sending `k` to the chip-glazed refill of `s.pot.light`
at `k`. -/
def plus : Strokesheet z.E ⟶ᵢ OnEar z.E (Ramp.Ink z.E) :=
  opack fun k => dress (glazeChip z.E) (s.refill s.pot.light k)

/-- The map from strokesheets to ear signals sending `k` to the chip-glazed refill of `s.pot.dark`
at `k`. -/
def minus : Strokesheet z.E ⟶ᵢ OnEar z.E (Ramp.Ink z.E) :=
  opack fun k => dress (glazeChip z.E) (s.refill s.pot.dark k)

/-- The map from tiles to ear signals sending `b` to the coat-glazed rebake of the beacon
`s.pot.beacon b`. -/
def land : Tile ⟶ᵢ OnEar z.E (Ramp.Ink z.E) :=
  opack fun b => dress (glazeCoat z.E) (s.rebake (s.pot.beacon b))

/-- The map sending a bit predicate `m` and tile `b` to the coat-glazed rebake of `s.pot.mask m b`.
-/
def veil : IPred Bit ⟶ᵢ Tile ⟶ᵢ OnEar z.E (Ramp.Ink z.E) :=
  opack fun m => opack fun b => dress (glazeCoat z.E) (s.rebake (s.pot.mask m b))

/-- The map from tiles to ear signals fusing the rebaked beacon of `b` with the light refill of the
strokesheet of the letterbook. -/
def spark : Tile ⟶ᵢ OnEar z.E (Ramp.Ink z.E) :=
  opack fun b => fuse (s.rebake (s.pot.beacon b))
    (s.refill s.pot.light (strokesheet (letterbook z.E)))

theorem plus_eq (k) : s.plus k = dress (glazeChip z.E) (s.refill s.pot.light k) := by
  unfold plus; standardize; rfl

theorem minus_eq (k) : s.minus k = dress (glazeChip z.E) (s.refill s.pot.dark k) := by
  unfold minus; standardize; rfl

theorem land_eq (b) : s.land b = dress (glazeCoat z.E) (s.rebake (s.pot.beacon b)) := by
  unfold land; standardize; rfl

theorem veil_eq (m b) : s.veil m b = dress (glazeCoat z.E) (s.rebake (s.pot.mask m b)) := by
  unfold veil; standardize; rfl

theorem spark_eq (b) : s.spark b = fuse (s.rebake (s.pot.beacon b))
    (s.refill s.pot.light (strokesheet (letterbook z.E))) := by
  unfold spark; standardize; rfl

theorem fuse_eval (c : Sheet E) (a : SongChip E) (i) :
    fuse c a i = ipair (c i) (a i) := by standardize; rfl

end Smelt

namespace Relay
variable [s : Smelt z]
open Smelt

/-- The `z.Printer` structure built from the pad and printing data of the ambient `Smelt z`. -/
scoped instance printer : z.Printer where
  pigmentType := Ramp.Ink z.E
  value := s.pad.value
  legal_value := by legal
  plant x := s.pad.showreel (printFilm x)
  legal_plant := by legal
  d_plant := s.d_print
  box_plant _ := s.show_box _
  light := s.plus
  dark := s.minus
  beacon := s.land
  mask := s.veil
  ignition := s.spark
  light_eq b h i := by
    rw [plus_eq,plus_eq,dress_eval,dress_eval,s.refill_bin _ b h]
  dark_eq b h i := by
    rw [minus_eq,minus_eq,dress_eval,dress_eval,s.refill_bin _ b h]
  beacon_eq b t i := by
    rw [land_eq,dress_eval,dress_eval,s.rebake_bin b]
  mask_eq b m t i := by
    rw [veil_eq,dress_eval,dress_eval,s.rebake_bin b]
  ignition_eq b h t i := by
    rw [spark_eq,fuse_eval,fuse_eval,s.rebake_bin b,s.refill_bin _ b h]

theorem pigment (u) : z.pigment u = s.pad.value u := rfl

theorem print (x) : z.enact x = s.pad.showreel (printFilm x) := rfl

end Relay
end OAI.NumberTheory.RankCircuits.Bisque
