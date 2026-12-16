/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.WindowPrice.Test
public import LeanPool.BealConjecture.Sensor.Slots

/-! # Multiplexing in the Sensor development -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.WindowPrice

open Cone

/-- A tap at a vertical site, without masks or cost adjustments. -/
structure BareTap (X : Type) where
  /-- The underlying type of `BareTap`, of type `Type`. -/
  Y : Type
  /-- The `f` function of `BareTap`, of type `X → Y`. -/
  f : X → Y
  /-- The `h` parameter of `BareTap`, of type `ℝ`. -/
  h : ℝ

/-- The tap list for the sensor construction, given by `Multiset (BareTap X)`. -/
abbrev TapList (X : Type) := Multiset (BareTap X)

namespace TapList
variable {X Y : Type}

/-- The ask of type `TapList X` used in the sensor construction. -/
def ask (f : X → Y) (h : ℝ) : TapList X := {⟨Y, f, h⟩}

/-- The rescaling for the sensor construction, given by `Multiset.mapAddMonoidHom fun t => { t
  with h := g * t.h }`. -/
def scale (g : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := g * t.h }

@[simp] theorem scale_ask (g : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).scale g = ask f (g*h) := by simp [ask, scale]

@[elab_as_elim]
theorem induct {P : TapList X → Prop} (t : TapList X)
    (zero : P 0)
    (ask : ∀ {Y : Type} (f : X → Y) (h : ℝ), P (ask f h))
    (add : ∀ s t, P s → P t → P (s + t)) : P t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons b t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (ask b.f b.h) ih

end TapList

/--
A protocol for multiplexed sensors.

`J` indexes the sheets, each carrying taps.
`D` indexes sensors. Each sensor has `N` slots for windows on different
bands; `page` says which sheet gets which slot. The alignment
condition on `off` ensures that along each sensor we can shift the
sheets vertically by successive large negative increments.
-/
structure Mux (K : Type) [Field K] {X : Type} (A : Env X) (J D : Type) (N : ℕ) where
  /-- The off of `Mux`, of type `J → ℝ`. -/
  off : J → ℝ
  off_pos : ∀ s, 0 < off s
  /-- The tap request of `Mux`, of type `J → TapList X`. -/
  tap : J → TapList X
  /-- The win of `Mux`, of type `D → Win K A`. -/
  win : D → Win K A
  /-- The base object of `Mux`, of type `D → Band`. -/
  base : D → Band
  /-- The start of `Mux`, of type `D → ℝ`. -/
  start : D → ℝ
  start_gt : ∀ i, (N:ℝ) < start i
  /-- The page of `Mux`, of type `D → Fin N → J`. -/
  page : D → Fin N → J
  page_off : ∀ i j, off (page i j) = start i - j.val
  /-- The top level of `Mux`, of type `D → Fin N → ℝ`. -/
  top : D → Fin N → ℝ

namespace Mux

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- Band for the given slot. -/
def band (i : D) (j : Fin N) : Band := Sensor.bandAt (P.base i) j.val

/-- Fee factor for a sensor. -/
def weight (i : D) : ℝ := (P.win i).cut.I.mass / (P.base i).lo

/-- Multiply vertical coordinates by `g`, frequencies by `d`. -/
@[implicit_reducible]
def scale (g d : ℝ) (hd : 0 < d) : Mux K A J D N :=
  { P with tap := fun s => (P.tap s).scale g
           base := fun i => (P.base i).scale d hd
           top := fun i j => g * P.top i j }

variable (g d : ℝ) (hd : 0 < d)

@[simp] theorem off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem tap_scale (s : J) :
    (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem base_scale (i : D) :
    (P.scale g d hd).base i = (P.base i).scale d hd := rfl
@[simp] theorem start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem top_scale (i : D) (j : Fin N) :
    (P.scale g d hd).top i j = g * P.top i j := rfl

@[simp] theorem band_scale (i : D) (j : Fin N) :
    (P.scale g d hd).band i j = (P.band i j).scale d hd := by simp [band]

@[simp] theorem weight_scale (i : D) :
    (P.scale g d hd).weight i = P.weight i / d := by simp [weight, div_mul_eq_div_div_swap]

end Mux

end OAI.NumberTheory.Beal.WindowPrice
