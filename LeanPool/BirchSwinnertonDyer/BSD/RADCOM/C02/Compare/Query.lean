/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Spin
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Tour

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open C02 (Rhythm)
open Stamp
open OAI.NumberTheory.HeckeWeil.G
open OAI.NumberTheory.HeckeWeil.T (Gen)

variable {P : Type} {w : ℕ → P → World Coord}

open scoped Classical in
abbrev Route (w : ℕ → P → World Coord) (A : frame) :=
  ∀ i v, ℝ → ∀ c, Gen (w i v).K (input A c)

namespace Route

variable {A B : frame}

open scoped Classical in
abbrev tensor (x : Route w A) (y : Route w B) : Route w (A ▣ B) :=
  fun i v t c => (x i v t c).prod (y i v t c)

open scoped Classical in
abbrev dilate (x : Route w A) (d : ℝ) : Route w A :=
  fun i v t => x i v (t * d)

open scoped Classical in
abbrev act (g : A ⟶ᵍ B) (x : Route w A) : Route w B :=
  fun i v t c => (x i v t c).rows (inputGate g c).symm

open scoped Classical in
abbrev blend (x : Blend A) : Route w A :=
  fun _ _ => x.act (Rat.castHom _)

open scoped Classical in
structure Valid (x : Route w A) : Prop where
  caged (i v) {t : ℝ} : 0 < t → Caged (w i v).setup.u (x i v t)
  live (i v) {t : ℝ} : 0 < t → Live (w i v).setup.u (x i v t)

end Route

open scoped Classical in
/-- Eligibility for fees and left paths. -/
structure Grammar (w : ℕ → P → World Coord) where
  OK : ∀ (A : frame), ℝ → Route w A → Prop

open scoped Classical in
structure Grammar.Closed (G : Grammar w) : Prop where
  tensor {A B : frame} {a b : ℝ} {x y} :
    G.OK A a x → G.OK B b y → G.OK (A ▣ B) (a+b) (Route.tensor x y)
  dilate {A : frame} {d a : ℝ} {x} :
    0 < d → G.OK A a x → G.OK A (d * a) (Route.dilate x d)
  act {A B : frame} (g : A ⟶ᵍ B) {a : ℝ} {x} :
    G.OK A a x → G.OK B a (Route.act g x)
  blend {A : frame} {x : Blend A} : x.Light → G.OK A 0 (Route.blend x)

variable {τ : Type} {D : Decor τ}

open scoped Classical in
abbrev ports (D : Decor τ) (L : Layout τ) : frame :=
  frame.copy (Slots.of (D.Let L))

open scoped Classical in
structure Query (G : Grammar w) (D : Decor τ) where
  L : Layout τ
  A : frame
  fee : ℝ
  x : Route w A
  ok : G.OK A fee x
  valid : Route.Valid x
  y : Blend (A ▣ ports D L)
  light : y.Light

open scoped Classical in
abbrev Query.ride {G : Grammar w} (q : Query G D) (i : ℕ) (v : P) :
    Ride D (w i v).K Coord where
  L := q.L
  R := input q.A
  x := q.x i v
  y := q.y.lane (Rat.castHom _)

variable [Fintype P] {ν : P → ℝ} {R : Rhythm ν}

open scoped Classical in
structure Grammar.Wins (V : Venue R Coord D) (G : Grammar V.w) : Prop where
  common : V.Common
  closed : G.Closed
  tour : ∃ (A : Type 1) (T : Tour V A (Query G D)),
    T.Ready ∧
    (∀ i v q, T.ride i v q = q.ride i v) ∧
    (∀ i q, T.budget i q = R.rate i / R.mass * q.fee)

end OAI.NumberTheory.BSD.RADCOM.CT
