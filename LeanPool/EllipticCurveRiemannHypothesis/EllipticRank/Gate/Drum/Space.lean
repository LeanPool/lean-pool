/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Drum.Copy
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Spirit

/-! # Stations of product problems -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
variable {ι : Type} [Fintype ι] {E : Studio ι}

open scoped Classical in
/-- Full rate (given cap target) and zero height. -/
structure OpenAir (E : Studio ι) {A : Type} (x : Station E.C A) (cap : ℝ) : Prop where
  rate : E.lex.rate x = cap
  height : x.ready.ht = 0

open scoped Classical in
/-- The product station on the functions into `A i`, from stations `x i`, over a finite index set.
-/
def piAir {F : Studio ι} {I : Type} [Finite I] {A : I → Type} (x : ∀ i, Station F.C (A i)) :
    Station F.C (∀ i, A i) :=
  letI := Fintype.ofFinite I; piSt x

namespace OpenAir

open scoped Classical in
lemma pi {I : Type} [Finite I] {A : I → Type} {x : ∀ i, Station E.C (A i)} {c : I → ℝ}
    (h : ∀ i, OpenAir E (x i) (c i)) :
    OpenAir E (piAir (F := E) x) (∑ᶠ i, c i) where
  rate := by
    let := Fintype.ofFinite I
    simp_rw [finsum_eq_sum_of_fintype, ← fun i => (h i).rate, Env.rate]
    rw [← Finset.sum_mul]
    congr 1
    exact Reel.H_tuple (fun i => (x i).ready.roll) fun _ => id
  height := by
    let := Fintype.ofFinite I
    refine le_antisymm ((Reel.ht_pi (fun i => (x i).ready)).trans ?_) (Reel.Ready.ht_nonneg _)
    exact (Finset.sum_eq_zero (fun i _ => (h i).height)).le

open scoped Classical in
lemma sector (k : Sector ι) (A : Type) [Finite A] [Nonempty A] :
    OpenAir E (sectorStation E.C E.a k A) (k.mass * Real.log (Nat.card A) * (E.D / E.Z)) where
  rate := by rw [Env.rate,fresh_e]
  height := fresh_ht ..

end OpenAir

open scoped Classical in
lemma hueAir {I : Type} [Finite I] {A : I → Type} {x : ∀ i, Station E.C (A i)}
    {k : Sector ι} {B : Type} (i : I) (f : A i → B) (h : Hue E.a (x i) k f) :
    Hue E.a (piAir (F := E) x) k (fun z => f (z i)) :=
  letI := Fintype.ofFinite I; (hue_pi ..).mpr h

end OAI.NumberTheory.EllipticRank.Gate
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable (E) (A : Problem ι) (R I : Type) (k : ℕ)

section Fresh
variable [Finite R] [Finite I]

open scoped Classical in
/-- Input pad source. -/
def xPad : Station E.C (X A R I k) :=
  piAir (F := E) fun _ => piAir (F := E) fun _ => piAir (F := E) fun x =>
    sectorStation E.C E.a (A.sx x) (Bits k)

open scoped Classical in
/-- The station on `Y A R`, the product of sector stations of `A.sy y` with values in `Dig`. -/
def fuel : Station E.C (Y A R) :=
  piAir (F := E) fun _ => piAir (F := E) fun y => sectorStation E.C E.a (A.sy y) Dig

open scoped Classical in
lemma xPad_hue (r i x) : Hue E.a (xPad E A R I k) (A.sx x) (fun f => f r i x) :=
  by
    unfold xPad
    refine hueAir (A := fun _ => I → A.X → Bits k) r (fun f => f i x) ?_
    refine hueAir (A := fun _ => A.X → Bits k) i (fun g => g x) ?_
    exact hueAir x id (fresh_hue _ _ _ _)

open scoped Classical in
lemma fuel_hue (r y) : Hue E.a (fuel E A R) (A.sy y) (fun g => g r y) :=
  by
    unfold fuel
    refine hueAir (A := fun _ => A.Y → Dig) r (fun g => g y) ?_
    exact hueAir y id (fresh_hue _ _ _ _)

open scoped Classical in
lemma xCap_sum :
    xCap E A R I k =
      ∑ᶠ _ : R, ∑ᶠ _ : I, ∑ᶠ x, (A.sx x).mass * Real.log (Nat.card (Bits k)) * (E.D / E.Z) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A.X
  simp [xCap,finsum_eq_sum_of_fintype,←
      Finset.sum_mul,Bits,Nat.card_eq_fintype_card,ZMod.card,Real.log_pow]
  ring

open scoped Classical in
lemma yCap_sum :
    yCap E A R = ∑ᶠ _ : R, ∑ᶠ y, (A.sy y).mass * Real.log (Nat.card Dig) * (E.D / E.Z) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite A.Y
  simp [yCap,finsum_eq_sum_of_fintype,← Finset.sum_mul,Dig,Nat.card_eq_fintype_card,ZMod.card]
  ring

open scoped Classical in
lemma xPad_open : OpenAir E (xPad E A R I k) (xCap E A R I k) := by
  rw [xCap_sum]
  exact .pi fun _ => .pi fun _ => .pi fun _ => .sector ..

open scoped Classical in
lemma fuel_open : OpenAir E (fuel E A R) (yCap E A R) := by
  rw [yCap_sum]
  exact .pi fun _ => .pi fun _ => .sector ..

end Fresh

variable {E A R I k}

open scoped Classical in
/-- The family `f` is `X`-typed: each coordinate is typed by the sector of `A.sx x`. -/
def XTyped (f : E.Ω → X A R I k) := ∀ r i x, Typed (A.sx x) (fun t => f t r i x)
open scoped Classical in
/-- The family `g` is `Y`-typed: each coordinate is typed by the sector of `A.sy y`. -/
def YTyped (g : E.Ω → Y A R) := ∀ r y, Typed (A.sy y) (fun t => g t r y)
open scoped Classical in
/-- The family `z` is `Z`-typed: each coordinate is typed by the sector of `A.sz p`. -/
def ZTyped (z : E.Ω → Z A R I k) := ∀ r i p, Typed (A.sz p) (fun t => z t r i p)

variable {f f' : E.Ω → X A R I k} {g : E.Ω → Y A R}

open scoped Classical in
lemma XTyped.add (h : XTyped f) (j : XTyped f') : XTyped (f+f') :=
  fun r i x => (h r i x).add (j r i x)

variable [Finite R] [Finite I]

open scoped Classical in
lemma XTyped.cheap (h : XTyped f) : Cheap f (xCap E A R I k) := by
  rw [xCap_sum]
  exact .pi fun r => .pi fun i => .pi fun x => .typed (h r i x)

open scoped Classical in
lemma YTyped.cheap (h : YTyped g) : Cheap g (yCap E A R) := by
  rw [yCap_sum]
  exact .pi fun r => .pi fun y => .typed (h r y)

open scoped Classical in
lemma xPad_typed (s : E.lex.Seat (xPad E A R I k)) : XTyped s.sym :=
  fun r i x => (xPad_hue E A R I k r i x).seat s

open scoped Classical in
lemma fuel_typed (s : E.lex.Seat (fuel E A R)) : YTyped s.sym :=
  fun r y => (fuel_hue E A R r y).seat s

end OAI.NumberTheory.EllipticRank.Apex.Drum
