/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Control
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Radix.Pair

/-!
# Slot-local signs

Local stamp circuitry at a vertex in a particular slot.
Even a diagonal request in the second phase needs no
data traffic: it gets its bits from first-phase bridge endpoints
at exactly this slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp

-- Large nested data types

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

-- Type-ascribed forms of the zero-cost concat rule.
open scoped Classical in
private lemma weld₁ :
    Gates (fun p :
        (Unit → Bool → Bits f.v) × (Dir c.k → Bool → Bits (g.cap₁ f)) =>
      weld (fun a => Bool → Bits ((g.order₁ f).width a)) p.1 p.2) 0 :=
  weld_gates (fun a => Bool → Bits ((g.order₁ f).width a))

open scoped Classical in
private lemma weld₂ (C : g.Color) :
    Gates (fun p : _ × (g.Rung × Dir c.k → Bool → Bits (g.cap₂ f)) =>
      weld (fun a => Bool → Bits ((g.order₂ f C).width a)) p.1 p.2) 0 :=
  weld_gates (fun a => Bool → Bits ((g.order₂ f C).width a))

open scoped Classical in
/-- First request endpoints are indexed by the current slot,
except endpoints at level one, where we use the slot's pocket. -/
@[wire_rule] def pinsHere₁ (x : g.Input f) (p : Slot f → g.Pocket f) (s : Slot f) :=
  g.pack₁ f (fun t => if t then p s else g.pocket f x false s)

open scoped Classical in
/-- The first-phase local sign at vertex `v` and slot `s`. -/
def face₁ (v : g.Vertex) (x : g.Input f) (p : Slot f → g.Pocket f)
    (k : g.Charts f (book₁ f)) (y : g.Rolls f) (s : Slot f) : SignType :=
  signet g.market (g.order₁ f) (g.stamp₁ f) v (k v.1 s) (g.pinsHere₁ f x p s) (y s)

open scoped Classical in
@[wire_rule] lemma face₁_gates (v : g.Vertex) (s : Slot f) :
    Gates (fun w : _ × _ × _ × _ => g.face₁ f v w.1 w.2.1 w.2.2.1 w.2.2.2 s)
      (f.w * c.S ^ ⌜100000⌝) := by
  unfold face₁
  wire [weld₁, signet_gates g.market (g.order₁ f) (g.stamp₁ f) v ((g.sound₁ f).gate v)]
  oom

open scoped Classical in
/-- Diagonal bits: for side t read local bridge endpoint
using metadata from row 0 or 1. Catalyst bits: slot-local index. -/
@[wire_rule] def pinsHere₂ (C : g.Color) (x : g.Input f)
    (k : g.Charts f (book₁ f)) (y : g.Rolls f) (s : Slot f) :
    Pins (g.order₂ f C).width :=
  weld (fun a => Bool → Bits ((g.order₂ f C).width a))
    (fun a t w => g.frag f (k (g.level g.first t) s) a.1 a.2 (y s (g.bridge a.1) t) w.val)
    (fun a => g.cat₂ f x s a.1 a.2)

open scoped Classical in
/-- Select color for anchor corresponding to current row of slot.
Explicit let: circuit can compute signs for all colors. -/
def face₂ (v : g.Vertex) (x : g.Input f)
    (k : g.Charts f (book₁ f)) (h : g.Charts f (book₂ f))
    (y z : g.Rolls f) (s : Slot f) : SignType :=
  let signs (C : g.Color) :=
    signet g.market (g.order₂ f C) (g.stamp₂ f C) v (h v.1 s)
      (g.pinsHere₂ f C x k y s) (z s)
  signs (g.color f (k v.1 s))

open scoped Classical in
@[wire_rule] lemma face₂_gates (v : g.Vertex) (s : Slot f) :
    Gates (fun p : _ × _ × _ × _ × _ =>
      g.face₂ f v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 s)
      (f.w * c.S ^ ⌜100000⌝) := by
  unfold face₂
  wire [weld₂, fun C =>
    signet_gates g.market (g.order₂ f C) (g.stamp₂ f C) v ((g.sound₂ f C).gate v)]
  oom

open scoped Classical in
@[wire_rule] lemma valid₁_gates :
    Gates (g.Valid₁ f) (f.hop * c.S ^ ⌜100000⌝) := by
  unfold Valid₁
  wire [(g.sound₁ f).test]
  oom

open scoped Classical in
@[wire_rule] lemma valid₂_gates :
    Gates (fun p : _ × _ => g.Valid₂ f p.1 p.2)
      (f.hop * c.S ^ ⌜100000⌝) := by
  change Gates (fun p : g.Book₁ f × g.Book₂ f => ∀ i,
    let a := fun C => (g.stamp₂ f C).valid (p.2 i)
    a (g.color f (p.1 i))) _
  wire [fun C => (g.sound₂ f C).test]
  oom

variable (v : g.Vertex) (x : g.Input f) (π : Perm f)
variable (K : g.Book₁ f) (H : g.Book₂ f) (Y Z : g.Rolls f)

open scoped Classical in
local notation "σ" => g.step f π K
open scoped Classical in
local notation "p" => g.pockets f x K (g.passport f K H π)

open scoped Classical in
private lemma pocket_here (i : Slot f) (t : Bool) :
    let s := g.place f σ (g.level g.first t) i
    (if t then p s else g.pocket f x false s) =
      g.pocket f x t (bif t then π i else i) := by
  cases t
  · simp [place, Base.level, Base.first]
  · simp [place, Base.level, Base.first, pockets_at]

open scoped Classical in
private lemma pins₁_here (i) (a : Demand₁ c.k) (t : Bool) :
    g.pinsHere₁ f x p (g.place f σ ((g.order₁ f).edge a t).1 i) a t =
    g.pins₁ f x π i a t := by
  cases a with
  | inl u => exact congrArg Prod.fst (pocket_here g f x π K H i t)
  | inr a =>
    exact congrArg (fun z : g.Pocket f => z.2 a.2 t) (pocket_here g f x π K H i a.1)

open scoped Classical in
lemma face₁_place (i) :
    g.face₁ f v x p (g.chart f σ K) (g.paint f σ Y) (g.place f σ v.1 i) =
      signet g.market (g.order₁ f) (g.stamp₁ f) v (K i) (g.pins₁ f x π i) (Y i) := by
  rw [face₁, chart_place]
  apply signet_local
  · rintro a t rfl; exact pins₁_here ..
  · rintro a t rfl; exact g.paint_at _ _ _ _ _ _ _ rfl

open scoped Classical in
private lemma pins₂_here (i) (a : g.Demand₂) (t : Bool) :
    g.pinsHere₂ f (g.color f (K i)) x (g.chart f σ K) (g.paint f σ Y)
        (g.place f σ ((g.order₂ f (g.color f (K i))).edge a t).1 i) a t =
      g.pins₂ f x π K Y i a t := by
  rcases a with ⟨a, j⟩ | ⟨j, a⟩
  · let s := (σ ^ j.val) i
    have place_eq : g.place f σ (g.level j t) i = g.place f σ (g.level g.first t) s := by
      have e : (g.level j t).val = (g.level g.first t).val + j.val := by
        cases t <;> simp [Base.level, Base.first, add_comm]
      unfold place
      rw [e, pow_add]
      rfl
    funext w
    change g.frag f
        (g.chart f σ K (g.level g.first t) (g.place f σ (g.level j t) i))
        a j
        (g.paint f σ Y (g.place f σ (g.level j t) i) (g.bridge a) t) w.val =
      g.frag f (K s) a j (Y s (g.bridge a) t) w.val
    rw [place_eq, chart_place, g.paint_at f σ Y s _ _ (g.level g.first t) rfl]
  · rfl

open scoped Classical in
lemma face₂_place (i) :
    g.face₂ f v x (g.chart f σ K) (g.chart f σ H) (g.paint f σ Y)
      (g.paint f σ Z) (g.place f σ v.1 i) =
    signet g.market (g.order₂ f (g.color f (K i))) (g.stamp₂ f (g.color f (K i))) v (H i)
      (g.pins₂ f x π K Y i) (Z i) := by
  simp only [face₂]
  rw [chart_place, chart_place]
  apply signet_local
  · rintro a t rfl; exact pins₂_here ..
  · rintro a t rfl; exact g.paint_at _ _ _ _ _ _ _ rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
