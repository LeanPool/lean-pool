/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Pins

/-!
# Panels

Panel contraction for a whole phase. All edges except bridges are
tied. Closing bridges recovers the request test per anchor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp

-- Large nested data types

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

open scoped Classical in
/-- One phase of requests and stamp forms for every slot. -/
structure Layer (D : Type) (b : ℕ) where
  /-- The request assigned to each slot. -/
  r : Slot f → Request g.Vertex D
  /-- The stamp form assigned to each slot, matching the widths of its request. -/
  F : ∀ i, Form g.Vertex g.Edge (r i).width (spool f) b

variable {b : ℕ}

open scoped Classical in
/-- Every move edge is tied in the supplies of each slot. -/
def Frames (K : g.Keys f b) (Y : g.Rolls f) : Prop :=
  ∀ i a, Tied (K i) (Y i) (g.move a)

open scoped Classical in
/-- Every link edge of kind `t` is tied in the supplies of each slot. -/
def Links (K : g.Keys f b) (Y : g.Rolls f) (t : Bool) : Prop :=
  ∀ i a, Tied (K i) (Y i) (g.link t a)

namespace Layer
variable {D : Type} {g f}
variable (l : g.Layer f D b)

open scoped Classical in
/-- Pin values for the request of every slot. -/
abbrev Assign := ∀ i, Pins (l.r i).width

open scoped Classical in
/-- Every key is valid for the stamp form of its slot. -/
def Legal (K : g.Keys f b) : Prop := ∀ i, (l.F i).valid (K i)

open scoped Classical in
/-- The product of the legality check, all local signs and the frame and link tie checks. -/
def panel (z : l.Assign) (K : g.Keys f b) (Y : g.Rolls f) : SignType :=
  check (l.Legal K) *
  (∏ s, ∏ i, signet g.market (l.r i) (l.F i) s (K i) (z i) (Y i)) *
  check (g.Frames f K Y) *
  check (∀ t, g.Links f K Y t)

open scoped Classical in
/-- The product over slots of the `collect` values of the requests. -/
def closed (z : l.Assign) (K : g.Keys f b) : ℚ :=
  ∏ i, collect g.market (l.r i) (l.F i) (z i) (K i)

variable (z : l.Assign) (K : g.Keys f b)

open scoped Classical in
lemma panel_zero (Y) (inv : ¬ l.Legal K) : l.panel z K Y = 0 := by
  simp [panel, check_no inv]

open scoped Classical in
lemma panel_shut (Y) :
    l.panel z K Y * check (g.Bridges f K Y) =
    ∏ i, shut g.market (l.r i) (l.F i) (K i) (z i) (Y i) := by
  have ties :
      (∀ i a, Tied (K i) (Y i) a) ↔
      g.Frames f K Y ∧ (∀ t, g.Links f K Y t) ∧ g.Bridges f K Y := by
    constructor
    · intro h; exact ⟨fun _ _ => h _ _, fun _ _ _ => h _ _, fun _ _ => h _ _⟩
    · rintro ⟨m, v, b⟩ i ((a | ⟨t, a⟩) | a)
      · exact m i a
      · exact v t i a
      · exact b i a
  rw [panel, Finset.prod_comm]
  simp only [shut, bare, Legal, Finset.prod_mul_distrib, mul_assoc,
    check_prod, check_pair, ties, and_assoc]

open scoped Classical in
private lemma exp_sum {I : Type} (s : Finset I) (x : I → ℤ) :
    ∏ i ∈ s, (2 : ℚ) ^ x i = 2 ^ (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (by norm_num)]

-- Permit the Fintype chosen by typeclass synthesis in the layer context.
open scoped Classical in
private lemma collect_flex {D : Type} (M : Market) (r : Request M.S D)
    {w b : ℕ} (F : Form M.S M.A r.width w b) (k) (x)
    [Fintype (Stack M.A w)] :
    collect M r F x k = 2 ^ k.exponent.val * ∑ y, (shut M r F k x y : ℚ) := by
  unfold collect
  congr 3
  exact Subsingleton.elim ..

open scoped Classical in
/-- Shortcut for the large composite instance on `Rolls`. -/
instance fintypeBoard : Fintype (g.Board f) := by
  have : Fintype g.Edge := inferInstance
  have : Fintype (Bits (spool f)) := inferInstance
  have : Fintype (Bool → Bits (spool f)) := inferInstance
  have : DecidableEq g.Edge := inferInstance
  infer_instance

open scoped Classical in
lemma close_eq :
    2 ^ exponent K *
      (∑ Y, (l.panel z K Y : ℚ) * check (g.Bridges f K Y)) =
    l.closed z K := by
  unfold closed
  simp only [collect_flex]
  rw [Finset.prod_mul_distrib, exp_sum, Fintype.prod_sum]
  simp only [← SignType.coe_mul, l.panel_shut, cast_sign_prod, exponent]

variable [Fintype D] {N L H B : ℕ}
  (s : ∀ i, Sound g.market (l.r i) N L H B (l.F i))
include s

open scoped Classical in
lemma total : ∑ K, l.closed z K = ∏ i, ask (z i) := by
  simpa only [closed, fun i => collect_total _ _ _ (s i) (z i)] using
    (Fintype.prod_sum (fun i => collect g.market (l.r i) (l.F i) (z i))).symm

open scoped Classical in
lemma balance :
    Balance L H (∑ i, N * (l.r i).mass)
      (fun K => ∑ i, (K i).lo.val) (fun K => ∑ i, (K i).hi.val)
      (l.closed z) :=
  Balance.pi (fun i => collect_balance _ _ _ (s i) (z i))

end Layer

open scoped Classical in
/-- Phase 1 (book summed last). -/
@[oom_inline] abbrev outer : g.Layer f (Demand₁ c.k) (book₁ f) where
  r _ := g.order₁ f
  F _ := g.stamp₁ f

open scoped Classical in
/-- Phase 2 (dependent on Phase 1 colors; bridges here trivial). -/
@[oom_inline] abbrev inner (K : g.Book₁ f) : g.Layer f g.Demand₂ (book₂ f) where
  r i := g.order₂ f (g.color f (K i))
  F i := g.stamp₂ f (g.color f (K i))

open scoped Classical in
lemma inner_eq (K : g.Book₁ f) (z : (g.inner f K).Assign) (H : g.Book₂ f) :
    2 ^ exponent H * (∑ Z, ((g.inner f K).panel z H Z : ℚ)) =
      (g.inner f K).closed z H := by
  rw [← Layer.close_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro Z _
  by_cases v : (g.inner f K).Legal H
  · have ties : g.Bridges f H Z := by
      intro i a j h
      rw [g.no_bridge f _ _ (v i) a] at h
      omega
    simp [check_yes ties]
  · simp [Layer.panel_zero _ z H Z v]

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
