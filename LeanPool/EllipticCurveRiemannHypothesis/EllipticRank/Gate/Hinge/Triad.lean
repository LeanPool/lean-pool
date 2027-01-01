/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Bridge.Rise
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Song.Gear
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Lesson.DPI

/-! # Roots, tracks and pushes of a hinge triad -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

open scoped Classical in
lemma Player.over {B : Type} {p : t.Packet B} (w : Player r p) :
    Over {w.root} w.note :=
  ⟨w.L, fun _ => by rw [rootsTest_singleton]; exact (w.to_root _).trans (w.to_sym _)⟩

open scoped Classical in
/-- Take either direction at the hinge. -/
def pm {A : Type} [AddCommGroup A] : Bool → A → A
  | true => id
  | false => (- ·)

open scoped Classical in
lemma pm_flip {A : Type} [AddCommGroup A] (b : Bool) (x : A) :
    pm (!b) x = -pm b x := by cases b <;> simp [pm]

open scoped Classical in
lemma pm_apply {A B : Type} [AddCommGroup A] (b : Bool) (f : B → A) (x : B) :
    pm b f x = pm b (f x) := by cases b <;> rfl

open scoped Classical in
lemma pm_sig (j : Bool) {F : t.Frame r} (x : F.Track a) :
    (pm j x).sig = pm j x.sig := by cases j <;> rfl

open scoped Classical in
/-- Signed hinge at two fresh seats of a pile. Bring in a translator
on fresh fuel and bend the second by the translated first. -/
structure Hinge (p : Pile t r a) where
  /-- The first seat of the pile used by the signed hinge. -/
  left : p.Seat
  /-- The second seat of the pile used by the signed hinge. -/
  right : p.Seat
  /-- The motor over the shard `r`, with root distinct from both seats. -/
  motor : t.Motor r
  lr : left.root ≠ right.root
  lm : left.root ≠ motor.root
  rm : right.root ≠ motor.root
  /-- The boolean sign of the hinge, true for plus. -/
  plus : Bool

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

open scoped Classical in
/-- The two rod roots of the hinge, those of its left and right parts. -/
abbrev rods := ({h.left.root} : Finset _) ∪ {h.right.root}
open scoped Classical in
/-- The rod roots together with the root of the motor. -/
abbrev roots := h.rods ∪ {h.motor.root}

open scoped Classical in
lemma l : h.left.root ∈ h.roots := by simp [roots,rods]
open scoped Classical in
lemma r_mem : h.right.root ∈ h.roots := by simp [roots,rods]
open scoped Classical in
lemma m : h.motor.root ∈ h.roots := by simp [roots]

open scoped Classical in
lemma dlr : Disjoint ({h.left.root} : Finset _) {h.right.root} := by simpa using h.lr
open scoped Classical in
lemma dm : Disjoint h.rods {h.motor.root} := by simp [rods,h.lm.symm,h.rm.symm]

open scoped Classical in
/-- The clean frame of the hinge on its roots. -/
abbrev start := t.clean r h.roots
open scoped Classical in
/-- The trace of the starting frame. -/
abbrev τ := h.start.τ

open scoped Classical in
/-- The sung track of the left part at `h.l`. -/
abbrev x := h.left.sing h.l
open scoped Classical in
/-- The sung track of the right part at `h.r_mem`. -/
abbrev y := h.right.sing h.r_mem
open scoped Classical in
/-- The symbol of the hinge's motor. -/
abbrev gas := h.motor.sym
open scoped Classical in
/-- The gear of the starting frame given by the motor and its membership proof. -/
abbrev gear : h.start.Gear := ⟨h.motor,L₀_mem _ h.m⟩

open scoped Classical in
/-- The track obtained from the track `h.gear.go h.x` by plus-minus with `h.plus`. -/
def push : h.start.Track a := pm h.plus (h.gear.go h.x)

open scoped Classical in
/-- The moved signal. -/
def z : h.start.Track a := h.y + h.push

open scoped Classical in
/-- The hinge pair. -/
def pair := h.x.pair h.z

open scoped Classical in
lemma z_sig : h.z.sig = h.right.note + pm h.plus (t.pass h.motor a h.left.note) :=
  congrArg (h.right.note + ·) (pm_sig h.plus (h.gear.go h.x))

open scoped Classical in
/-- Excess entropy of second after bending. -/
def gain := h.z.H - p.e

open scoped Classical in
lemma base : h.y.H = p.e := h.right.steady _

open scoped Classical in
lemma push_live {s} (l : h.left.root ∈ s) (m : h.motor.root ∈ s) :
    L₀ s h.push.sig := by
  rw [push,pm_sig]
  have n := pass_live h.motor h.left.tuned (h.left.on l) (L₀_mem _ m)
  rw [funext (fun x => pm_apply h.plus (h.gear.go h.x).sig x)]
  exact Live.map n (pm h.plus)

open scoped Classical in
lemma gain_nn : 0 ≤ h.gain := by
  let s : Finset _ := {h.left.root} ∪ {h.motor.root}
  have d : Disjoint ({h.right.root} : Finset _) s := by simp [s,h.lr.symm,h.rm]
  have u : {h.right.root} ∪ s = h.roots :=
    (Finset.union_assoc ..).symm.trans
      (congrArg (· ∪ {h.motor.root}) (Finset.union_comm ..))
  have i := h.right.over.dpi (h.push_live (by simp [s]) (by simp [s])) d (0 : _ →+ a.Label)
  rw [u,h.right.H] at i
  unfold H₀ at i
  rw [(good_roots ..).H_zero (f := (0 : _ →+ a.Label) ∘ h.right.note) (fun _ _ => rfl),
      (good_roots ..).H_zero (f := (0 : _ →+ a.Label) ∘ (h.right.note + h.push.sig))
          (fun _ _ => rfl),
      add_zero] at i
  exact i

end Hinge

open scoped Classical in
/-- Hinge absorption; tests all hinges. -/
def Pile.Steady (p : Pile t r a) (δ : ℝ) :=
  ∀ h : Hinge p, h.gain ≤ δ

open scoped Classical in
lemma Pile.Steady.mono {p : Pile t r a} {d e : ℝ} (h : p.Steady d) (m : d ≤ e) :
    p.Steady e := fun w => (h w).trans m

open scoped Classical in
lemma Pile.Steady.full {p : Pile t r a} (e : p.e = a.vol) : p.Steady 0 :=
  fun w => sub_nonpos.mpr (w.z.cap.trans e.ge)

end OAI.NumberTheory.EllipticRank.Gate
