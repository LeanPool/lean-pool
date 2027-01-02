/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Drum.Space
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Drum.Form
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Measure
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Slot
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Space

/-! # Liveness and holding under ear restrictions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

variable (t : Theater) {r : Shard} (a : Shape (t.g r))

open scoped Classical in
/-- One wire signal. -/
abbrev ear (x : t.Wire a) (f : t.Ω r → a.Label) : t.Ω r → t.R :=
  fun u => t.see a (f u) x

open scoped Classical in
/-- Sector typing on each wire in the lab (contrast `Tone` on
ordinary packets, `Tuned` which additionally concerns SKUs). -/
def Tune (f : t.Ω r → a.Label) : Prop :=
  ∀ x, Typed (t.air a x) (t.ear a x f)

variable {t a} {f g : t.Ω r → a.Label} {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}

open scoped Classical in
lemma live_ear (l : τ.Live G f) (x) : τ.Live G (t.ear a x f) :=
  l.map (fun y => t.see a y x)

open scoped Classical in
lemma ear_live (l : ∀ x, τ.Live G (t.ear a x f)) : τ.Live G f :=
  (Live.pi (f := t.see a ∘ f) l).of (fun _ _ h => (t.see a).injective h)

open scoped Classical in
lemma held_ear {R : Realm (t.space r)} {p} (h : R.Holds f p) (x) :
    R.Holds (t.ear a x f) p :=
  h.map (fun y => t.see a y x)

open scoped Classical in
lemma ear_held {R : Realm (t.space r)} {p} (h : ∀ x, R.Holds (t.ear a x f) p) :
    R.Holds f p :=
  R.read _ h (fun _ _ e => (t.see a).injective (funext e))

open scoped Classical in
lemma ear_add (x) : t.ear a x (f+g) = t.ear a x f + t.ear a x g := by
  funext; simp [ear]
open scoped Classical in
lemma ear_neg (x) : t.ear a x (-f) = -t.ear a x f := by
  funext; simp [ear]
open scoped Classical in
lemma ear_sub (x) : t.ear a x (f-g) = t.ear a x f - t.ear a x g := by
  funext; simp [ear]
open scoped Classical in
lemma ear_zero (x) : t.ear a x 0 = 0 := by
  funext; simp [ear]

open scoped Classical in
lemma ear_agree (h : ∀ x, Agree (t.ear a x f) (t.ear a x g)) : Agree f g := by
  intro R p
  refine ear_held fun x => ?_
  rw [ear_sub]
  exact h x R p

open scoped Classical in
lemma agree_ear (h : Agree f g) (x) : Agree (t.ear a x f) (t.ear a x g) := by
  intro R p
  rw [← ear_sub]
  exact held_ear (h R p) _

variable {b : Shape (t.g r)}

open scoped Classical in
lemma ear_map (e : a.Hom b) (x : t.Wire b) :
    t.ear b x (fun u j => e (f u j)) =
      ∑ᶠ z : Fiber a (b.cell x.2), fun u => cf e x.2 z * t.ear a (x.1,z) f u := by
  funext u
  let := Fintype.ofFinite (Fiber a (b.cell x.2))
  simp_rw [finsum_eq_sum_of_fintype,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  exact cf_fiber e _ _

open scoped Classical in
lemma cheap_register (h : ∀ x, Cheap (t.ear a x f) (t.cap r (t.air a x))) : Cheap f a.vol := by
  rw [← t.caps a]
  exact Cheap.reflect (t.see a).injective (.pi h)

open scoped Classical in
lemma cheap_cap {k : Sector (Housing.Axis t.d)} {x : t.Ω r → t.R} (h : Typed k x) :
    Cheap x (t.cap r k) := by
  have i := Cheap.typed h
  rwa [t.DZ, ← div_eq_mul_inv] at i

namespace Tune

open scoped Classical in
lemma add (h : t.Tune a f) (j : t.Tune a g) : t.Tune a (f+g) := by
  intro x; rw [ear_add]; exact (h x).add (j x)
open scoped Classical in
lemma neg (h : t.Tune a f) : t.Tune a (-f) := by
  intro x; rw [ear_neg]; exact (h x).neg
open scoped Classical in
lemma sub (h : t.Tune a f) (j : t.Tune a g) : t.Tune a (f-g) := by
  intro x; rw [ear_sub]; exact (h x).sub (j x)
open scoped Classical in
lemma zero : t.Tune a 0 := by intro x; rw [ear_zero]; exact .zero

open scoped Classical in
lemma color (h : t.Tune a f) (x) : Colorful (t.ear a x f) := (h x).color

open scoped Classical in
lemma cheap (h : t.Tune a f) : Cheap f a.vol :=
  cheap_register (fun x => cheap_cap (h x))

open scoped Classical in
lemma map (h : t.Tune a f) (e : a.Hom b) : t.Tune b (fun u j => e (f u j)) := by
  intro x
  rw [ear_map]
  refine typed_fin fun z => ?_
  have m : t.air a (x.1,z) = t.air b x := congrArg (t.site x.1.2) z.property
  rw [← m]
  exact (h _).map (cf e x.2 z * ·)

open scoped Classical in
lemma pi {I : Type} [Finite I] {a : I → Shape (t.g r)} {f : ∀ i, t.Ω r → (a i).Label}
    (h : ∀ i, t.Tune (a i) (f i)) :
    t.Tune (.pi a) (fun u j i => f i u j) :=
  fun x => h x.2.1 (x.1,x.2.2)

open scoped Classical in
lemma prod {g : t.Ω r → b.Label} (h : t.Tune a f) (i : t.Tune b g) :
    t.Tune (a.prod b) (fun u j => (f u j, g u j)) := by
  rintro ⟨w,x|y⟩
  · exact h (w,x)
  · exact i (w,y)

open scoped Classical in
lemma perm (h : t.Tune a f) (π : (t.lab r).Perm) :
    t.Tune a (f ∘ π.act) := fun x => (h x).perm π

end Tune
end Theater
end OAI.NumberTheory.EllipticRank.Gate
