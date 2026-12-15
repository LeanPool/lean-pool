/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cut
public import LeanPool.BealConjecture.Band
public import LeanPool.BealConjecture.Cone.Environment
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Defs

/-! # Test in the Window Price development -/

@[expose] public section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

open scoped Classical in
/-- Multiplexed variant of ψ, taking the ratio (lo / hi) as argument. -/
def psi (z : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant - Real.log (1-z) - z * Real.log z / (1-z)) / 2

section
variable (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)

open scoped Classical in
/-- A local tap request with a cut and an evaluation map. -/
@[ext] structure Tap where
  /-- The cut of `Tap`, of type `Cut`. -/
  cut : Cut
  /-- The `x` input of `Tap`, of type `X → 𝓞 K`. -/
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  /-- Ask for the output mod `m`; `m=0` denotes an exact tap. -/
  m : ℕ

open scoped Classical in
/-- The local data defining a window test. -/
@[ext] structure Win where
  /-- The cut of `Win`, of type `Cut`. -/
  cut : Cut
  /-- The `x` input of `Win`, of type `X → 𝓞 K`. -/
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  /-- Denominator. Ask for the window on integral signal `x`, with
  `κ * ν(d) / r` added to its top at frequency `r`. -/
  d : 𝓞 K
  ne : d ≠ 0
  /-- Requested archimedean discount, in units of `κ / band.hi`.
  Not used at runtime. -/
  tau : ℝ
  nonneg : 0 ≤ tau

open scoped Classical in
/-- One command in a window-price test. -/
inductive Cmd where
  | tap (t : Tap K A)
  | win (w : Win K A) (D : Band)

open scoped Classical in
/-- Instructions for a joint measurement. Later we restrict to finite nonempty `X`. -/
abbrev Test := Multiset (Cmd K A × ℝ)
end

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}

open scoped Classical in
/-- The marker of type `Win K A` used in the window price calculus. -/
@[simps!] def Win.marker (I : Sector) (x : X → 𝓞 K) (tx : A.Typed I x) : Win K A :=
  ⟨.full I, x, tx, 1, one_ne_zero, 0, le_rfl⟩

open scoped Classical in
/-- The pullback of type `Tap K E` used in the window price calculus. -/
@[simps] def Tap.pull {f : Y → X} (hf : E.Local A f) (t : Tap K A) : Tap K E :=
  {t with x := t.x ∘ f, typed := t.typed.comp hf}

open scoped Classical in
/-- The pullback of type `Win K E` used in the window price calculus. -/
@[simps] def Win.pull {f : Y → X} (hf : E.Local A f) (w : Win K A) : Win K E :=
  {w with x := w.x ∘ f, typed := w.typed.comp hf}

open scoped Classical in
/-- Pull a command back along a local map of environments. -/
@[simp] def Cmd.pull {f : Y → X} (hf : E.Local A f) : Cmd K A → Cmd K E
  | .tap t => .tap (t.pull hf)
  | .win w D => .win (w.pull hf) D

open scoped Classical in
/-- Fee's intrinsic size term for a window. -/
def Win.rms [Finite X] (w : Win K A) : ℝ :=
  letI := Fintype.ofFinite X
  Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) + Real.exp (2*w.tau) *
    (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2)) / 2

open scoped Classical in
/-- The fee attached to a window-price command. -/
@[simp] def Cmd.fee [Finite X] : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (psi (D.lo / D.hi) + w.rms)

open scoped Classical in
/-- The discount of type `Cmd K A → ℝ | .tap _ => 0 | .win w D => w.tau / D.hi` used in the
  window price calculus. -/
@[simp] def Cmd.discount : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.tau / D.hi

namespace Test

open scoped Classical in
/-- The run of type `Test K A` used in the window price calculus. -/
def run (c : Cmd K A) (h : ℝ) : Test K A := {(c, h)}

open scoped Classical in
/-- The tap request for the window price calculus, given by `run (.tap t)`. -/
abbrev tap (t : Tap K A) : ℝ → Test K A := run (.tap t)

open scoped Classical in
/-- The win for the window price calculus, given by `run (.win w D)`. -/
abbrev win (w : Win K A) (D : Band) : ℝ → Test K A := run (.win w D)

open scoped Classical in
/-- The pullback for the window price calculus, given by `Multiset.mapAddMonoidHom fun ch =>
  (ch.1.pull hf, ch.2)`. -/
def pull {f : Y → X} (hf : E.Local A f) : Test K A →+ Test K E :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.pull hf, ch.2)

open scoped Classical in
/-- The rescaling for the window price calculus, given by `Multiset.mapAddMonoidHom fun ch =>
  (ch.1, g * ch.2)`. -/
def scale (g : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, g * ch.2)

open scoped Classical in
/-- The discount for the window price calculus, given by `Multiset.mapAddMonoidHom fun ch =>
  (ch.1, ch.2 - κ * ch.1.discount)`. -/
def discount (κ : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount)

open scoped Classical in
/-- Sum of window fees, before multiplication by `κ`. -/
def fee [Finite X] : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.fee)

open scoped Classical in
/-- The all condition, expressed by `∀ w D h, (.win w D, h) ∈ t → p w`. -/
def All (p : Win K A → Prop) (t : Test K A) : Prop :=
  ∀ w D h, (.win w D, h) ∈ t → p w

open scoped Classical in
/-- Only taps -/
abbrev Taps : Test K A → Prop := All (fun _ => False)

open scoped Classical in
/-- Integral (trivial denominators) with no requested discount -/
abbrev Pure : Test K A → Prop := All (fun w => w.d = 1 ∧ w.tau = 0)

open scoped Classical in
/-- No denominators outside `s` -/
abbrev Covered (s : Finset (FinPlace K)) : Test K A → Prop :=
  All (fun w => ∀ v : FinPlace K, v ∉ s → v.abv w.d = 1)

omit [NumberField K] in
@[simp] theorem pull_run {f : Y → X} (hf : E.Local A f) (c : Cmd K A) (h : ℝ) :
    (run c h).pull hf = run (c.pull hf) h := by simp [run, pull]

open scoped Classical in
@[simp] theorem fee_run [Finite X] (c : Cmd K A) (h : ℝ) :
    (run c h).fee = c.fee := by simp [run, fee]

variable (t t' : Test K A)

section
omit [NumberField K]

open scoped Classical in
@[elab_as_elim] theorem induct {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (run : ∀ c h, p (run c h)) (add : ∀ a b, p a → p b → p (a + b)) : p t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons ch t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (run ch.1 ch.2) ih

open scoped Classical in
@[elab_as_elim] theorem induct2 {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (tap : ∀ x h, p (tap x h)) (win : ∀ x D h, p (win x D h))
    (add : ∀ a b, p a → p b → p (a + b)) : p t := by
  refine induct t zero ?_ add
  rintro (x|w) h
  · exact tap _ _
  · exact win _ _ _

open scoped Classical in
@[simp] theorem scale_run (g : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).scale g = run c (g*h) := by simp [run, scale]

open scoped Classical in
@[simp] theorem discount_run (κ : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).discount κ = run c (h - κ*c.discount) := by simp [run, discount]

open scoped Classical in
@[simp] theorem scale_one : t.scale 1 = t := by
  induction t using induct <;> simp_all

open scoped Classical in
theorem scale_scale (g h : ℝ) : (t.scale g).scale h = t.scale (h*g) := by
  induction t using induct <;> simp_all [mul_assoc]

open scoped Classical in
theorem pull_scale {f : Y → X} (hf : E.Local A f) (g : ℝ) :
    (t.scale g).pull hf = (t.pull hf).scale g := by
  induction t using induct <;> simp_all

variable (p : Win K A → Prop)

open scoped Classical in
@[simp] theorem all_zero : All p 0 := by simp [All]
open scoped Classical in
@[simp] theorem all_tap (c : Tap K A) (h : ℝ) : (tap c h).All p := by
  simp [All, tap, run]
open scoped Classical in
@[simp] theorem all_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).All p ↔ p w := by
  simp only [All, win, run, Multiset.mem_singleton, Prod.mk.injEq, Cmd.win.injEq, and_imp]
  exact ⟨fun e => e _ _ _ rfl rfl rfl, by rintro a _ _ _ rfl _ _; exact a⟩
open scoped Classical in
@[simp] theorem all_add : (t + t').All p ↔ t.All p ∧ t'.All p := by
  simp [All, or_imp, forall_and]
open scoped Classical in
@[simp] theorem all_sum {ι : Type*} (s : Finset ι) (f : ι → Test K A) :
    (∑ i ∈ s, f i).All p ↔ ∀ i ∈ s, (f i).All p := by
  induction s using Finset.induction_on <;> simp_all

open scoped Classical in
@[simp] theorem all_scale (g : ℝ) : (t.scale g).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all
open scoped Classical in
@[simp] theorem all_discount (κ : ℝ) : (t.discount κ).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all

variable {t}

open scoped Classical in
theorem Taps.pure (ht : t.Taps) : t.Pure :=
  fun _ _ _ h => (ht _ _ _ h).elim

open scoped Classical in
theorem Pure.discount (ht : t.Pure) (κ : ℝ) : t.discount κ = t := by
  induction t using induct2 <;> simp_all
end

open scoped Classical in
@[simp] theorem fee_scale [Finite X] (g : ℝ) : (t.scale g).fee = t.fee := by
  induction t using induct <;> simp_all

variable {t}

open scoped Classical in
theorem Pure.covered (ht : t.Pure) (s : Finset (FinPlace K)) : t.Covered s := by
  intro w D h hmem v _
  simp [(ht w D h hmem).1]

open scoped Classical in
theorem Taps.fee [Finite X] (ht : t.Taps) : t.fee = 0 := by
  induction t using induct2 <;> simp_all

end Test

end OAI.NumberTheory.Beal.WindowPrice
