/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeTransport.Basic

/-! # Finite propagation speed and dependence

Candidate model only. Claims only what Lean proves.

The update at `(t+2, x)` reads only the fields at time `t+1` at sites `x-1,
x, x+1` (mirror at the origin) and time `t` at site `x`. Two-step induction
turns that one-step locality into exact causality statements: support
expands by at most one site per step on each side, the value at `(t, x)`
depends only on initial data in the cone `|y - x| ≤ t`, and a spike front
really does move at speed one when `c ≠ 0`, so the bound is sharp and not an
artefact of a weak proof.

This is the propagation and causality content of the project. It is distinct
from StringModes (spectrum) and from BounceInterface (reflection at an
interface): no eigenvalue, reflection coefficient, or impedance appears
here. Background and credit fences are in `Basic`: Zenodo
10.5281/zenodo.24525538 is CC BY background, the C19 foundation is Greg D.
Partin's, credited distinctly and not as coauthorship. -/

namespace LeanPool.LatticeTransport

public section

/-- Initial field supported at or left of `b`. -/ @[expose] def SupportedRight
(u : Nat → Rat) (b : Nat) : Prop := ∀ x, b < x → u x = 0

/-- Initial field supported at or right of `a`. -/
@[expose] def SupportedLeft (u : Nat → Rat)
    (a : Nat) : Prop :=
  ∀ x, x < a → u x = 0

/-- Agreement of two initial pairs on the dependence cone of `(t, x)`: sites `y`
with `y ≤ x + t` and `x ≤ y + t`, the `Nat` form of `|y - x| ≤ t`. -/
@[expose] def ConeAgree (u0 u1 v0 v1 : Nat → Rat)
    (t x : Nat) : Prop :=
  ∀ y, y ≤ x + t → x ≤ y + t →
    u0 y = v0 y ∧ u1 y = v1 y

/-! ## Support expands at most one site per step -/
theorem finite_speed_right {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u) {b : Nat}
    (h0 : SupportedRight (u 0) b)
    (h1 : SupportedRight (u 1) b) :
    ∀ t x, b + t < x → u t x = 0 := by
  intro t
  induction t using two_step_induction with
  | h0 => intro x hx; exact h0 x (by omega)
  | h1 => intro x hx; exact h1 x (by omega)
  | hs t ih1 ih2 =>
    intro x hx
    rw [hu t x]
    unfold stepField
    cases x with
    | zero => omega
    | succ x =>
      rw [lap_succ_site]
      have e1 : u (t + 1) (x + 1) = 0 := ih2 _ (by omega)
      have e2 : u t (x + 1) = 0 := ih1 _ (by omega)
      have e3 : u (t + 1) (x + 2) = 0 := ih2 _ (by omega)
      have e4 : u (t + 1) x = 0 := ih2 _ (by omega)
      rw [e1, e2, e3, e4]; grind

theorem finite_speed_left {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u) {a : Nat}
    (h0 : SupportedLeft (u 0) a)
    (h1 : SupportedLeft (u 1) a) :
    ∀ t x, x + t < a → u t x = 0 := by
  intro t
  induction t using two_step_induction with
  | h0 => intro x hx; exact h0 x (by omega)
  | h1 => intro x hx; exact h1 x (by omega)
  | hs t ih1 ih2 =>
    intro x hx
    rw [hu t x]
    unfold stepField
    cases x with
    | zero =>
      rw [lap_zero_site]
      have e1 : u (t + 1) 0 = 0 := ih2 _ (by omega)
      have e2 : u t 0 = 0 := ih1 _ (by omega)
      have e3 : u (t + 1) 1 = 0 := ih2 _ (by omega)
      rw [e1, e2, e3]; grind
    | succ x =>
      rw [lap_succ_site]
      have e1 : u (t + 1) (x + 1) = 0 := ih2 _ (by omega)
      have e2 : u t (x + 1) = 0 := ih1 _ (by omega)
      have e3 : u (t + 1) (x + 2) = 0 := ih2 _ (by omega)
      have e4 : u (t + 1) x = 0 := ih2 _ (by omega)
      rw [e1, e2, e3, e4]; grind

/-- Main: finite propagation speed. Data supported in `[a, b]` at times `0`
and `1` stays inside `[a - t, b + t]` at time `t`, in the exact `Nat` form:
zero strictly right of `b + t` and zero where `x + t < a`. One site per
step, no faster, for every coupling `c`, including unstable ones. -/
theorem finite_speed {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u) {a b : Nat}
    (h0r : SupportedRight (u 0) b)
    (h1r : SupportedRight (u 1) b)
    (h0l : SupportedLeft (u 0) a)
    (h1l : SupportedLeft (u 1) a) :
    ∀ t x, (b + t < x → u t x = 0)
      ∧ (x + t < a → u t x = 0) := by
  intro t x
  exact ⟨fun hx =>
      finite_speed_right hu h0r h1r t x hx,
    fun hx => finite_speed_left hu h0l h1l t x hx⟩

/-- Arrival-time form: a nonzero value at `(t, x)` from data supported in `[a,
b]` forces `x ≤ b + t` and `a ≤ x + t`. A signal needs at least `x - b`
steps to reach a site right of the support. -/
theorem arrival_time {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u) {a b : Nat}
    (h0r : SupportedRight (u 0) b)
    (h1r : SupportedRight (u 1) b)
    (h0l : SupportedLeft (u 0) a)
    (h1l : SupportedLeft (u 1) a)
    {t x : Nat} (hne : u t x ≠ 0) :
    x ≤ b + t ∧ a ≤ x + t := by
  constructor
  · by_cases h : x ≤ b + t
    · exact h
    · exact absurd
        (finite_speed_right hu h0r h1r t x (by omega))
        hne
  · by_cases h : a ≤ x + t
    · exact h
    · exact absurd
        (finite_speed_left hu h0l h1l t x (by omega))
        hne

/-! ## Domain of dependence -/
/-- Main: domain of dependence. If two solutions have initial pairs agreeing
on the cone `|y - x| ≤ t`, they agree at `(t, x)`. Changing initial data
outside the cone cannot change the value inside it, at any coupling. -/
theorem domain_of_dependence {c : Rat}
    {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v) :
    ∀ t x, ConeAgree (u 0) (u 1) (v 0) (v 1) t x →
      u t x = v t x := by
  intro t
  induction t using two_step_induction with
  | h0 =>
    intro x hagree
    exact (hagree x (by omega) (by omega)).1
  | h1 =>
    intro x hagree
    exact (hagree x (by omega) (by omega)).2
  | hs t ih1 ih2 =>
    intro x hagree
    rw [hu t x, hv t x]
    unfold stepField
    cases x with
    | zero =>
      rw [lap_zero_site, lap_zero_site]
      have e1 : u (t + 1) 0 = v (t + 1) 0 := by
        apply ih2 0
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      have e2 : u t 0 = v t 0 := by
        apply ih1 0
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      have e3 : u (t + 1) 1 = v (t + 1) 1 := by
        apply ih2 1
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      rw [e1, e2, e3]
    | succ x =>
      rw [lap_succ_site, lap_succ_site]
      have e1 : u (t + 1) (x + 1) = v (t + 1) (x + 1) := by
        apply ih2 (x + 1)
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      have e2 : u t (x + 1) = v t (x + 1) := by
        apply ih1 (x + 1)
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      have e3 : u (t + 1) (x + 2) = v (t + 1) (x + 2) := by
        apply ih2 (x + 2)
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      have e4 : u (t + 1) x = v (t + 1) x := by
        apply ih2 x
        intro y hy1 hy2
        exact hagree y (by omega) (by omega)
      rw [e1, e2, e3, e4]

/-- Perturbation form: a perturbation of the initial pair supported strictly
right of `b` cannot affect sites `x` with `x + t ≤ b` at time `t`. -/
theorem perturbation_cannot_arrive_early {c : Rat}
    {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v) {b t x : Nat}
    (hagree : ∀ y, y ≤ b →
      u 0 y = v 0 y ∧ u 1 y = v 1 y)
    (hx : x + t ≤ b) :
    u t x = v t x := by
  apply domain_of_dependence hu hv t x
  intro y hy1 hy2
  exact hagree y (by omega)

/-- The cone grows by exactly the sites the update can read: agreement on the
cone of radius `t + 2` implies agreement on the three radius-`t + 1` cones
of the neighbours and the radius-`t` cone of the site itself. This nesting
is the induction step, stated on its own. -/
theorem cone_nesting {u0 u1 v0 v1 : Nat → Rat}
    {t x : Nat}
    (h : ConeAgree u0 u1 v0 v1 (t + 2) x) :
    ConeAgree u0 u1 v0 v1 (t + 1) (x + 1)
      ∧ ConeAgree u0 u1 v0 v1 t x
      ∧ (1 ≤ x →
          ConeAgree u0 u1 v0 v1 (t + 1) (x - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy1 hy2
    exact h y (by omega) (by omega)
  · intro y hy1 hy2
    exact h y (by omega) (by omega)
  · intro hx y hy1 hy2
    exact h y (by omega) (by omega)

/-! ## The front is sharp -/
theorem spike_supported_right (a : Nat) :
    SupportedRight (deltaAt a) a := by
  intro x hx; exact deltaAt_of_ne (by omega)

theorem spike_supported_left (a : Nat) :
    SupportedLeft (deltaAt a) a := by
  intro x hx; exact deltaAt_of_ne (by omega)

theorem zero_supported_right (b : Nat) :
    SupportedRight (fun _ => (0 : Rat)) b := by intro x _; rfl

theorem zero_supported_left (a : Nat) :
    SupportedLeft (fun _ => (0 : Rat)) a := by intro x _; rfl

/-- Stronger vanishing for the released spike: at time `s` every site `x ≥
s` is still zero, because the spike only exists from time `1`. -/
theorem spike_front_vanishes (c : Rat) :
    ∀ s x, s ≤ x →
      evolve c (fun _ => 0) (deltaAt 0) s x = 0 := by
  intro s
  induction s using two_step_induction with
  | h0 => intro x _; rfl
  | h1 =>
    intro x hx
    show deltaAt 0 x = 0
    exact deltaAt_of_ne (by omega)
  | hs s ih1 ih2 =>
    intro x hx
    have hsol : Sol c (evolve c (fun _ => 0)
        (deltaAt 0)) :=
      (evolve_is_solution c _ _).2.2
    rw [hsol s x]
    unfold stepField
    cases x with
    | zero => omega
    | succ x =>
      rw [lap_succ_site]
      have e1 : evolve c (fun _ => 0) (deltaAt 0)
          (s + 1) (x + 1) = 0 := ih2 _ (by omega)
      have e2 : evolve c (fun _ => 0) (deltaAt 0)
          s (x + 1) = 0 := ih1 _ (by omega)
      have e3 : evolve c (fun _ => 0) (deltaAt 0)
          (s + 1) (x + 2) = 0 := ih2 _ (by omega)
      have e4 : evolve c (fun _ => 0) (deltaAt 0)
          (s + 1) x = 0 := ih2 _ (by omega)
      rw [e1, e2, e3, e4]
      grind

/-- Front amplitude of a spike released at the origin at time `1`: at time `t +
1` the leading site `t` carries exactly `c ^ t`. Each step the front is fed
only by the previous front site, through one factor of `c`. -/
theorem front_amplitude (c : Rat) :
    ∀ t, evolve c (fun _ => 0) (deltaAt 0) (t + 1)
        t = c ^ t := by
  intro t
  induction t with
  | zero =>
    show deltaAt 0 0 = c ^ 0
    rw [deltaAt_self]
    grind
  | succ t ih =>
    have hsol : Sol c (evolve c (fun _ => 0)
        (deltaAt 0)) :=
      (evolve_is_solution c _ _).2.2
    have hsupp : ∀ s x, s < x →
        evolve c (fun _ => 0) (deltaAt 0) s x = 0 := by
      intro s x hx
      have h := finite_speed_right hsol
        (b := 0) (zero_supported_right 0)
        (spike_supported_right 0) s x
      apply h
      omega
    have hstep := hsol t (t + 1)
    unfold stepField lap at hstep
    have eleft : leftNb
        (evolve c (fun _ => 0) (deltaAt 0) (t + 1))
        (t + 1)
        = evolve c (fun _ => 0) (deltaAt 0) (t + 1) t :=
      rfl
    have e1 : evolve c (fun _ => 0) (deltaAt 0)
        (t + 1) (t + 1) = 0 :=
      spike_front_vanishes c _ _ (by omega)
    have e2 : evolve c (fun _ => 0) (deltaAt 0)
        t (t + 1) = 0 := hsupp _ _ (by omega)
    have e3 : evolve c (fun _ => 0) (deltaAt 0)
        (t + 1) (t + 2) = 0 := hsupp _ _ (by omega)
    rw [eleft, e1, e2, e3, ih] at hstep
    have h2 : t + 1 + 1 = t + 2 := by omega
    rw [h2, hstep, pow_succ_eq]
    grind

/-- Main: speed one is attained. For `c ≠ 0` the spike front at time `t + 1`
sits exactly at site `t` with nonzero amplitude `c ^ t`, and every site
beyond it is still exactly zero. Finite speed is sharp; no slower universal
bound exists. -/
theorem front_sharp {c : Rat} (hc : c ≠ 0) :
    ∀ t, evolve c (fun _ => 0) (deltaAt 0) (t + 1)
        t = c ^ t
      ∧ evolve c (fun _ => 0) (deltaAt 0) (t + 1)
          t ≠ 0
      ∧ ∀ x, t < x →
          evolve c (fun _ => 0) (deltaAt 0) (t + 1) x
            = 0 := by
  intro t
  have hsol : Sol c (evolve c (fun _ => 0)
      (deltaAt 0)) :=
    (evolve_is_solution c _ _).2.2
  refine ⟨front_amplitude c t, ?_, ?_⟩
  · rw [front_amplitude c t]
    exact pow_ne_zero hc t
  · intro x hx
    exact spike_front_vanishes c _ _ (by omega)

/-- Zero coupling has no moving front: one step later the would-be front site is
still zero. Sharpness needs `c ≠ 0`, and this is the fence. -/
theorem front_absent_zero_coupling :
    ∀ t, evolve 0 (fun _ => 0) (deltaAt 0) (t + 2)
        (t + 1) = 0 := by
  intro t
  have h := front_amplitude 0 (t + 1)
  rw [pow_succ_eq] at h
  grind

/-! ## No superluminal signal, packaged -/
/-- Main: no superluminal signal in this model. From data supported in `[a,
b]`: values outside the expanding support are exactly zero, nonzero values
obey the arrival-time bounds, and initial changes outside the dependence
cone change nothing inside it. All three are exact, for every coupling,
stable or not. -/
theorem no_superluminal_signal {c : Rat}
    {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v) {a b : Nat}
    (h0r : SupportedRight (u 0) b)
    (h1r : SupportedRight (u 1) b)
    (h0l : SupportedLeft (u 0) a)
    (h1l : SupportedLeft (u 1) a) :
    (∀ t x, b + t < x → u t x = 0)
      ∧ (∀ t x, x + t < a → u t x = 0)
      ∧ (∀ t x, u t x ≠ 0 →
          x ≤ b + t ∧ a ≤ x + t)
      ∧ (∀ t x,
          ConeAgree (u 0) (u 1) (v 0) (v 1) t x →
          u t x = v t x) := by
  refine ⟨fun t x hx =>
      finite_speed_right hu h0r h1r t x hx,
    fun t x hx =>
      finite_speed_left hu h0l h1l t x hx,
    fun t x hne =>
      arrival_time hu h0r h1r h0l h1l hne,
    fun t x hagree =>
      domain_of_dependence hu hv t x hagree⟩
end

end LeanPool.LatticeTransport
