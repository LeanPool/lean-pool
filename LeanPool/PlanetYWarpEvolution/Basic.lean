/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Planet Y warp evolution: the specified model

Candidate only. No discovery claim. Claims only what
Lean proves.

This project is about *evolution and attainment* of a
declared warp state, not about re-proving the static
Planet Y record. The static record (reproduction
enclosures, classifier tiers, degradation index,
hiding states) is the companion PlanetYWarp package.
Here a specified discrete dynamics is declared once,
iterated exactly over `Rat`, and the questions are
dynamical: where does the evolved state go, what does
it attain in finite time, what can it never attain,
and what explicit construction attains a prescribed
target.

The specified state carries three things:

* a warp tilt vector in a rational two-component
  chart (degrees from the reference plane, resolved
  along two declared axes; no trigonometry is
  evaluated anywhere in this package);
* a significance accumulator `deltaLogL`, carried in
  the declared convention `sigma^2 = 2 * deltaLogL`,
  so the candidate floor, evidence bar, discovery
  bar, and kill line are exact rationals in
  `deltaLogL` units and no square root is evaluated;
* a sample count, grown by a declared batch size at
  every step.

One step does three declared things at once: the tilt
deviation from a declared forced plane (the plane a
hypothetical perturber would impose) is precessed by
a declared rational rotation and contracted by a
declared retention factor; `deltaLogL` gains a
declared batch gain; the sample grows by the batch.

Every parameter is a declared model input. Nothing
here derives a perturber, a warp, a significance, or
a planet from dynamics, and no step of the evolution
is an observation. The declared numerical inputs are
the 2026-12-26 reproduction and stress-test record:
reproduction significance `2.714` sigma on the
Table 1 sample (`n = 46`, `deltaLogL = 3.68`), and
independent-classifier tier readings `1.978`,
`1.608`, `1.156`, `0.63`, `0.329` sigma, every one
below the `2` sigma candidate floor. Planet Y itself
is the candidate of Siraj, Chyba and Tremaine
(2025), "Measuring the Mean Plane of the Distant
Kuiper Belt", arXiv:2508.14156, MNRAS 543,
L27-L33, doi:10.1093/mnrasl/slaf091, cited for
declared inputs only; no text, table, or code of
that paper is reproduced.

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source by Joe
Bolle and Kai), and the Planet Y stress-test record,
Zenodo DOI 10.5281/zenodo.25661461 (Apache-2.0).
The wider programme's C19 lattice foundation is
Greg D. Partin's construction (c19-core,
MIT-licensed), credited distinctly; Partin is not a
coauthor here, no C19 result is used, and no
derivation of this dynamics from C19 is claimed.
-/

namespace LeanPool.PlanetYWarpEvolution

public section

/-! ## Rational powers, by recursion

Core `Rat` has no Mathlib power lemmas in scope, so
the package carries its own exact power, defined by
recursion on the exponent. Every power identity used
later is proved here once. -/

/-- Exact rational power `a ^ t`, by recursion on `t`:
`powR a 0 = 1`, `powR a (t + 1) = powR a t * a`. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | t + 1 => powR a t * a

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (t : Nat) :
    powR a (t + 1) = powR a t * a := rfl

theorem powR_one (a : Rat) : powR a 1 = a := by
  rw [powR_succ, powR_zero]; grind

theorem powR_two (a : Rat) : powR a 2 = a * a := by
  rw [powR_succ, powR_one]

theorem powR_add (a : Rat) (s t : Nat) :
    powR a (s + t) = powR a s * powR a t := by
  induction t with
  | zero => simp [powR]
  | succ t ih =>
    have h : s + (t + 1) = (s + t) + 1 := by omega
    rw [h, powR_succ, powR_succ, ih]; grind

theorem powR_mul_base (a b : Rat) (t : Nat) :
    powR (a * b) t = powR a t * powR b t := by
  induction t with
  | zero => simp [powR]
  | succ t ih => rw [powR_succ, powR_succ, powR_succ, ih]; grind

theorem powR_powR (a : Rat) (s t : Nat) :
    powR (powR a s) t = powR a (s * t) := by
  induction t with
  | zero => simp [powR]
  | succ t ih =>
    have h : s * (t + 1) = s * t + s := Nat.mul_succ s t
    rw [powR_succ, ih, h, powR_add]

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (t : Nat) :
    0 ≤ powR a t := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih => rw [powR_succ]; exact Rat.mul_nonneg ih ha

theorem powR_pos {a : Rat} (ha : 0 < a) (t : Nat) :
    0 < powR a t := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih => rw [powR_succ]; exact Rat.mul_pos ih ha

theorem powR_ne_zero {a : Rat} (ha : a ≠ 0) (t : Nat) :
    powR a t ≠ 0 := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih =>
    rw [powR_succ]
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact ih h1
    · exact ha h1

theorem powR_eq_zero_iff {a : Rat} {t : Nat} (ht : 0 < t) :
    powR a t = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · exact absurd h (powR_ne_zero ha t)
  · intro h
    subst h
    cases t with
    | zero => omega
    | succ t => rw [powR_succ]; grind

/-- A retention factor in `[0, 1]` never grows under
iteration: `powR a t ≤ 1`. -/
theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (t : Nat) : powR a t ≤ 1 := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih =>
    rw [powR_succ]
    by_cases h : powR a t * a ≤ 1
    · exact h
    · have hpos : 0 ≤ powR a t := powR_nonneg ha0 t
      have hmul : powR a t * a ≤ powR a t * 1 :=
        Rat.mul_le_mul_of_nonneg_left ha1 hpos
      grind

/-- A strict retention factor shrinks strictly at
every step once the power is positive. -/
theorem powR_succ_lt {a : Rat} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Nat) : powR a (t + 1) < powR a t := by
  rw [powR_succ]
  have hpos : 0 < powR a t := powR_pos ha0 t
  have hmul : powR a t * a < powR a t * 1 :=
    Rat.mul_lt_mul_of_pos_left ha1 hpos
  grind

theorem powR_mono_step {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (t : Nat) : powR a (t + 1) ≤ powR a t := by
  rw [powR_succ]
  have hpos : 0 ≤ powR a t := powR_nonneg ha0 t
  have hmul : powR a t * a ≤ powR a t * 1 :=
    Rat.mul_le_mul_of_nonneg_left ha1 hpos
  grind

/-- Squared retention: `powR (a * a) t` is the square
of `powR a t`, the form distance scaling takes. -/
theorem powR_sq (a : Rat) (t : Nat) :
    powR (a * a) t = powR a t * powR a t := by
  rw [powR_mul_base]

/-! ## Squared rationals -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : (0 : Rat) ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have := Rat.mul_pos (show (0 : Rat) < -a by grind)
      (show (0 : Rat) < -a by grind)
    grind

theorem eq_zero_of_sq_eq_zero {a : Rat} (h : a * a = 0) :
    a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact h1

theorem mul_le_mul_of_nonneg {a b c : Rat} (hc : 0 ≤ c)
    (h : a ≤ b) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos {a b c : Rat} (hc : 0 < c)
    (h : a < b) : c * a < c * b :=
  Rat.mul_lt_mul_of_pos_left h hc

/-! ## The tilt chart

A tilt is a pair of exact rationals: degrees from the
reference plane along two declared axes. The chart is
flat by declaration; spherical corrections are not
modelled and no trigonometric function is evaluated.
Squared distance in the chart is the package's
distance notion, stated as such wherever used. -/

/-- A warp tilt vector in the rational chart. -/
structure Tilt where
  x : Rat
  y : Rat
deriving DecidableEq

/-- The zero tilt: the reference plane itself. -/
@[expose] def tiltZero : Tilt := ⟨0, 0⟩

/-- Componentwise addition of tilts. -/
@[expose] def tiltAdd (u v : Tilt) : Tilt :=
  ⟨u.x + v.x, u.y + v.y⟩

/-- Componentwise subtraction of tilts. The deviation
of a warp from its forced plane is a subtraction. -/
@[expose] def tiltSub (u v : Tilt) : Tilt :=
  ⟨u.x - v.x, u.y - v.y⟩

/-- Scalar multiple of a tilt. Retention acts by
scaling the deviation. -/
@[expose] def tiltScale (c : Rat) (u : Tilt) : Tilt :=
  ⟨c * u.x, c * u.y⟩

/-- Negation of a tilt. -/
@[expose] def tiltNeg (u : Tilt) : Tilt := ⟨-u.x, -u.y⟩

/-- Squared chart length of a tilt. -/
@[expose] def normSq (u : Tilt) : Rat :=
  u.x * u.x + u.y * u.y

/-- Chart dot product. Alignment of a warp with a
declared node direction is a dot product. -/
@[expose] def dot (u v : Tilt) : Rat :=
  u.x * v.x + u.y * v.y

/-- Squared chart distance between two tilts. -/
@[expose] def distSq (u v : Tilt) : Rat :=
  normSq (tiltSub u v)

theorem tilt_ext {u v : Tilt} (hx : u.x = v.x)
    (hy : u.y = v.y) : u = v := by
  cases u; cases v; simp_all

theorem tiltAdd_zero (u : Tilt) :
    tiltAdd u tiltZero = u := by
  apply tilt_ext <;> simp [tiltAdd, tiltZero] <;> grind

theorem tiltSub_self (u : Tilt) :
    tiltSub u u = tiltZero := by
  apply tilt_ext <;> simp [tiltSub, tiltZero] <;> grind

theorem tiltAdd_sub_cancel (u v : Tilt) :
    tiltAdd v (tiltSub u v) = u := by
  apply tilt_ext <;> simp [tiltAdd, tiltSub] <;> grind

theorem tiltSub_add_cancel (u v : Tilt) :
    tiltSub (tiltAdd v u) v = u := by
  apply tilt_ext <;> simp [tiltAdd, tiltSub] <;> grind

theorem tiltScale_one (u : Tilt) :
    tiltScale 1 u = u := by
  apply tilt_ext <;> simp [tiltScale] <;> grind

theorem tiltScale_zero (u : Tilt) :
    tiltScale 0 u = tiltZero := by
  apply tilt_ext <;> simp [tiltScale, tiltZero] <;> grind

theorem tiltScale_scale (c d : Rat) (u : Tilt) :
    tiltScale c (tiltScale d u) = tiltScale (c * d) u := by
  apply tilt_ext <;> simp [tiltScale] <;> grind

theorem tiltScale_add (c : Rat) (u v : Tilt) :
    tiltScale c (tiltAdd u v) =
      tiltAdd (tiltScale c u) (tiltScale c v) := by
  apply tilt_ext <;> simp [tiltScale, tiltAdd] <;> grind

theorem tiltScale_sub (c : Rat) (u v : Tilt) :
    tiltScale c (tiltSub u v) =
      tiltSub (tiltScale c u) (tiltScale c v) := by
  apply tilt_ext <;> simp [tiltScale, tiltSub] <;> grind

theorem normSq_nonneg (u : Tilt) : 0 ≤ normSq u := by
  unfold normSq
  have h1 := sq_nonneg u.x
  have h2 := sq_nonneg u.y
  grind

theorem normSq_zero : normSq tiltZero = 0 := by
  simp [normSq, tiltZero]; grind

theorem normSq_eq_zero_iff {u : Tilt} :
    normSq u = 0 ↔ u = tiltZero := by
  constructor
  · intro h
    unfold normSq at h
    have h1 := sq_nonneg u.x
    have h2 := sq_nonneg u.y
    have hx : u.x * u.x = 0 := by grind
    have hy : u.y * u.y = 0 := by grind
    apply tilt_ext
    · simp [tiltZero, eq_zero_of_sq_eq_zero hx]
    · simp [tiltZero, eq_zero_of_sq_eq_zero hy]
  · intro h; rw [h]; exact normSq_zero

theorem normSq_pos_of_ne {u : Tilt} (h : u ≠ tiltZero) :
    0 < normSq u := by
  have hnn := normSq_nonneg u
  by_cases hle : 0 < normSq u
  · exact hle
  · have h0 : normSq u = 0 := by grind
    exact absurd (normSq_eq_zero_iff.mp h0) h

theorem normSq_scale (c : Rat) (u : Tilt) :
    normSq (tiltScale c u) = (c * c) * normSq u := by
  simp [normSq, tiltScale]; grind

theorem normSq_neg (u : Tilt) :
    normSq (tiltNeg u) = normSq u := by
  simp [normSq, tiltNeg]; grind

theorem dot_self (u : Tilt) : dot u u = normSq u := rfl

theorem dot_comm (u v : Tilt) : dot u v = dot v u := by
  simp [dot]; grind

theorem dot_add_left (u v w : Tilt) :
    dot (tiltAdd u v) w = dot u w + dot v w := by
  simp [dot, tiltAdd]; grind

theorem dot_scale_left (c : Rat) (u v : Tilt) :
    dot (tiltScale c u) v = c * dot u v := by
  simp [dot, tiltScale]; grind

theorem dot_sub_left (u v w : Tilt) :
    dot (tiltSub u v) w = dot u w - dot v w := by
  simp [dot, tiltSub]; grind

theorem distSq_self (u : Tilt) : distSq u u = 0 := by
  unfold distSq; rw [tiltSub_self]; exact normSq_zero

theorem distSq_nonneg (u v : Tilt) : 0 ≤ distSq u v :=
  normSq_nonneg _

theorem distSq_eq_zero_iff {u v : Tilt} :
    distSq u v = 0 ↔ u = v := by
  unfold distSq
  constructor
  · intro h
    have hsub : tiltSub u v = tiltZero :=
      normSq_eq_zero_iff.mp h
    have hx : u.x - v.x = 0 := by
      have := congrArg Tilt.x hsub; simpa [tiltSub, tiltZero] using this
    have hy : u.y - v.y = 0 := by
      have := congrArg Tilt.y hsub; simpa [tiltSub, tiltZero] using this
    apply tilt_ext <;> grind
  · intro h; rw [h]; exact distSq_self v

theorem distSq_comm (u v : Tilt) :
    distSq u v = distSq v u := by
  simp [distSq, normSq, tiltSub]; grind

/-! ## Declared rotation (precession)

Precession of the deviation is a declared rational
rotation matrix with entries `rotA, rotB`. It is a
genuine chart isometry exactly when
`rotA * rotA + rotB * rotB = 1`, stated as a
hypothesis wherever used; the package never assumes
it silently. -/

/-- Rotate a tilt by the declared matrix
`[[a, -b], [b, a]]`. -/
@[expose] def rot (a b : Rat) (u : Tilt) : Tilt :=
  ⟨a * u.x - b * u.y, b * u.x + a * u.y⟩

/-- The transpose rotation `[[a, b], [-b, a]]`, the
inverse rotation when `a * a + b * b = 1`. -/
@[expose] def rotInv (a b : Rat) (u : Tilt) : Tilt :=
  ⟨a * u.x + b * u.y, -b * u.x + a * u.y⟩

theorem rot_zero (a b : Rat) : rot a b tiltZero = tiltZero := by
  apply tilt_ext <;> simp [rot, tiltZero] <;> grind

theorem rotInv_zero (a b : Rat) :
    rotInv a b tiltZero = tiltZero := by
  apply tilt_ext <;> simp [rotInv, tiltZero] <;> grind

theorem rot_add (a b : Rat) (u v : Tilt) :
    rot a b (tiltAdd u v) =
      tiltAdd (rot a b u) (rot a b v) := by
  apply tilt_ext <;> simp [rot, tiltAdd] <;> grind

theorem rot_sub (a b : Rat) (u v : Tilt) :
    rot a b (tiltSub u v) =
      tiltSub (rot a b u) (rot a b v) := by
  apply tilt_ext <;> simp [rot, tiltSub] <;> grind

theorem rot_scale (a b c : Rat) (u : Tilt) :
    rot a b (tiltScale c u) = tiltScale c (rot a b u) := by
  apply tilt_ext <;> simp [rot, tiltScale] <;> grind

theorem rotInv_scale (a b c : Rat) (u : Tilt) :
    rotInv a b (tiltScale c u) =
      tiltScale c (rotInv a b u) := by
  apply tilt_ext <;> simp [rotInv, tiltScale] <;> grind

/-- Rotation scales squared length by `a * a + b * b`,
exactly, with no unit hypothesis. -/
theorem normSq_rot (a b : Rat) (u : Tilt) :
    normSq (rot a b u) = (a * a + b * b) * normSq u := by
  simp [normSq, rot]; grind

theorem normSq_rotInv (a b : Rat) (u : Tilt) :
    normSq (rotInv a b u) = (a * a + b * b) * normSq u := by
  simp [normSq, rotInv]; grind

theorem normSq_rot_unit {a b : Rat}
    (h : a * a + b * b = 1) (u : Tilt) :
    normSq (rot a b u) = normSq u := by
  rw [normSq_rot, h]; grind

theorem rotInv_rot {a b : Rat} (h : a * a + b * b = 1)
    (u : Tilt) : rotInv a b (rot a b u) = u := by
  apply tilt_ext <;> simp [rot, rotInv] <;> grind

theorem rot_rotInv {a b : Rat} (h : a * a + b * b = 1)
    (u : Tilt) : rot a b (rotInv a b u) = u := by
  apply tilt_ext <;> simp [rot, rotInv] <;> grind

theorem dot_rot_unit {a b : Rat} (h : a * a + b * b = 1)
    (u v : Tilt) : dot (rot a b u) (rot a b v) = dot u v := by
  simp [dot, rot]; grind

/-- Iterated precession: `rotPow a b t u` applies the
declared rotation `t` times. -/
@[expose] def rotPow (a b : Rat) : Nat → Tilt → Tilt
  | 0, u => u
  | t + 1, u => rot a b (rotPow a b t u)

/-- Iterated inverse precession. -/
@[expose] def rotPowInv (a b : Rat) : Nat → Tilt → Tilt
  | 0, u => u
  | t + 1, u => rotPowInv a b t (rotInv a b u)

theorem rotPow_zero (a b : Rat) (u : Tilt) :
    rotPow a b 0 u = u := rfl

theorem rotPow_succ (a b : Rat) (t : Nat) (u : Tilt) :
    rotPow a b (t + 1) u = rot a b (rotPow a b t u) := rfl

theorem rotPowInv_zero (a b : Rat) (u : Tilt) :
    rotPowInv a b 0 u = u := rfl

theorem rotPowInv_succ (a b : Rat) (t : Nat) (u : Tilt) :
    rotPowInv a b (t + 1) u =
      rotPowInv a b t (rotInv a b u) := rfl

theorem rotPow_scale (a b c : Rat) (t : Nat) (u : Tilt) :
    rotPow a b t (tiltScale c u) =
      tiltScale c (rotPow a b t u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rotPow_succ, rotPow_succ, ih, rot_scale]

theorem rotPow_zero_tilt (a b : Rat) (t : Nat) :
    rotPow a b t tiltZero = tiltZero := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rotPow_succ, ih, rot_zero]

theorem normSq_rotPow_unit {a b : Rat}
    (h : a * a + b * b = 1) (t : Nat) (u : Tilt) :
    normSq (rotPow a b t u) = normSq u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, normSq_rot_unit h, ih]

theorem rotPowInv_rotPow {a b : Rat}
    (h : a * a + b * b = 1) (t : Nat) (u : Tilt) :
    rotPowInv a b t (rotPow a b t u) = u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPowInv_succ, rotInv_rot h]
    exact ih

theorem rotPow_rotPowInv {a b : Rat}
    (h : a * a + b * b = 1) (t : Nat) (u : Tilt) :
    rotPow a b t (rotPowInv a b t u) = u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    rw [rotPowInv_succ, rotPow_succ, ih, rot_rotInv h]

/-! ## The specified dynamics

Parameters and state are structures so every theorem
names exactly the model it is about. -/

/-- Declared parameters of one evolution step:
retention factor for the tilt deviation, precession
matrix entries, the forced plane, the per-batch
`deltaLogL` gain, and the batch size. All declared
inputs, none derived. -/
structure WarpParams where
  retention : Rat
  rotA : Rat
  rotB : Rat
  forced : Tilt
  batchGain : Rat
  batchSize : Nat

/-- A warp state: tilt, significance accumulator in
`deltaLogL` units, and sample count. -/
structure WarpState where
  tilt : Tilt
  deltaLogL : Rat
  sample : Nat

/-- Deviation of a state's tilt from the forced
plane. The dynamics acts on the deviation. -/
@[expose] def deviation (p : WarpParams) (s : WarpState) :
    Tilt :=
  tiltSub s.tilt p.forced

/-- One specified step: precess and contract the
deviation from the forced plane, gain one batch of
`deltaLogL`, grow the sample by one batch. -/
@[expose] def stepState (p : WarpParams) (s : WarpState) :
    WarpState where
  tilt := tiltAdd p.forced
    (tiltScale p.retention
      (rot p.rotA p.rotB (deviation p s)))
  deltaLogL := s.deltaLogL + p.batchGain
  sample := s.sample + p.batchSize

/-- Iterated evolution: `evolve p s t` is the state
after `t` specified steps. -/
@[expose] def evolve (p : WarpParams) (s : WarpState) :
    Nat → WarpState
  | 0 => s
  | t + 1 => stepState p (evolve p s t)

theorem evolve_zero (p : WarpParams) (s : WarpState) :
    evolve p s 0 = s := rfl

theorem evolve_succ (p : WarpParams) (s : WarpState)
    (t : Nat) :
    evolve p s (t + 1) = stepState p (evolve p s t) := rfl

theorem evolve_one (p : WarpParams) (s : WarpState) :
    evolve p s 1 = stepState p s := rfl

/-- Evolution composes: `s + t` steps is `t` steps
after `s` steps. -/
theorem evolve_add (p : WarpParams) (s : WarpState)
    (m t : Nat) :
    evolve p s (m + t) = evolve p (evolve p s m) t := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    have h : m + (t + 1) = (m + t) + 1 := by omega
    rw [h, evolve_succ, evolve_succ, ih]

theorem state_ext {s u : WarpState}
    (ht : s.tilt = u.tilt)
    (hd : s.deltaLogL = u.deltaLogL)
    (hn : s.sample = u.sample) : s = u := by
  cases s; cases u; simp_all

/-! ## Declared bars and declared readings

Bars are carried in `deltaLogL` units under the
declared convention `sigma^2 = 2 * deltaLogL`:
candidate floor `2` sigma is `deltaLogL = 2`,
evidence `3` sigma is `9 / 2`, discovery `5` sigma
is `25 / 2`, and the kill line `1` sigma is `1 / 2`.
The convention is declared, not derived; no square
root is evaluated anywhere. -/

/-- Candidate floor in `deltaLogL` units (`2` sigma). -/
@[expose] def floorD : Rat := 2

/-- Evidence bar in `deltaLogL` units (`3` sigma). -/
@[expose] def evidenceD : Rat := 9 / 2

/-- Discovery bar in `deltaLogL` units (`5` sigma). -/
@[expose] def discoveryD : Rat := 25 / 2

/-- Kill line in `deltaLogL` units (`1` sigma). -/
@[expose] def killD : Rat := 1 / 2

/-- Candidate floor in sigma units, for classifier
readings, which are reported in sigma. -/
@[expose] def floorSigma : Rat := 2

theorem bars_ordered :
    killD < floorD ∧ floorD < evidenceD ∧
      evidenceD < discoveryD := by
  unfold killD floorD evidenceD discoveryD; grind

theorem evidence_gap_from_floor :
    evidenceD - floorD = 5 / 2 := by
  unfold evidenceD floorD; grind

theorem discovery_gap_from_evidence :
    discoveryD - evidenceD = 8 := by
  unfold discoveryD evidenceD; grind

/-- Declared reproduction accumulator: `deltaLogL =
3.68` on the Table 1 sample, the 2026-12-26 record
value. Declared input, not recomputed here. -/
@[expose] def declaredDeltaLogL : Rat := 92 / 25

/-- Declared reproduction sample size: `n = 46`. -/
@[expose] def declaredSample : Nat := 46

/-- Declared reproduction significance `2.714` sigma,
record value. -/
@[expose] def declaredSigma : Rat := 2714 / 1000

theorem declared_candidate_level :
    floorD ≤ declaredDeltaLogL ∧
      declaredDeltaLogL < evidenceD ∧
      declaredDeltaLogL < discoveryD := by
  unfold floorD evidenceD discoveryD declaredDeltaLogL
  grind

theorem declared_sigma_candidate_level :
    floorSigma ≤ declaredSigma ∧ declaredSigma < 3 ∧
      declaredSigma < 5 := by
  unfold floorSigma declaredSigma; grind

theorem declared_evidence_shortfall :
    evidenceD - declaredDeltaLogL = 41 / 50 := by
  unfold evidenceD declaredDeltaLogL; grind

theorem declared_discovery_shortfall :
    discoveryD - declaredDeltaLogL = 441 / 50 := by
  unfold discoveryD declaredDeltaLogL; grind

/-- Declared independent-classifier tier readings in
sigma, in tightening order: reproduction `2.714`,
strict with condition-code cut `1.978`, non-librating
with condition-code cut `1.608`, any-clone
non-librating `1.156`, moderate `0.63`, strict
`0.329`. Past the last tier the reading stays at the
strict value by definition, so the tier sequence is
total. These are declared record inputs from an
SBDynT-like classifier that is not official SBDynT;
the mismatch fence is part of every statement using
them. -/
@[expose] def tierSigma : Nat → Rat
  | 0 => 2714 / 1000
  | 1 => 1978 / 1000
  | 2 => 1608 / 1000
  | 3 => 1156 / 1000
  | 4 => 63 / 100
  | _ => 329 / 1000

theorem tierSigma_zero : tierSigma 0 = declaredSigma := by
  unfold tierSigma declaredSigma; grind

theorem tierSigma_one : tierSigma 1 = 1978 / 1000 := rfl

theorem tierSigma_two : tierSigma 2 = 1608 / 1000 := rfl

theorem tierSigma_three : tierSigma 3 = 1156 / 1000 := rfl

theorem tierSigma_four : tierSigma 4 = 63 / 100 := rfl

theorem tierSigma_five : tierSigma 5 = 329 / 1000 := rfl

theorem tierSigma_succ_five (t : Nat) :
    tierSigma (5 + t) = 329 / 1000 := by
  cases t with
  | zero => rfl
  | succ t =>
    have h : 5 + (t + 1) = (t + 5) + 1 := by omega
    rw [h]
    unfold tierSigma
    simp

end

end LeanPool.PlanetYWarpEvolution
