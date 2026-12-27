/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Wave steepening: basic definitions

Candidate model only. Claims only what Lean proves.

A specified discrete Burgers / nonlinear transport model
over rational sites. The site update is conservative:
each site loses `lam` times the difference of the
Burgers flux `flux u = u * u / 2` across it, so interior
fluxes telescope and only boundary flux moves the total
over a finite segment. Along a characteristic the
gradient `w` obeys the Riccati law `w' = -w * w`; the
specified gradient update is its exact flow step
`gradStep dt w = w / (1 + dt * w)`, whose reciprocal
moves linearly: `1 / gradStep dt w = 1 / w + dt`. That
one identity, proved by induction in `Gradient`, is the
engine of the project: a negative initial gradient
(compression) amplifies and reaches a finite shock time
`-1 / w`, while a positive initial gradient
(rarefaction) decays and never shocks in forward time.
The explicit Euler slope step that a uniform-slope
triple of sites actually undergoes is carried alongside
and compared with the exact step, sign fence included.

This is a declared model, stated exactly. No continuum
PDE existence, no viscosity limit, no measured wave,
and no derivation from a deeper dynamics is claimed.
The Rat convention `x / 0 = 0` at the shock time is
fenced wherever it appears: it is not a continuation.

Background: Joseph Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source by Joe Bolle
with Kai). The C19 lattice foundation is Greg D.
Partin's construction (c19-core), credited distinctly;
Partin is not a coauthor here, and no derivation of
this transport model from C19 dynamics is claimed.

Overlap fence. LatticeTransport proves linear lattice
transport and BounceInterface proves the sharp-interface
reflection law and its stacks; neither proves nonlinear
gradient amplification, a shock formation time, entropy
selection, or rarefaction decay. This project contains
no reflection coefficient, no impedance ratio, and no
linear transport readout, and re-proves none of their
mains. Its subject is the nonlinear steepening itself:
when compression must shock, when rarefaction cannot,
what conservation survives, and what would falsify it.

All arithmetic is exact over `Rat`; no floating point
and no Mathlib.
-/

namespace LeanPool.WaveSteepening

public section

/-- Burgers flux `u * u / 2`. The nonlinearity is the
whole story: characteristic speed equals the value
itself, so faster values catch slower ones. -/
@[expose] def flux (u : Rat) : Rat := u * u / 2

/-- Rankine-Hugoniot shock speed between left state
`a` and right state `b`: `(a + b) / 2`, the average
of the two characteristic speeds. -/
@[expose] def shockSpeed (a b : Rat) : Rat :=
  (a + b) / 2

/-- Signed jump from `a` to `b`. Negative jump across
increasing position is compression. -/
@[expose] def jump (a b : Rat) : Rat := b - a

/-- Signed gradient (slope) over spacing `h`:
`(b - a) / h`. Sign is content: negative slope is
compression and steepens, positive slope is
rarefaction and spreads. -/
@[expose] def slope (h a b : Rat) : Rat :=
  (b - a) / h

/-- Conservative site update over rational sites
`u : Nat -> Rat`: site `i` moves by `-lam` times the
flux difference across it, `lam` playing the role of
`dt / h`. Interior fluxes cancel in any segment total;
only boundary flux survives, proved in `Conservation`. -/
@[expose] def siteUpdate (lam : Rat) (u : Nat -> Rat)
    (i : Nat) : Rat :=
  u i - lam * (flux (u (i + 1)) - flux (u i))

/-- Explicit Euler gradient step `w - dt * w * w`, the
slope update a uniform-slope triple of sites undergoes
in one `siteUpdate`. Carried for comparison with the
exact flow step; its sign fence is proved in
`Gradient`. -/
@[expose] def eulerStep (dt w : Rat) : Rat :=
  w - dt * (w * w)

/-- Exact Riccati flow step for the characteristic
gradient: `w / (1 + dt * w)`. This is the specified
gradient amplification recurrence. Its reciprocal
advances by exactly `dt`, which is why finite-time
steepening is an induction, not an estimate. -/
@[expose] def gradStep (dt w : Rat) : Rat :=
  w / (1 + dt * w)

/-- Iterated gradient update, `n` steps of size `dt`. -/
@[expose] def gradIter (dt : Rat) : Nat -> Rat -> Rat
  | 0, w => w
  | n + 1, w => gradStep dt (gradIter dt n w)

/-- Denominator of the exact gradient profile at
rational time `t`: `1 + t * w`. Its zero is the shock. -/
@[expose] def denomAt (w t : Rat) : Rat := 1 + t * w

/-- Exact gradient profile at rational time `t`:
`w / (1 + t * w)`. At `t = shockTime w` the Rat
convention gives `0`; that value is a convention, not
a smooth continuation, and is fenced as such. -/
@[expose] def profileGrad (w t : Rat) : Rat :=
  w / denomAt w t

/-- Shock formation time from initial gradient `w`:
`-1 / w`. Positive exactly in the compression regime
`w < 0`; negative, hence unreachable in forward time,
in the rarefaction regime `w > 0`. -/
@[expose] def shockTime (w : Rat) : Rat := -1 / w

/-- Characteristic position: start `x`, speed equal to
the carried value `u`, rational time `t`. -/
@[expose] def charPos (x u t : Rat) : Rat := x + u * t

/-- Crossing time of two characteristics starting at
`x1 < x2` with values `u1`, `u2`:
`(x2 - x1) / (u1 - u2)`. Positive exactly under
compression `u2 < u1`. -/
@[expose] def crossTime (x1 x2 u1 u2 : Rat) : Rat :=
  (x2 - x1) / (u1 - u2)

/-- Total over the finite segment of sites `0, ..., n-1`. -/
@[expose] def segmentTotal (u : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => segmentTotal u n + u n

/-- Sum of flux differences across the segment; the
telescoping object of `Conservation`. -/
@[expose] def totalFluxDiff (u : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 =>
      totalFluxDiff u n + (flux (u (n + 1)) - flux (u n))

/-- Sum of signed jumps across the segment; telescopes
to the endpoint difference. -/
@[expose] def totalJump (u : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => totalJump u n + (u (n + 1) - u n)

/-! ## Division order helpers

Core `Rat` supplies the strict division comparisons;
the non-strict forms used throughout are derived here
once, from the strict forms and case split. -/

theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

theorem div_le_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    a / w ≤ c ↔ a ≤ c * w := by
  constructor
  · intro h
    by_cases hlt : c * w < a
    · have h2 : c < a / w := by
        rw [Rat.lt_div_iff hw]; grind
      grind
    · grind
  · intro h
    exact div_le_of_le_mul hw h

theorem le_div_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    c ≤ a / w ↔ c * w ≤ a := by
  constructor
  · intro h
    by_cases hlt : a < c * w
    · have h2 : a / w < c := by
        rw [Rat.div_lt_iff hw]; grind
      grind
    · grind
  · intro h
    exact le_div_of_mul_le hw h

theorem div_le_div_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have heq : c / d * b = (c * b) / d := by grind
  rw [div_le_iff_of_pos hb, heq, le_div_iff_of_pos hd]

theorem div_lt_div_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    rw [Rat.div_lt_iff hb] at h
    have h2 : a < (c / d) * b := h
    by_cases hlt : c * b ≤ a * d
    · have h3 : (c * b) / d ≤ a := by
        rw [div_le_iff_of_pos hd]; grind
      have heq : (c / d) * b = (c * b) / d := by grind
      grind
    · grind
  · intro h
    rw [Rat.div_lt_iff hb]
    have heq : (c / d) * b = (c * b) / d := by grind
    rw [heq, Rat.lt_div_iff hd]; grind

theorem mul_nonpos_of_nonpos_of_nonneg
    {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind) hb
  grind

theorem mul_neg_of_neg_of_pos {a b : Rat}
    (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Rat.mul_pos (show (0 : Rat) < -a by grind) hb
  grind

theorem mul_neg_of_pos_of_neg {a b : Rat}
    (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

/-! ## Flux and shock speed, first facts -/

theorem flux_zero : flux 0 = 0 := by
  unfold flux; grind

theorem flux_even (u : Rat) : flux (-u) = flux u := by
  unfold flux; grind

theorem flux_nonneg (u : Rat) : 0 ≤ flux u := by
  unfold flux
  by_cases h : 0 ≤ u
  · have := Rat.mul_nonneg h h; grind
  · have := Rat.mul_nonneg (show (0 : Rat) ≤ -u by grind)
      (show (0 : Rat) ≤ -u by grind)
    grind

theorem flux_pos_of_ne {u : Rat} (h : u ≠ 0) :
    0 < flux u := by
  unfold flux
  by_cases hp : 0 < u
  · have := Rat.mul_pos hp hp; grind
  · have hn : u < 0 := by grind
    have := Rat.mul_pos (show (0 : Rat) < -u by grind)
      (show (0 : Rat) < -u by grind)
    grind

/-- Main: flux jump factorization. The flux difference
across a jump is the shock speed times the jump,
exactly, with no remainder term. Sign consequences:
across a compression jump `b < a` with positive mean
speed the flux drops; across a rarefaction jump
`a < b` with positive mean speed it rises. The
nonlinearity is entirely in the mean-speed factor. -/
theorem flux_jump_factorization (a b : Rat) :
    flux b - flux a = shockSpeed a b * (b - a)
      ∧ flux b - flux a = ((a + b) / 2) * jump a b
      ∧ (b < a → 0 < a + b → flux b < flux a)
      ∧ (a < b → 0 < a + b → flux a < flux b)
      ∧ (a = b → flux b - flux a = 0) := by
  unfold flux shockSpeed jump
  refine ⟨by grind, by grind, ?_, ?_, by grind⟩
  · intro h1 h2
    have h := Rat.mul_pos h2 (show (0 : Rat) < a - b by grind)
    grind
  · intro h1 h2
    have h := Rat.mul_pos h2 (show (0 : Rat) < b - a by grind)
    grind

theorem shockSpeed_self (a : Rat) :
    shockSpeed a a = a := by
  unfold shockSpeed; grind

theorem shockSpeed_comm (a b : Rat) :
    shockSpeed a b = shockSpeed b a := by
  unfold shockSpeed; grind

/-- The shock speed lies strictly between the two
states, on whichever side the jump points. Which
ordering holds is the entropy question, settled in
`Shock`: compression puts the left speed above the
shock speed above the right speed. -/
theorem shockSpeed_between {a b : Rat} (_h : a ≠ b) :
    (a < b → a < shockSpeed a b ∧ shockSpeed a b < b)
      ∧ (b < a → b < shockSpeed a b
          ∧ shockSpeed a b < a) := by
  unfold shockSpeed
  constructor <;> intro hh <;> constructor <;> grind

theorem shockSpeed_eq_of_flux_eq {a b : Rat}
    (h : flux a = flux b) (hne : a ≠ b) :
    shockSpeed a b = 0 ∧ b = -a := by
  unfold flux shockSpeed at *
  constructor <;> grind

/-! ## Slope sign regimes -/

theorem slope_zero_iff {h a b : Rat} (hh : h ≠ 0) :
    slope h a b = 0 ↔ a = b := by
  unfold slope; grind

theorem slope_neg_iff {h a b : Rat} (hh : 0 < h) :
    slope h a b < 0 ↔ b < a := by
  unfold slope
  rw [Rat.div_lt_iff hh]; grind

theorem slope_pos_iff {h a b : Rat} (hh : 0 < h) :
    0 < slope h a b ↔ a < b := by
  unfold slope
  rw [Rat.lt_div_iff hh]; grind

theorem slope_unit_spacing (a b : Rat) :
    slope 1 a b = jump a b := by
  unfold slope jump; grind

theorem slope_scaling {h a b k : Rat} (hk : k ≠ 0) :
    slope (k * h) a b = slope h a b / k := by
  unfold slope; grind

/-! ## Site update, first facts -/

theorem siteUpdate_zero_lam (u : Nat -> Rat) (i : Nat) :
    siteUpdate 0 u i = u i := by
  unfold siteUpdate; grind

/-- A constant field is an exact fixed point of the
update at every site: no gradient, no steepening, no
motion. -/
theorem siteUpdate_const (lam c : Rat) (i : Nat) :
    siteUpdate lam (fun _ => c) i = c := by
  unfold siteUpdate flux; grind

theorem siteUpdate_sub (lam : Rat) (u : Nat -> Rat)
    (i : Nat) :
    siteUpdate lam u i - u i
      = -lam * (flux (u (i + 1)) - flux (u i)) := by
  unfold siteUpdate; grind

/-- One site step in factored form: the move is `-lam`
times mean speed times the signed jump. A site rises
exactly when flux falls across it. -/
theorem siteUpdate_factored (lam : Rat) (u : Nat -> Rat)
    (i : Nat) :
    siteUpdate lam u i
      = u i - lam * (shockSpeed (u i) (u (i + 1))
          * jump (u i) (u (i + 1))) := by
  have h := (flux_jump_factorization (u i) (u (i + 1))).1
  unfold siteUpdate jump at *
  grind

/-! ## Gradient step, first facts -/

theorem gradStep_zero (dt : Rat) : gradStep dt 0 = 0 := by
  unfold gradStep; grind

theorem gradStep_zero_dt (w : Rat) : gradStep 0 w = w := by
  unfold gradStep; grind

theorem eulerStep_zero (dt : Rat) : eulerStep dt 0 = 0 := by
  unfold eulerStep; grind

theorem eulerStep_zero_dt (w : Rat) :
    eulerStep 0 w = w := by
  unfold eulerStep; grind

theorem gradIter_zero (dt w : Rat) :
    gradIter dt 0 w = w := rfl

theorem gradIter_succ (dt w : Rat) (n : Nat) :
    gradIter dt (n + 1) w
      = gradStep dt (gradIter dt n w) := rfl

theorem profileGrad_zero_time (w : Rat) :
    profileGrad w 0 = w := by
  unfold profileGrad denomAt; grind

theorem denomAt_zero_time (w : Rat) :
    denomAt w 0 = 1 := by
  unfold denomAt; grind

theorem denomAt_zero_grad (t : Rat) :
    denomAt 0 t = 1 := by
  unfold denomAt; grind

theorem profileGrad_zero_grad (t : Rat) :
    profileGrad 0 t = 0 := by
  unfold profileGrad denomAt; grind

/-- Shock time sign is exactly the compression sign:
positive iff the gradient is negative. Rarefaction
puts the formal shock time in the past. -/
theorem shockTime_pos_iff {w : Rat} (hw : w ≠ 0) :
    0 < shockTime w ↔ w < 0 := by
  unfold shockTime
  constructor
  · intro h
    by_cases hp : 0 < w
    · rw [Rat.lt_div_iff hp] at h; grind
    · grind
  · intro h
    have heq : (-1 : Rat) / w = 1 / (-w) := by grind
    rw [heq, Rat.lt_div_iff (show (0 : Rat) < -w by grind)]
    grind

theorem shockTime_neg_of_pos {w : Rat} (hw : 0 < w) :
    shockTime w < 0 := by
  unfold shockTime
  rw [Rat.div_lt_iff hw]; grind

theorem charPos_zero_time (x u : Rat) :
    charPos x u 0 = x := by
  unfold charPos; grind

theorem segmentTotal_zero (u : Nat -> Rat) :
    segmentTotal u 0 = 0 := rfl

theorem segmentTotal_succ (u : Nat -> Rat) (n : Nat) :
    segmentTotal u (n + 1)
      = segmentTotal u n + u n := rfl

end

end LeanPool.WaveSteepening
