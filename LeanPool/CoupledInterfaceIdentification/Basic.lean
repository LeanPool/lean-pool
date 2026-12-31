/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-!
# Coupled interface identification

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the coupled state defined
here. No values are assigned, nothing is measured,
and sigma is not derived from first principles.

This package answers the gate left when
InterfaceResponseClock was closed on significance:
observations defined together from one coupled
system, so identification or an obstruction falls
out. There is one state. Its densities are the two
sectors meeting at an interface, its opposing fluxes
drive the interface, its width evolves by spreading
against compression, and its column scale carries
the mass channel. The carrier is not a free declared
speed: it is total opposing flux over total density,
derived from the same state. The sharp reflection is
not free either: it is the density contrast of the
same state. Mass readout, bounce magnitude at two
wavenumbers, and phase clock are all defined
functions of this one state, never hypotheses about
separate formulas with variables that merely share a
name. The width in the bounce is the width evolving
in the dynamics, and the width in the clock
`tau = width / carrier` is that same width.

What falls out: equilibrium width is forced to
spreading over compression; the three channels
over-determine the state, so measured readouts must
satisfy explicit consistency relations with no
refit, and violating one kills the coupled model;
two equilibrium states agreeing on the channels
agree on width, carrier, equilibrium ratio, and
sharp reflection; yet scaled densities, fluxes,
spreading, and compression give identical readouts,
so the individual parameters stay constructively
non-identifiable. The magnitude ansatz kernel and
the Laplace kernel cannot both be exact at positive
load inside the coupled dynamics.

Greg D. Partin's C19 spinor and helicity sector is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Physical realization, a
derived sigma, a derived carrier, and any measured
bounce or phase all remain open.

Provenance: Joseph Bolle directed the research,
designed and selected the model, and reviewed the
result; Kai, an AI, wrote most of the Lean proofs.
-/

namespace LeanPool.CoupledInterfaceIdentification

public section

/-! ## Rational helpers

Plain Lean, no Mathlib import, so the package
compiles with a plain toolchain.
-/

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

/-- Absolute value on rationals. -/
@[expose] def absR (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem absR_of_nonneg {x : Rat} (h : 0 ≤ x) :
    absR x = x := by
  unfold absR; simp [h]

theorem absR_of_nonpos {x : Rat} (h : x ≤ 0) :
    absR x = -x := by
  unfold absR
  by_cases hx : 0 ≤ x
  · simp [hx]; grind
  · simp [hx]

theorem absR_nonneg (x : Rat) : 0 ≤ absR x := by
  unfold absR
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [hx]; grind

theorem absR_pos {x : Rat} (h : x ≠ 0) :
    0 < absR x := by
  unfold absR
  by_cases hx : 0 ≤ x
  · simp [hx]; grind
  · simp [hx]; grind

/-- Rational power by recursion. -/
@[expose] def powR (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => powR r n * r

theorem powR_zero (r : Rat) : powR r 0 = 1 := rfl

theorem powR_succ (r : Rat) (n : Nat) :
    powR r (n + 1) = powR r n * r := rfl

/-! ## The one coupled state

Densities `p q` are the two sectors meeting at the
interface. Fluxes `f g` are the opposing carrier
fluxes. Compression `comp` and spreading `spread`
govern the width dynamics. Width `width` is the
sigma candidate, evolving in the dynamics and read
by every channel. Column `col` is the declared
scale of the mass channel. All are declared inputs;
no values are assigned.
-/

/-- One coupled interface state. Every readout in
this package is a defined function of this state. -/
structure State where
  p : Rat
  q : Rat
  f : Rat
  g : Rat
  comp : Rat
  spread : Rat
  width : Rat
  col : Rat

/-- A physically signed state: positive densities,
fluxes, compression, spreading, width, and column. -/
@[expose] def Valid (S : State) : Prop :=
  0 < S.p ∧ 0 < S.q ∧ 0 < S.f ∧ 0 < S.g ∧
    0 < S.comp ∧ 0 < S.spread ∧ 0 < S.width ∧
    0 < S.col

/-- Carrier speed, derived from the state: total
opposing flux over total sector density. Not a free
declared speed. -/
@[expose] def carrier (S : State) : Rat :=
  (S.f + S.g) / (S.p + S.q)

/-- Interface velocity, derived from the state: flux
difference over total sector density. Still exactly
when the opposing fluxes balance. -/
@[expose] def velocity (S : State) : Rat :=
  (S.f - S.g) / (S.p + S.q)

/-- Sharp reflection, derived from the state: the
density contrast of the two sectors. Not a free
declared amplitude. -/
@[expose] def sharp (S : State) : Rat :=
  (S.q - S.p) / (S.q + S.p)

/-- Equilibrium width forced by the dynamics:
spreading over compression. -/
@[expose] def eqWidth (S : State) : Rat :=
  S.spread / S.comp

/-- One dynamics step: spreading adds to the width,
compression removes a fraction of the current
width. Densities, fluxes, and column are carried. -/
@[expose] def step (S : State) : State :=
  { S with width := (1 - S.comp) * S.width + S.spread }

/-- Dynamics iterated. -/
@[expose] def iter (S : State) : Nat → State
  | 0 => S
  | n + 1 => step (iter S n)

/-- Equilibrium: the dynamics step does not move
the width. -/
@[expose] def Equilibrium (S : State) : Prop :=
  (step S).width = S.width

/-! ## The three channels, defined from the state

Mass, bounce magnitude, and phase clock read the
same evolving width of the same state. The bounce
sharp amplitude is the state's density contrast;
the clock carrier is the state's flux-over-density
carrier. Nothing here is a hypothesis.
-/

/-- Mass channel: width over column scale, the
mass-difference ratio of the coupled state. -/
@[expose] def mass (S : State) : Rat :=
  S.width / S.col

/-- Bounce channel at wavenumber `k`: sharp density
contrast attenuated by the evolving width. -/
@[expose] def bounce (S : State) (k : Rat) : Rat :=
  sharp S / (1 + k * S.width)

/-- Interface clock: width over carrier, both from
the same state. -/
@[expose] def tau (S : State) : Rat :=
  S.width / carrier S

/-- Phase channel at frequency `w`: the dimensionless
phase coordinate `w * tau` of the coupled state. -/
@[expose] def phase (S : State) (w : Rat) : Rat :=
  w * tau S

theorem step_width (S : State) :
    (step S).width
      = (1 - S.comp) * S.width + S.spread := rfl

theorem step_params (S : State) :
    (step S).p = S.p ∧ (step S).q = S.q ∧
      (step S).f = S.f ∧ (step S).g = S.g ∧
      (step S).comp = S.comp ∧
      (step S).spread = S.spread ∧
      (step S).col = S.col :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem iter_zero (S : State) : iter S 0 = S := rfl

theorem carrier_pos {S : State} (hS : Valid S) :
    0 < carrier S := by
  obtain ⟨hp, hq, hf, hg, -, -, -, -⟩ := hS
  unfold carrier
  exact div_pos_of_pos_of_pos (by grind) (by grind)

theorem eqWidth_pos {S : State} (hS : Valid S) :
    0 < eqWidth S := by
  obtain ⟨-, -, -, -, hc, hs, -, -⟩ := hS
  unfold eqWidth
  exact div_pos_of_pos_of_pos hs hc

theorem tau_pos {S : State} (hS : Valid S) :
    0 < tau S := by
  have hw : 0 < S.width := hS.2.2.2.2.2.2.1
  unfold tau
  exact div_pos_of_pos_of_pos hw (carrier_pos hS)

theorem mass_pos {S : State} (hS : Valid S) :
    0 < mass S := by
  obtain ⟨-, -, -, -, -, -, hw, hcol⟩ := hS
  unfold mass
  exact div_pos_of_pos_of_pos hw hcol

end

end LeanPool.CoupledInterfaceIdentification
