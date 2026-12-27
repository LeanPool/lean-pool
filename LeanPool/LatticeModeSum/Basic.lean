/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Lattice mode sums: basic definitions

Candidate model only. Claims only what Lean proves.

This project formalizes a declared finite harmonic
chain model in the setting of Joseph Bolle's main
paper, Zenodo DOI 10.5281/zenodo.24525538 (CC BY 4.0
background record, distinct from this Apache-2.0 Lean
source by Joe Bolle with Kai). The C19 lattice
foundation is Greg D. Partin's construction
(c19-core), credited distinctly; Partin is not a
coauthor here, and no derivation from C19 dynamics is
claimed. The chain model below is a declared
specified model, not a result extracted from the
background record: its inputs are stated here and
every theorem is conditional on them.

The model. A chain of `N` sites carries `N` modes
indexed `k = 1, ..., N`. The declared acoustic branch
is `modeFreq f0 k N = f0 * k / (N + 1)`, where `f0`
is a declared frequency scale: equally spaced modes
below `f0`, spacing `f0 / (N + 1)`, no zero mode and
no mode at the scale itself. The declared algebraic
dispersion surrogate is
`dispersion k N = x * (2 - x)` with `x = k / (N + 1)`,
a polynomial stand-in for a squared lattice
dispersion normalized to lie below `1`; it is not
claimed to equal any sine formula, and no
transcendental function appears anywhere. Zero-point
energy per mode is `h * f / 2` for a declared action
unit `h`. Thermal statements use units with the
Boltzmann constant set to `1`, declared as such:
classical equipartition assigns `T / 2` kinetic and
`T / 2` potential energy per mode, and a declared
rational freeze-out surrogate
`thermalMode T f = T^2 / (T + f)` with declared
heat-capacity surrogate
`heatCapMode T f = T * (T + 2 * f) / (T + f)^2`
interpolates between frozen and classical regimes.
Overlap fence. StringModes proves single-spectrum
discrimination: spacing, ratios, and three-point
separation between competing one-dimensional
spectrum laws for a single tower. This project
proves none of that. Its subject is finite-chain
sums and thermodynamics: exact finite power sums by
induction, mode-frequency-squared and dispersion
sums, density-of-states counting, zero-point and
thermal energy totals, equipartition, heat-capacity
bounds, large-`N` per-site enclosures with explicit
error terms, and the quantified obstruction that an
unnormalized cutoff sum diverges quadratically with
the cutoff while the normalized per-site quantities
stay enclosed. All arithmetic is exact over `Rat`; no floating
point and no Mathlib. Finite sums are recursive
definitions proved about by induction.
-/

namespace LeanPool.LatticeModeSum

public section

/-! ## Cast and division helpers

Core `Rat` has no Mathlib cast lemmas, so the few
natural-number cast facts used throughout are proved
here once by induction. -/

/-- Casting a successor natural to `Rat`. -/
theorem castSucc (n : Nat) :
    (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
  induction n with
  | zero => grind
  | succ k ih => grind

/-- Casting a sum of naturals to `Rat`. -/
theorem castAdd (a b : Nat) :
    (((a + b : Nat)) : Rat) = (a : Rat) + b := by
  induction b with
  | zero => grind
  | succ k ih => grind

/-- A natural cast to `Rat` is nonnegative. -/
theorem castNonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih => rw [castSucc]; grind

/-- Natural order transports to `Rat`. -/
theorem castLe {k n : Nat} (h : k ≤ n) :
    (k : Rat) ≤ n := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have hadd := castAdd k d
  rw [hd] at hadd
  have hd0 := castNonneg d
  grind

/-- A positive natural casts to a positive rational. -/
theorem castPos {n : Nat} (h : 0 < n) :
    (0 : Rat) < n := by
  have h1 := castLe h
  have h2 : ((1 : Nat) : Rat) = 1 := by grind
  grind

/-- Strict natural order transports to `Rat`. -/
theorem castLt {k n : Nat} (h : k < n) :
    (k : Rat) < n := by
  have h1 := castLe h
  have hs := castSucc k
  grind

/-- `n + 1` as a rational is positive. -/
theorem castSuccPos (n : Nat) :
    (0 : Rat) < (n : Rat) + 1 := by
  have h := castNonneg n
  grind

/-- Non-strict division comparison, from the strict
core form by case split. -/
theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

/-- Non-strict division comparison, dual form. -/
theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

/-- Division by a positive denominator is monotone
in the numerator. -/
theorem div_le_div_of_le {a b d : Rat} (hd : 0 < d)
    (h : a ≤ b) : a / d ≤ b / d := by
  by_cases hlt : b / d < a / d
  · rw [Rat.div_lt_iff hd] at hlt
    have h2 : a / d * d = a := by grind
    grind
  · grind

/-- A square of a rational is nonnegative, as a
product of a number with itself in both signs. -/
theorem sq_nonneg' (x : Rat) : 0 ≤ x ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h := Rat.mul_nonneg hx hx
    grind
  · have h := Rat.mul_nonneg
      (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

/-- A product of a nonnegative and a nonpositive
rational is nonpositive. -/
theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha
    (show (0 : Rat) ≤ -b by grind)
  grind

/-! ## Finite sums over modes

`modeSum f N` is the sum of `f k` for `k = 1, ..., N`,
defined by recursion on `N`. Every total in this
project is a `modeSum`, and every closed form is
proved by induction on `N`. -/

/-- Sum of `f k` over modes `k = 1, ..., N`. -/
@[expose] def modeSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => modeSum f n + f (n + 1)

/-- The empty mode sum is zero. -/
theorem modeSum_zero (f : Nat → Rat) :
    modeSum f 0 = 0 := rfl

/-- One step of a mode sum peels off the top mode. -/
theorem modeSum_succ (f : Nat → Rat) (n : Nat) :
    modeSum f (n + 1) = modeSum f n + f (n + 1) := rfl

/-- A mode sum of a constant is the constant times
the mode count. -/
theorem modeSum_const (c : Rat) (n : Nat) :
    modeSum (fun _ => c) n = n * c := by
  induction n with
  | zero => show (0 : Rat) = _; grind
  | succ k ih =>
    rw [modeSum_succ, ih, castSucc]
    grind

/-- Mode sums add pointwise. -/
theorem modeSum_add (f g : Nat → Rat) (n : Nat) :
    modeSum (fun k => f k + g k) n
      = modeSum f n + modeSum g n := by
  induction n with
  | zero => show (0 : Rat) = 0 + 0; grind
  | succ k ih =>
    rw [modeSum_succ, modeSum_succ, modeSum_succ, ih]
    grind

/-- Mode sums subtract pointwise. -/
theorem modeSum_sub (f g : Nat → Rat) (n : Nat) :
    modeSum (fun k => f k - g k) n
      = modeSum f n - modeSum g n := by
  induction n with
  | zero => show (0 : Rat) = 0 - 0; grind
  | succ k ih =>
    rw [modeSum_succ, modeSum_succ, modeSum_succ, ih]
    grind

/-- A constant factor pulls out of a mode sum. -/
theorem modeSum_mul_const (c : Rat) (f : Nat → Rat)
    (n : Nat) :
    modeSum (fun k => c * f k) n
      = c * modeSum f n := by
  induction n with
  | zero => show (0 : Rat) = c * 0; grind
  | succ k ih =>
    rw [modeSum_succ, modeSum_succ, ih]
    grind

/-- Pointwise equal summands give equal mode sums. -/
theorem modeSum_congr {f g : Nat → Rat} (n : Nat)
    (h : ∀ k : Nat, 1 ≤ k → k ≤ n → f k = g k) :
    modeSum f n = modeSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [modeSum_succ, modeSum_succ,
      ih (fun j hj1 hjk =>
        h j hj1 (Nat.le_succ_of_le hjk)),
      h (k + 1) (Nat.le_add_left 1 k) (Nat.le_refl _)]

/-- A mode sum of nonnegative terms is nonnegative. -/
theorem modeSum_nonneg {f : Nat → Rat} (n : Nat)
    (h : ∀ k : Nat, 1 ≤ k → k ≤ n → 0 ≤ f k) :
    0 ≤ modeSum f n := by
  induction n with
  | zero => show (0 : Rat) ≤ 0; grind
  | succ k ih =>
    rw [modeSum_succ]
    have h1 := ih (fun j hj1 hjk =>
      h j hj1 (Nat.le_succ_of_le hjk))
    have h2 := h (k + 1) (Nat.le_add_left 1 k)
      (Nat.le_refl _)
    grind

/-- Pointwise comparison of summands compares the
mode sums. -/
theorem modeSum_le {f g : Nat → Rat} (n : Nat)
    (h : ∀ k : Nat, 1 ≤ k → k ≤ n → f k ≤ g k) :
    modeSum f n ≤ modeSum g n := by
  induction n with
  | zero => show (0 : Rat) ≤ 0; grind
  | succ k ih =>
    rw [modeSum_succ, modeSum_succ]
    have h1 := ih (fun j hj1 hjk =>
      h j hj1 (Nat.le_succ_of_le hjk))
    have h2 := h (k + 1) (Nat.le_add_left 1 k)
      (Nat.le_refl _)
    grind

/-- A mode sum bounded termwise by a constant is
bounded by the count times the constant. -/
theorem modeSum_le_const {f : Nat → Rat} {c : Rat}
    (n : Nat)
    (h : ∀ k : Nat, 1 ≤ k → k ≤ n → f k ≤ c) :
    modeSum f n ≤ n * c := by
  have h1 := modeSum_le n h
  rw [modeSum_const] at h1
  exact h1

/-- A mode sum bounded below termwise by a constant
is bounded below by the count times the constant. -/
theorem const_le_modeSum {f : Nat → Rat} {c : Rat}
    (n : Nat)
    (h : ∀ k : Nat, 1 ≤ k → k ≤ n → c ≤ f k) :
    (n : Rat) * c ≤ modeSum f n := by
  have h1 := modeSum_le n h
  rw [modeSum_const] at h1
  exact h1

/-- Extending a mode sum by one mode changes it by
exactly the new top term. -/
theorem modeSum_increment (f : Nat → Rat) (n : Nat) :
    modeSum f (n + 1) - modeSum f n = f (n + 1) := by
  rw [modeSum_succ]; grind

/-! ## Power sums

`sumPow p N` is the sum of `k^p` for `k = 1, ..., N`.
The closed forms for `p = 0, 1, 2, 3` are the engine
behind every exact total in this project; each is
proved by induction, with no appeal to a library
summation formula. -/

/-- Sum of `k^p` over `k = 1, ..., N`. -/
@[expose] def sumPow (p : Nat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumPow p n + ((n + 1 : Nat) : Rat) ^ p

/-- One step of a power sum peels off the top power. -/
theorem sumPow_succ (p n : Nat) :
    sumPow p (n + 1)
      = sumPow p n + ((n + 1 : Nat) : Rat) ^ p := rfl

/-- A power sum is a mode sum of the power function. -/
theorem sumPow_eq_modeSum (p n : Nat) :
    sumPow p n = modeSum (fun k => (k : Rat) ^ p) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumPow_succ, modeSum_succ, ih]

/-- Zeroth power sum: the mode count itself. -/
theorem sumPow_zero (n : Nat) :
    sumPow 0 n = n := by
  induction n with
  | zero => show (0 : Rat) = _; grind
  | succ k ih =>
    rw [sumPow_succ, ih, castSucc]
    grind

/-- First power sum: `n * (n + 1) / 2`. -/
theorem sumPow_one (n : Nat) :
    sumPow 1 n = n * (n + 1) / 2 := by
  induction n with
  | zero => show (0 : Rat) = _; grind
  | succ k ih =>
    rw [sumPow_succ, ih, castSucc]
    grind

/-- Second power sum: `n * (n + 1) * (2 * n + 1) / 6`. -/
theorem sumPow_two (n : Nat) :
    sumPow 2 n = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => show (0 : Rat) = _; grind
  | succ k ih =>
    rw [sumPow_succ, ih, castSucc]
    grind

/-- Third power sum: the square of the first power
sum, `(n * (n + 1) / 2)^2`. -/
theorem sumPow_three (n : Nat) :
    sumPow 3 n = (n * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => show (0 : Rat) = _; grind
  | succ k ih =>
    rw [sumPow_succ, ih, castSucc]
    grind

/-- Main: the four finite power-sum closed forms,
each proved by induction. These are the exact
identities every mode total below is built from:
count, acoustic frequency sum, squared-frequency
and dispersion sums, and the cubic moment. -/
theorem sumPow_closed_forms (n : Nat) :
    sumPow 0 n = n
      ∧ sumPow 1 n = n * (n + 1) / 2
      ∧ sumPow 2 n = n * (n + 1) * (2 * n + 1) / 6
      ∧ sumPow 3 n = (n * (n + 1) / 2) ^ 2
      ∧ sumPow 3 n = (sumPow 1 n) ^ 2 := by
  refine ⟨sumPow_zero n, sumPow_one n, sumPow_two n,
    sumPow_three n, ?_⟩
  rw [sumPow_three, sumPow_one]

/-- A power of a nonnegative rational is
nonnegative, by induction on the exponent. -/
theorem ratPowNonneg {x : Rat} (hx : 0 ≤ x) :
    ∀ p : Nat, 0 ≤ x ^ p := by
  intro p
  induction p with
  | zero => grind
  | succ j ih =>
    have h2 : x ^ (j + 1) = x ^ j * x := by grind
    rw [h2]
    exact Rat.mul_nonneg ih hx

/-- Power sums are nonnegative. -/
theorem sumPow_nonneg (p n : Nat) :
    0 ≤ sumPow p n := by
  rw [sumPow_eq_modeSum]
  apply modeSum_nonneg
  intro k _ _
  exact ratPowNonneg (castNonneg k) p

/-- Power sums grow with the number of modes. -/
theorem sumPow_mono (p : Nat) {m n : Nat} (h : m ≤ n) :
    sumPow p m ≤ sumPow p n := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have key : ∀ d : Nat,
      sumPow p m ≤ sumPow p (m + d) := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; grind
    | succ j ih =>
      have htarget : m + (j + 1) = (m + j) + 1 := by
        grind
      rw [htarget, sumPow_succ]
      have hnn : (0 : Rat)
          ≤ (((m + j) + 1 : Nat) : Rat) ^ p :=
        ratPowNonneg (castNonneg _) p
      grind
  rw [← hd]
  exact key d

/-! ## Declared model definitions -/

/-- Declared acoustic mode frequency: mode `k` of an
`N`-site chain at frequency scale `f0` has frequency
`f0 * k / (N + 1)`. Declared input, not derived. -/
@[expose] def modeFreq (f0 : Rat) (k N : Nat) : Rat :=
  f0 * k / ((N : Rat) + 1)

/-- Squared mode frequency, the algebraic spectrum
quantity bounded and summed below. -/
@[expose] def modeFreqSq (f0 : Rat) (k N : Nat) : Rat :=
  (modeFreq f0 k N) ^ 2

/-- Normalized wave number `x = k / (N + 1)`, in
`(0, 1)` for genuine modes `1 ≤ k ≤ N`. -/
@[expose] def waveNumber (k N : Nat) : Rat :=
  k / ((N : Rat) + 1)

/-- Declared algebraic dispersion surrogate
`x * (2 - x)` at normalized wave number `x`: a
polynomial stand-in for a normalized squared lattice
dispersion. Not claimed to equal a sine formula. -/
@[expose] def dispersion (k N : Nat) : Rat :=
  waveNumber k N * (2 - waveNumber k N)

/-- Zero-point energy of one mode at action unit
`h`: `h * f / 2`. -/
@[expose] def zeroPointMode (h f : Rat) : Rat :=
  h * f / 2

/-- Classical equipartition energy of one mode at
temperature `T`, Boltzmann constant set to `1` as
declared: kinetic `T / 2` plus potential `T / 2`. -/
@[expose] def equipartitionMode (T : Rat) : Rat :=
  T / 2 + T / 2

/-- Declared rational freeze-out surrogate for the
thermal energy of one mode: `T^2 / (T + f)`, which
is `T` in the classical limit `f = 0` and is
suppressed when `f` exceeds `T`. A declared model
function, not a Bose factor. -/
@[expose] def thermalMode (T f : Rat) : Rat :=
  T ^ 2 / (T + f)

/-- Declared heat-capacity surrogate for one mode,
the derivative-shaped companion of `thermalMode`:
`T * (T + 2 * f) / (T + f)^2`, equal to `1` at
`f = 0` (the classical value in these units) and
suppressed for frozen modes. -/
@[expose] def heatCapMode (T f : Rat) : Rat :=
  T * (T + 2 * f) / (T + f) ^ 2

/-- Classical total energy of `n` modes above a
zero-point floor `e0`: `e0 + n * T`. -/
@[expose] def classicalEnergy (e0 n T : Rat) : Rat :=
  e0 + n * T

/-- Unnormalized cutoff mode frequency at spacing
`delta`: mode `k` sits at `delta * k`, with no
normalization by the mode count. This is the object
whose sum diverges with the cutoff. -/
@[expose] def cutoffFreq (delta : Rat) (k : Nat) : Rat :=
  delta * k

/-- Density-of-states counting function: the number
of modes `k = 1, ..., N` with `k ≤ M`, defined by
recursion. For the acoustic branch this counts modes
at or below frequency `f0 * M / (N + 1)`. -/
@[expose] def countLE : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m =>
    countLE n m + (if n + 1 ≤ m then 1 else 0)

end

end LeanPool.LatticeModeSum
