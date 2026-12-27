/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.BoundaryScatter
public import LeanPool.BounceInterface.Interface

/-! # Interface width evolution: the specified layer model

Candidate model only. Claims only what Lean proves.

A sharp interface between media of impedances `zL`, `zR`
reflects an incident amplitude `A` as `R * A` with
`R = (zR - zL) / (zL + zR)`, BounceInterface's unique
pressure/velocity matching pair, reused below by import
and bridge theorems, not re-derived or postulated here. A real
interface has finite width `w`; a wave of wavenumber `k`
sees the dimensionless width `q = k * w`. This project
specifies one explicit layer dynamics for that regime and
proves what it attains: the layer carries a single internal
amplitude `x`, each step replaces it by the width-weighted
average `x' = (q * x + a) / (1 + q)` of its previous value
and the incident amplitude `a`, and the reflected and
transmitted outputs of that step are `R * x'` and `T * x'`
with `T = 2 * zR / (zL + zR)`. At `q = 0` the layer is
transparent to its own state and the sharp law is recovered
exactly; at positive `q` the response is spread over a
train of steps, so peak reflection is attenuated by
`1 / (1 + q)`, reflected train energy by `1 / (1 + 2 * q)`,
and an alternating (shortest-wavelength) stream by
`1 / (1 + 2 * q)`, while a steady stream is not attenuated
at all. Those are theorems about iterating the specified
step on explicit streams, with exact energy bookkeeping:
incident flux equals outgoing flux plus the change in
stored layer energy `q * x * x / zL` plus a nonnegative
dissipation term for the unresolved internal degrees of
the layer. Whether a physical graded interface realizes
this one-amplitude layer dynamics, and at what `k`, `w`,
`zL`, `zR`, is not proved and remains open; `k` and `w`
enter only through the product `q = k * w`, which is
proved, so they are not separately identifiable here.

Reuse, not duplication (review ask: reuse the matching
filter). The sharp matching pair and the static attenuation
filter are imported from BounceInterface, already in the
pool: `reflect`/`transmit` and `matching_unique` from
`LeanPool.BounceInterface.Interface`, and `atten`/`rEff`
from `LeanPool.BounceInterface.BoundaryScatter`. Bridge
theorems below identify this project's `reflCoeff`,
`transCoeff`, `atten`, and `energyAtten` with those, and
the duplicated sign, range, flux-partition, and filter
monotonicity lemmas are proved by delegation to
BounceInterface, not re-proved. What is new here, and the
headline, is proved evolution attainment: iterating the
specified layer step produces the attenuated peak train,
preserved train sum, attenuated train energy, and the
steady and alternating modes. BounceInterface postulates
its static filter `rEff = rSharp * atten`; here the same
factor is attained dynamically, with the train, storage,
and dissipation account that a static filter does not
carry. ColdFrontMeasured and ColdFrontEvolution use the
same `1 / (1 + t)` attenuation shape in their local
packages; they are referenced for provenance of the shape
only and are not imported, as they are not in the pool
checkout this package builds against. CoupledWaveReflection
is likewise referenced, not imported. No stack, cold-front
box, or C19 sector claim is made here. Background: Joseph Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background, distinct
from this Apache-2.0 Lean source by Joe Bolle with Kai).
The C19 lattice foundation is Greg D. Partin's
construction (MIT), credited distinctly in the root doc,
card, and formalization.yaml; Partin is not a coauthor, no
C19 result is used, and no derivation of this layer
dynamics from C19 dynamics is claimed. Exact `Rat`
throughout; no square root, floating point, or Mathlib.
-/

namespace LeanPool.InterfaceWidthEvolution

public section

/-! ## Rational helpers

Core `Rat` plus `grind` handles linear and field arithmetic
once nonzero denominators are supplied; sign facts about
products, squares, and absolute values are supplied
explicitly, once, here.
-/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg a
  have h2 : a * a ≠ 0 := by
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h3 => exact h h3
    | inr h3 => exact h h3
  grind

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_lt_one_of_lt_of_pos
    {a b : Rat} (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [Rat.div_lt_iff hb]
  grind

theorem div_lt_div_iff_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  constructor
  · intro h
    have h2 := (Rat.mul_lt_mul_left hd).mpr h
    have hd' : d ≠ 0 := by grind
    have e : d * (c / d * b) = c * b := by grind
    rw [e] at h2
    grind
  · intro h
    apply (Rat.mul_lt_mul_left hd).mp
    have hd' : d ≠ 0 := by grind
    have e : d * (c / d * b) = c * b := by grind
    rw [e]
    grind

theorem div_le_div_of_cross_le {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  by_cases hc : a / b ≤ c / d
  · exact hc
  · exfalso
    have h1 : c / d < a / b := by grind
    have h2 := (div_lt_div_iff_cross hd hb).mp h1
    grind

theorem div_lt_div_of_cross_lt {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : a / b < c / d :=
  (div_lt_div_iff_cross hb hd).mpr h

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Absolute value -/

/-- Absolute value on `Rat`, by cases on sign. -/
@[expose] def absR (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) :
    absR a = a := by
  simp [absR, h]

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) :
    absR a = -a := by
  by_cases h1 : 0 ≤ a
  · have : a = 0 := by grind
    rw [this]
    simp [absR]
  · simp [absR, h1]

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; exact h
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < absR a := by
  have h1 := absR_nonneg a
  by_cases h2 : 0 ≤ a
  · rw [absR_of_nonneg h2]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem le_absR (a : Rat) : a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_sq (a : Rat) : absR a * absR a = a * a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_mul (a b : Rat) :
    absR (a * b) = absR a * absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have e1 : absR (a * b) = a * b :=
      absR_of_nonneg (Rat.mul_nonneg ha hb)
    rw [e1, absR_of_nonneg ha, absR_of_nonneg hb]
  · have e1 : absR (a * b) = -(a * b) :=
      absR_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha (by grind))
    rw [e1, absR_of_nonneg ha,
      absR_of_nonpos (by grind : b ≤ 0)]
    grind
  · have hle : a * b ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos hb
        (show a ≤ 0 by grind)
      grind
    have e1 : absR (a * b) = -(a * b) :=
      absR_of_nonpos hle
    rw [e1, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonneg hb]
    grind
  · have hge : 0 ≤ a * b := by
      have h := Rat.mul_nonneg
        (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    have e1 : absR (a * b) = a * b :=
      absR_of_nonneg hge
    rw [e1, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonpos (by grind : b ≤ 0)]
    grind

theorem absR_div_pos {a b : Rat} (hb : 0 < b) :
    absR (a / b) = absR a / b := by
  by_cases h : 0 ≤ a
  · have e1 : absR (a / b) = a / b :=
      absR_of_nonneg (div_nonneg_of_nonneg_of_pos h hb)
    rw [e1, absR_of_nonneg h]
  · have hle : a / b ≤ 0 := by
      by_cases hc : a / b ≤ 0
      · exact hc
      · exfalso
        have h1 : 0 < a / b := by grind
        rw [Rat.lt_div_iff hb] at h1
        grind
    have e1 : absR (a / b) = -(a / b) :=
      absR_of_nonpos hle
    rw [e1, absR_of_nonpos (by grind : a ≤ 0)]
    have hb' : b ≠ 0 := by grind
    grind

theorem absR_le_of_sq_le {a b : Rat} (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : absR a ≤ b := by
  by_cases h1 : 0 ≤ a
  · rw [absR_of_nonneg h1]
    by_cases hc : a ≤ b
    · exact hc
    · exfalso
      have h2 : b < a := by grind
      have h3 : b * b < a * a := by
        have h4 : 0 < (a - b) * (a + b) :=
          Rat.mul_pos (by grind) (by grind)
        grind
      grind
  · rw [absR_of_nonpos (by grind)]
    by_cases hc : -a ≤ b
    · exact hc
    · exfalso
      have h2 : b < -a := by grind
      have h3 : b * b < (-a) * (-a) := by
        have h4 : 0 < (-a - b) * (-a + b) :=
          Rat.mul_pos (by grind) (by grind)
        grind
      grind

theorem sq_le_of_absR_le {a b : Rat} (h : absR a ≤ b) :
    a * a ≤ b * b := by
  have hb : 0 ≤ b := by
    have h1 := absR_nonneg a
    grind
  have h1 : absR a * absR a ≤ b * b := by
    have h2 : 0 ≤ (b - absR a) * (b + absR a) :=
      Rat.mul_nonneg (by grind)
        (by have h3 := absR_nonneg a; grind)
    grind
  rw [absR_sq] at h1
  exact h1

theorem absR_add_le (a b : Rat) :
    absR (a + b) ≤ absR a + absR b := by
  by_cases h : 0 ≤ a + b
  · rw [absR_of_nonneg h]
    have h1 := le_absR a
    have h2 := le_absR b
    grind
  · rw [absR_of_nonpos (by grind)]
    have h1 := neg_le_absR a
    have h2 := neg_le_absR b
    grind

theorem absR_sub_le (a b : Rat) :
    absR (a - b) ≤ absR a + absR b := by
  have h := absR_add_le a (-b)
  have h1 : absR (-b) = absR b := by
    by_cases hb : 0 ≤ b
    · have e1 : absR (-b) = -(-b) :=
        absR_of_nonpos (by grind)
      rw [e1, absR_of_nonneg hb]
      grind
    · have e1 : absR (-b) = -b :=
        absR_of_nonneg (by grind)
      rw [e1, absR_of_nonpos (by grind : b ≤ 0)]
  have e2 : a - b = a + (-b) := by grind
  rw [e2]
  grind

/-! ## Powers and finite sums -/

/-- Iterated multiplication, the retention power. -/
@[expose] def powR (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * powR r n

theorem powR_zero (r : Rat) : powR r 0 = 1 := rfl

theorem powR_succ (r : Rat) (n : Nat) :
    powR r (n + 1) = r * powR r n := rfl

theorem powR_one (r : Rat) : powR r 1 = r := by
  simp [powR]

theorem powR_nonneg {r : Rat} (hr : 0 ≤ r) (n : Nat) :
    0 ≤ powR r n := by
  induction n with
  | zero => rw [powR_zero]; grind
  | succ k ih =>
    rw [powR_succ]
    exact Rat.mul_nonneg hr ih

theorem powR_pos {r : Rat} (hr : 0 < r) (n : Nat) :
    0 < powR r n := by
  induction n with
  | zero => rw [powR_zero]; grind
  | succ k ih =>
    rw [powR_succ]
    exact Rat.mul_pos hr ih

theorem powR_le_one {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : Nat) : powR r n ≤ 1 := by
  induction n with
  | zero => simp [powR]
  | succ k ih =>
    rw [powR_succ]
    have h1 : r * powR r k ≤ 1 * powR r k := by
      have h2 : 0 ≤ (1 - r) * powR r k :=
        Rat.mul_nonneg (by grind) (powR_nonneg hr0 k)
      grind
    have h3 := powR_nonneg hr0 k
    grind

theorem powR_lt_one {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {n : Nat} (hn : 0 < n) : powR r n < 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [powR_succ]
    have h1 := powR_le_one hr0 (by grind) k
    have h2 := powR_nonneg hr0 k
    by_cases hk : powR r k = 0
    · rw [hk]; grind
    · have h3 : r * powR r k < 1 * powR r k := by
        have h4 : 0 < (1 - r) * powR r k :=
          Rat.mul_pos (by grind) (by grind)
        grind
      grind

theorem powR_add (r : Rat) (m n : Nat) :
    powR r (m + n) = powR r m * powR r n := by
  induction m with
  | zero => simp [powR]
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h, powR_succ, ih, powR_succ]
    grind

theorem powR_mul_base (r s : Rat) (n : Nat) :
    powR (r * s) n = powR r n * powR s n := by
  induction n with
  | zero => simp [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, powR_succ, ih]
    grind

theorem powR_sq (r : Rat) (n : Nat) :
    powR r n * powR r n = powR (r * r) n := by
  rw [powR_mul_base]

theorem powR_mono_base {r s : Rat} (hr : 0 ≤ r)
    (h : r ≤ s) (n : Nat) : powR r n ≤ powR s n := by
  induction n with
  | zero => simp [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ]
    have h1 : r * powR r k ≤ s * powR r k := by
      have h2 : 0 ≤ (s - r) * powR r k :=
        Rat.mul_nonneg (by grind) (powR_nonneg hr k)
      grind
    have h3 : s * powR r k ≤ s * powR s k := by
      have hs : 0 ≤ s := by grind
      have h4 : 0 ≤ s * (powR s k - powR r k) :=
        Rat.mul_nonneg hs (by grind)
      grind
    grind

/-- Finite sum of a stream over the first `n` steps. -/
@[expose] def sumR (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem sumR_zero (f : Nat → Rat) : sumR f 0 = 0 := rfl

theorem sumR_succ (f : Nat → Rat) (n : Nat) :
    sumR f (n + 1) = sumR f n + f n := rfl

theorem sumR_one (f : Nat → Rat) : sumR f 1 = f 0 := by
  rw [sumR_succ, sumR_zero]
  grind

theorem sumR_nonneg {f : Nat → Rat}
    (hf : ∀ t, 0 ≤ f t) (n : Nat) : 0 ≤ sumR f n := by
  induction n with
  | zero => simp [sumR]
  | succ k ih =>
    rw [sumR_succ]
    have h := hf k
    grind

theorem sumR_add_fun (f g : Nat → Rat) (n : Nat) :
    sumR (fun t => f t + g t) n
      = sumR f n + sumR g n := by
  induction n with
  | zero => simp only [sumR_zero]; grind
  | succ k ih =>
    rw [sumR_succ, sumR_succ, sumR_succ, ih]
    grind

theorem sumR_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumR (fun t => c * f t) n = c * sumR f n := by
  induction n with
  | zero => simp [sumR]
  | succ k ih =>
    rw [sumR_succ, sumR_succ, ih]
    grind

theorem sumR_const (c : Rat) (n : Nat) :
    sumR (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumR]
  | succ k ih =>
    rw [sumR_succ, ih]
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    grind

/-- Geometric sum, the train-sum identity. -/
theorem sumR_powR {r : Rat} (hr : r ≠ 1) (n : Nat) :
    sumR (fun t => powR r t) n
      = (1 - powR r n) / (1 - r) := by
  induction n with
  | zero =>
    rw [sumR_zero, powR_zero]
    have h : (1 - r) ≠ 0 := by grind
    grind
  | succ k ih =>
    rw [sumR_succ, ih, powR_succ]
    have h : (1 - r) ≠ 0 := by grind
    grind

theorem sumR_powR_mul {r : Rat} (hr : r ≠ 1) (n : Nat) :
    (1 - r) * sumR (fun t => powR r t) n
      = 1 - powR r n := by
  rw [sumR_powR hr n]
  have h : (1 - r) ≠ 0 := by grind
  grind

/-! ## Sharp-interface coefficients, reused from BounceInterface

The one-sided coefficients are BounceInterface's matching
pair (bridges below); the two-sided outgoing pair
`matchL`/`matchR` is the superposition extension proved
here. They are the `q = 0` limit of the layer dynamics,
not an extra assumption, and that recovery is new here.
-/

/-- Outgoing amplitude into the left medium at a sharp
interface with incoming amplitudes `a` (from the left) and
`d` (from the right).
-/
@[expose] def matchL (zL zR a d : Rat) : Rat :=
  ((zR - zL) * a + 2 * zL * d) / (zL + zR)

/-- Outgoing amplitude into the right medium. -/
@[expose] def matchR (zL zR a d : Rat) : Rat :=
  (2 * zR * a + (zL - zR) * d) / (zL + zR)

/-- Sharp reflection coefficient from the left. -/
@[expose] def reflCoeff (zL zR : Rat) : Rat :=
  (zR - zL) / (zL + zR)

/-- Sharp transmission coefficient from the left. -/
@[expose] def transCoeff (zL zR : Rat) : Rat :=
  2 * zR / (zL + zR)

/-! ## Reuse bridges to BounceInterface

Explicit reuse map. Matching: `reflCoeff` is
`BounceInterface.reflect`, `transCoeff` is
`BounceInterface.transmit`, and one-sided matching
existence and uniqueness are `matching_of_reflect_transmit`
and `matching_unique` there. Filter: `atten` below is
`BounceInterface.atten`, `energyAtten` is that filter at
load `2 * q`, and the attained peak coefficient
`reflCoeff zL zR * atten q` is `BounceInterface.rEff`
at impedance ratio `zR / zL` and load `q`. The two-sided
pair `matchL`/`matchR` and everything about iterating the
layer step are the extension proved in this project.
-/

theorem reflCoeff_eq_bounce_reflect (zL zR : Rat) :
    reflCoeff zL zR
      = LeanPool.BounceInterface.reflect zL zR := by
  simp only [reflCoeff, LeanPool.BounceInterface.reflect]
  grind

theorem transCoeff_eq_bounce_transmit (zL zR : Rat) :
    transCoeff zL zR
      = LeanPool.BounceInterface.transmit zL zR := by
  simp only [transCoeff,
    LeanPool.BounceInterface.transmit]
  grind

/-- One-sided matching existence, reused from
BounceInterface rather than re-proved. -/
theorem sharp_matching_of_bounce {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    LeanPool.BounceInterface.Matching zL zR
      (reflCoeff zL zR) (transCoeff zL zR) := by
  rw [reflCoeff_eq_bounce_reflect,
    transCoeff_eq_bounce_transmit]
  exact LeanPool.BounceInterface.matching_of_reflect_transmit
    zL zR (by grind) (by grind) (by grind)

/-- One-sided matching uniqueness, reused from
BounceInterface `matching_unique` rather than re-proved. -/
theorem sharp_unique_of_bounce {zL zR r t : Rat}
    (hL : 0 < zL) (hR : 0 < zR)
    (hm : LeanPool.BounceInterface.Matching zL zR r t) :
    r = reflCoeff zL zR ∧ t = transCoeff zL zR := by
  rw [reflCoeff_eq_bounce_reflect,
    transCoeff_eq_bounce_transmit]
  exact LeanPool.BounceInterface.matching_unique
    zL zR (by grind) (by grind) (by grind) r t hm

theorem match_pressure {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    a + matchL zL zR a d = matchR zL zR a d + d := by
  simp only [matchL, matchR]
  have h : zL + zR ≠ 0 := by grind
  grind

theorem match_velocity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    (a - matchL zL zR a d) / zL
      = (matchR zL zR a d - d) / zR := by
  simp only [matchL, matchR]
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  grind

theorem match_unique {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d b c : Rat)
    (hp : a + b = c + d)
    (hv : (a - b) / zL = (c - d) / zR) :
    b = matchL zL zR a d ∧ c = matchR zL zR a d := by
  simp only [matchL, matchR]
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  constructor <;> grind

theorem matchL_one_sided {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    matchL zL zR a 0 = reflCoeff zL zR * a := by
  simp only [matchL, reflCoeff]
  have h : zL + zR ≠ 0 := by grind
  grind

theorem matchR_one_sided {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    matchR zL zR a 0 = transCoeff zL zR * a := by
  simp only [matchR, transCoeff]
  have h : zL + zR ≠ 0 := by grind
  grind

theorem trans_eq_one_add_refl {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR = 1 + reflCoeff zL zR := by
  simp only [transCoeff, reflCoeff]
  have h : zL + zR ≠ 0 := by grind
  grind

theorem refl_abs_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    absR (reflCoeff zL zR) < 1 := by
  have h := LeanPool.BounceInterface.reflect_mem
    zL zR hL hR
  rw [reflCoeff_eq_bounce_reflect]
  by_cases hc : 0 ≤ LeanPool.BounceInterface.reflect zL zR
  · rw [absR_of_nonneg hc]; exact h.2
  · rw [absR_of_nonpos (by grind)]; grind

theorem refl_sq_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR * reflCoeff zL zR < 1 := by
  have h1 := refl_abs_lt_one hL hR
  have h2 := absR_nonneg (reflCoeff zL zR)
  have h3 : absR (reflCoeff zL zR)
      * absR (reflCoeff zL zR) < 1 * 1 := by
    have h4 : 0 < (1 - absR (reflCoeff zL zR))
        * (1 + absR (reflCoeff zL zR)) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  rw [absR_sq] at h3
  grind

theorem trans_pos {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < transCoeff zL zR := by
  rw [transCoeff_eq_bounce_transmit]
  exact LeanPool.BounceInterface.transmit_pos zL zR hL hR

theorem trans_lt_two {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR < 2 := by
  rw [transCoeff_eq_bounce_transmit]
  exact LeanPool.BounceInterface.transmit_lt_two zL zR hL hR

theorem refl_pos_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < reflCoeff zL zR ↔ zL < zR := by
  rw [reflCoeff_eq_bounce_reflect]
  exact LeanPool.BounceInterface.reflect_pos_iff zL zR hL hR

theorem refl_neg_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR < 0 ↔ zR < zL := by
  rw [reflCoeff_eq_bounce_reflect]
  exact LeanPool.BounceInterface.reflect_neg_iff zL zR hL hR

theorem refl_eq_zero_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR = 0 ↔ zL = zR := by
  rw [reflCoeff_eq_bounce_reflect]
  exact LeanPool.BounceInterface.reflect_eq_zero_iff
    zL zR hL hR

theorem trans_eq_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR = 1 ↔ zL = zR := by
  rw [trans_eq_one_add_refl hL hR]
  constructor
  · intro h
    have h1 : reflCoeff zL zR = 0 := by grind
    exact (refl_eq_zero_iff hL hR).mp h1
  · intro h
    have h1 : reflCoeff zL zR = 0 :=
      (refl_eq_zero_iff hL hR).mpr h
    grind

/-- Sharp outgoing flux identity: reflected plus transmitted
flux equals incident flux at a sharp interface.
-/
theorem sharp_flux_identity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    (reflCoeff zL zR * a) * (reflCoeff zL zR * a) / zL
      + (transCoeff zL zR * a)
          * (transCoeff zL zR * a) / zR
      = a * a / zL := by
  simp only [reflCoeff, transCoeff]
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  grind

theorem sharp_coeff_flux_identity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR * reflCoeff zL zR / zL
      + transCoeff zL zR * transCoeff zL zR / zR
      = 1 / zL := by
  have h := sharp_flux_identity hL hR 1
  grind

/-- Reflected fraction of incident flux at a sharp
interface.
-/
@[expose] def reflFrac (zL zR : Rat) : Rat :=
  reflCoeff zL zR * reflCoeff zL zR

/-- Transmitted fraction of incident flux. -/
@[expose] def transFrac (zL zR : Rat) : Rat :=
  zL * (transCoeff zL zR * transCoeff zL zR) / zR

theorem frac_partition {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflFrac zL zR + transFrac zL zR = 1 := by
  have h := LeanPool.BounceInterface.energy_conservation
    zL zR (by grind) (by grind)
  simp only [reflFrac, transFrac,
    LeanPool.BounceInterface.reflectedEnergy,
    LeanPool.BounceInterface.transmittedEnergy,
    reflCoeff_eq_bounce_reflect,
    transCoeff_eq_bounce_transmit] at h ⊢
  grind

theorem reflFrac_nonneg (zL zR : Rat) :
    0 ≤ reflFrac zL zR := sq_nonneg _

theorem reflFrac_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflFrac zL zR < 1 := refl_sq_lt_one hL hR

theorem transFrac_pos {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < transFrac zL zR := by
  simp only [transFrac]
  apply div_pos_of_pos_of_pos _ hR
  exact Rat.mul_pos hL
    (sq_pos_of_ne (by
      have h := trans_pos hL hR
      grind))

theorem transFrac_le_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transFrac zL zR ≤ 1 := by
  have h1 := frac_partition hL hR
  have h2 := reflFrac_nonneg zL zR
  grind

/-! ## Width parameter, retention, attenuation factors

Declared parameters are the impedances `zL`, `zR`, the
wavenumber `k`, and the width `w`, all nonnegative with
impedances positive. Only the product `q = k * w` enters
the dynamics.
-/

/-- Dimensionless interface width `q = k * w`. -/
@[expose] def widthParam (k w : Rat) : Rat := k * w

/-- Retention factor of the layer state per step. -/
@[expose] def retention (q : Rat) : Rat := q / (1 + q)

/-- Peak attenuation factor `1 / (1 + q)`. -/
@[expose] def atten (q : Rat) : Rat := 1 / (1 + q)

/-- Train-energy and alternating-stream attenuation
factor `1 / (1 + 2 * q)`.
-/
@[expose] def energyAtten (q : Rat) : Rat :=
  1 / (1 + 2 * q)

/-- The peak filter is BounceInterface's static attenuation
filter, reused by identification, not redefined in
substance. Its dynamical attainment is proved in
`Attainment`. -/
theorem atten_eq_bounce_atten (q : Rat) :
    atten q = LeanPool.BounceInterface.atten q := rfl

/-- The train-energy factor is the same BounceInterface
filter at load `2 * q`. -/
theorem energyAtten_eq_bounce_atten (q : Rat) :
    energyAtten q
      = LeanPool.BounceInterface.atten (2 * q) := rfl

/-- The attained peak coefficient equals BounceInterface's
static effective bounce `rEff` at ratio `zR / zL`, load
`q`. BounceInterface postulates that product; here it is
the first term of the evolved spike train. -/
theorem reflCoeff_mul_atten_eq_bounce_rEff
    {zL zR q : Rat} (hL : 0 < zL) :
    reflCoeff zL zR * atten q
      = LeanPool.BounceInterface.rEff (zR / zL) q := by
  simp only [reflCoeff, atten,
    LeanPool.BounceInterface.rEff,
    LeanPool.BounceInterface.rSharp,
    LeanPool.BounceInterface.atten]
  have h1 : zL ≠ 0 := by grind
  grind

theorem widthParam_nonneg {k w : Rat}
    (hk : 0 ≤ k) (hw : 0 ≤ w) :
    0 ≤ widthParam k w :=
  Rat.mul_nonneg hk hw

theorem widthParam_pos {k w : Rat}
    (hk : 0 < k) (hw : 0 < w) :
    0 < widthParam k w :=
  Rat.mul_pos hk hw

theorem widthParam_eq_zero {k w : Rat}
    (_hk : 0 ≤ k) (_hw : 0 ≤ w) :
    widthParam k w = 0 ↔ k = 0 ∨ w = 0 := by
  simp only [widthParam]
  exact Rat.mul_eq_zero

theorem one_add_q_pos {q : Rat} (hq : 0 ≤ q) :
    0 < 1 + q := by grind

theorem one_add_q_ne {q : Rat} (hq : 0 ≤ q) :
    (1 + q) ≠ 0 := by grind

theorem retention_nonneg {q : Rat} (hq : 0 ≤ q) :
    0 ≤ retention q :=
  div_nonneg_of_nonneg_of_pos hq (one_add_q_pos hq)

theorem retention_lt_one {q : Rat} (hq : 0 ≤ q) :
    retention q < 1 := by
  simp only [retention]
  exact div_lt_one_of_lt_of_pos (one_add_q_pos hq)
    (by grind)

theorem retention_pos {q : Rat} (hq : 0 < q) :
    0 < retention q :=
  div_pos_of_pos_of_pos hq (one_add_q_pos (by grind))

theorem retention_eq_zero {q : Rat} (hq : 0 ≤ q) :
    retention q = 0 ↔ q = 0 := by
  simp only [retention]
  constructor
  · intro h
    by_cases hne : q = 0
    · exact hne
    · exfalso
      have h2 := congrArg (· * (1 + q)) h
      simp at h2
      have h3 : (1 + q) ≠ 0 := one_add_q_ne hq
      grind
  · intro h
    rw [h]
    grind

theorem atten_pos {q : Rat} (hq : 0 ≤ q) :
    0 < atten q := by
  rw [atten_eq_bounce_atten]
  exact LeanPool.BounceInterface.atten_pos hq

theorem atten_le_one {q : Rat} (hq : 0 ≤ q) :
    atten q ≤ 1 := by
  rw [atten_eq_bounce_atten]
  exact LeanPool.BounceInterface.atten_le_one hq

theorem atten_lt_one {q : Rat} (hq : 0 < q) :
    atten q < 1 := by
  rw [atten_eq_bounce_atten]
  exact LeanPool.BounceInterface.atten_lt_one hq

theorem atten_eq_one {q : Rat} (hq : 0 ≤ q) :
    atten q = 1 ↔ q = 0 := by
  constructor
  · intro h
    by_cases hne : q = 0
    · exact hne
    · exfalso
      have h1 : atten q < 1 :=
        atten_lt_one (by grind)
      grind
  · intro h
    simp only [atten]
    rw [h]
    grind

theorem energyAtten_pos {q : Rat} (hq : 0 ≤ q) :
    0 < energyAtten q :=
  div_pos_of_pos_of_pos (by grind) (by grind)

theorem energyAtten_le_one {q : Rat} (hq : 0 ≤ q) :
    energyAtten q ≤ 1 := by
  simp only [energyAtten]
  by_cases h : q = 0
  · rw [h]; grind
  · have h1 : 1 / (1 + 2 * q) < 1 :=
      div_lt_one_of_lt_of_pos (by grind) (by grind)
    grind

theorem energyAtten_lt_one {q : Rat} (hq : 0 < q) :
    energyAtten q < 1 := by
  simp only [energyAtten]
  exact div_lt_one_of_lt_of_pos (by grind) (by grind)

theorem energyAtten_le_atten {q : Rat} (hq : 0 ≤ q) :
    energyAtten q ≤ atten q := by
  simp only [energyAtten, atten]
  apply div_le_div_of_cross_le (by grind) (one_add_q_pos hq)
  grind

theorem retention_add_atten {q : Rat} (hq : 0 ≤ q) :
    retention q + atten q = 1 := by
  simp only [retention, atten]
  have h : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem one_sub_retention {q : Rat} (hq : 0 ≤ q) :
    1 - retention q = atten q := by
  have h := retention_add_atten hq
  grind

theorem atten_eq_one_sub_retention {q : Rat}
    (hq : 0 ≤ q) :
    atten q = 1 - retention q := by
  have h := retention_add_atten hq
  grind

theorem retention_eq_one_sub_atten {q : Rat}
    (hq : 0 ≤ q) :
    retention q = 1 - atten q := by
  have h := retention_add_atten hq
  grind

/-- The train-energy identity behind the energy
attenuation factor: `(1 + q)^2 * (1 - retention^2)`
equals `1 + 2 * q`.
-/
theorem train_energy_denominator {q : Rat}
    (hq : 0 ≤ q) :
    (1 + q) * (1 + q)
        * (1 - retention q * retention q)
      = 1 + 2 * q := by
  simp only [retention]
  have h : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem atten_sq_div_one_sub_retention_sq {q : Rat}
    (hq : 0 ≤ q) :
    atten q * atten q
        / (1 - retention q * retention q)
      = energyAtten q := by
  simp only [atten, retention, energyAtten]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  have h2 : (1 + 2 * q) ≠ 0 := by grind
  grind

theorem atten_anti_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 ≤ q2) :
    atten q2 ≤ atten q1 := by
  rw [atten_eq_bounce_atten, atten_eq_bounce_atten]
  by_cases hlt : q1 < q2
  · have := LeanPool.BounceInterface.atten_anti h1 hlt
    grind
  · have heq : q1 = q2 := by grind
    rw [heq]; grind

theorem atten_strict_anti_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 < q2) :
    atten q2 < atten q1 := by
  rw [atten_eq_bounce_atten, atten_eq_bounce_atten]
  exact LeanPool.BounceInterface.atten_anti h1 h

theorem energyAtten_anti_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 ≤ q2) :
    energyAtten q2 ≤ energyAtten q1 := by
  simp only [energyAtten]
  apply div_le_div_of_cross_le (by grind) (by grind)
  grind

theorem retention_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 ≤ q2) :
    retention q1 ≤ retention q2 := by
  have ha := atten_anti_mono h1 h
  have e1 := retention_add_atten h1
  have e2 := retention_add_atten (by grind : 0 ≤ q2)
  grind

theorem retention_strict_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 < q2) :
    retention q1 < retention q2 := by
  have ha := atten_strict_anti_mono h1 h
  have e1 := retention_add_atten h1
  have e2 := retention_add_atten (by grind : 0 ≤ q2)
  grind

/-- Recovery of `q` from the retention factor. -/
theorem q_of_retention {q : Rat} (hq : 0 ≤ q) :
    retention q / (1 - retention q) = q := by
  simp only [retention]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

/-- Recovery of `q` from the attenuation factor. -/
theorem q_of_atten {q : Rat} (hq : 0 ≤ q) :
    1 / atten q - 1 = q := by
  simp only [atten]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem atten_injective {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h : atten q1 = atten q2) : q1 = q2 := by
  have e1 := q_of_atten h1
  have e2 := q_of_atten h2
  rw [h] at e1
  grind

theorem retention_injective {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h : retention q1 = retention q2) : q1 = q2 := by
  have e1 := q_of_retention h1
  have e2 := q_of_retention h2
  rw [h] at e1
  grind

end

end LeanPool.InterfaceWidthEvolution
