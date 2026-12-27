/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.BoundaryScatter
public import LeanPool.BounceInterface.Interface

/-! # Light bounce and mass difference feedback on sigma

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
relations and the specified dynamics. No values are
assigned and no data is invented.

Joe's candidate, stated plainly: light bounce and
mass difference effect one another. Both channels read
the same boundary width `sigma`, and each channel's
reading pulls the width the other channel sees, so
`sigma` is not a static input here but the consensus
the two channels evolve toward together. This is
distinct from GravityHesitanceAtmosphere, where the
width is fixed and each channel only identifies it
one way. Here the coupling itself is the object:
cross gains, mutual motion, an exact invariant, a
consensus width, stability regimes, and kill criteria
on the coupled evolution.

Coordinates are dimensionless. The state is a pair of
width-ratio estimates `(p, q)`: `p` is the width over
declared scale height `H` that the mass channel
reports, `q` is the width over `H` that the light
bounce reports, so the physical width each channel
sees is `p * H` resp. `q * H`, and consensus `c`
gives `sigma = c * H`. The mass channel readout at
width ratio `x` is the hesitance deficit fraction
`x / (1 + x)`: reported mass is outside mass scaled
by `1 / (1 + x)`. The light channel readout at
declared dimensionless load `u` (wavenumber times `H`)
is BounceInterface sharp reflection attenuated at load
`u * x`, imported and reused, not re-derived; its
loss fraction is `u * x / (1 + u * x)`. Each readout
inverts exactly to its width ratio.

Feedback step, with declared gains `a` (optical pull
toward the mass estimate) and `b` (mass pull toward
the optical estimate): `p` moves toward `q` by gain
`b`, `q` moves toward `p` by gain `a`. Neither
channel is a spectator when both gains are positive
and the estimates disagree; that mutual effect is
proved, with its exact size.

Greg D. Partin's C19 foundation is credited distinctly
in the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no square root, floating
point, or Mathlib.
-/

namespace LeanPool.LightBounceMassFeedback

public section

/-! ## Rational helpers -/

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

theorem div_le_one_of_le_of_pos
    {a b : Rat} (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  by_cases hc : a = b
  · rw [hc]; grind
  · have := div_lt_one_of_lt_of_pos hb
      (show a < b by grind)
    grind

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

/-! ## Absolute value, powers, sums -/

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

theorem le_absR (a : Rat) : a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]
  · rw [absR_of_nonpos (by grind)]; grind

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]

theorem absR_sq (a : Rat) : absR a * absR a = a * a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_mul (a b : Rat) :
    absR (a * b) = absR a * absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absR_of_nonneg (Rat.mul_nonneg ha hb),
      absR_of_nonneg ha, absR_of_nonneg hb]
  · rw [absR_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha (by grind)),
      absR_of_nonneg ha, absR_of_nonpos (by grind : b ≤ 0)]
    grind
  · have hle : a * b ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos hb
        (show a ≤ 0 by grind)
      grind
    rw [absR_of_nonpos hle, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonneg hb]
    grind
  · have h : (0 : Rat) ≤ a * b := by
      have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absR_of_nonneg h, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonpos (by grind : b ≤ 0)]
    grind

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h1 : 0 ≤ a
    · rw [absR_of_nonneg h1] at h; exact h
    · rw [absR_of_nonpos (by grind)] at h; grind
  · intro h; rw [h]; simp [absR]

/-- Rational power by recursion on the exponent. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => a * powR a n

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = a * powR a n := rfl

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_nonneg ha ih

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_pos ha ih

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_lt_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {n : Nat} (hn : 0 < n) : powR a n < 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [powR_succ]
    have hle := powR_le_one ha0 (by grind) k
    have hnn := powR_nonneg ha0 k
    by_cases hk : powR a k = 0
    · rw [hk]; grind
    · have hpos : 0 < powR a k := by grind
      have h := (Rat.mul_lt_mul_right hpos).mpr ha1
      grind

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ]
    constructor
    · intro h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 => exact h1
      | inr h1 =>
        by_cases hk : k = 0
        · rw [hk] at h1; grind [powR]
        · exact (ih (by omega)).mp h1
    · intro h; rw [h]; grind

theorem powR_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : Nat) : powR a n ≤ powR b n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ]
    have hb : 0 ≤ b := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left ih ha
    have h2 := Rat.mul_le_mul_of_nonneg_right hab
      (powR_nonneg hb k)
    grind

theorem powR_strict_mono {a b : Rat} (ha : 0 < a)
    (hab : a < b) {n : Nat} (hn : 0 < n) :
    powR a n < powR b n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ, powR_succ]
    by_cases hk : k = 0
    · rw [hk]; grind [powR]
    · have hlt := ih (by omega)
      have hpos := powR_pos ha k
      have h1 := (Rat.mul_lt_mul_left ha).mpr hlt
      have h2 := (Rat.mul_lt_mul_right
        (powR_pos (by grind : 0 < b) k)).mpr hab
      grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hcast]
    have hnn := nat_cast_nonneg k
    have h1 := Rat.mul_le_mul_of_nonneg_left ih
      (show (0 : Rat) ≤ 1 + x by grind)
    have h2 : (0 : Rat) ≤ k * (x * x) :=
      Rat.mul_nonneg hnn (sq_nonneg x)
    have hexp : (1 + x) * (1 + k * x)
        = 1 + ((k : Rat) + 1) * x + k * (x * x) := by
      grind
    grind

theorem powR_inv {r : Rat} (hr0 : 0 < r) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, ih]
    have hp := powR_pos hr0 k
    have hp' : powR r k ≠ 0 := by grind
    have hr' : r ≠ 0 := by grind
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by grind
  rw [hbase] at hb
  have hpow : powR (1 / r) n = 1 / powR r n :=
    powR_inv hr0 n
  rw [hpow] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have hnn := nat_cast_nonneg n
    have h := Rat.mul_nonneg hnn hx
    grind
  have hp := powR_pos hr0 n
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (by grind : (0 : Rat) ≤ powR r n)
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    grind
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r)) < powR r n := by
      grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := by
  by_cases hr : r = 0
  · exact ⟨1, by rw [hr]; grind [powR]⟩
  · have hrpos : 0 < r := by grind
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((1 / eps) / ((1 - r) / r))
    refine ⟨n, ?_⟩
    have hb := powR_decay_bound hrpos hr1 n
    have hx : (0 : Rat) < (1 - r) / r :=
      div_pos_of_pos_of_pos (by grind) hrpos
    have hnn := nat_cast_nonneg n
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg hnn (by grind : (0 : Rat)
        ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps < 1 + n * ((1 - r) / r) := by
        grind
      have h2 := (Rat.mul_lt_mul_left heps).mpr h1
      have e : eps * (1 / eps) = 1 := by grind
      grind
    grind

/-- Finite sum by recursion on the number of terms. -/
@[expose] def sumR (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem sumR_zero (f : Nat → Rat) : sumR f 0 = 0 := rfl

theorem sumR_succ (f : Nat → Rat) (n : Nat) :
    sumR f (n + 1) = sumR f n + f n := rfl

theorem geometric_sum {a : Rat} (ha : a ≠ 1) (n : Nat) :
    sumR (fun k => powR a k) n
      = (1 - powR a n) / (1 - a) := by
  induction n with
  | zero => grind [sumR, powR]
  | succ k ih =>
    rw [sumR_succ, ih, powR_succ]
    have h : (1 : Rat) - a ≠ 0 := by grind
    grind

theorem sumR_nonneg {f : Nat → Rat}
    (hf : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ sumR f n := by
  induction n with
  | zero => grind [sumR]
  | succ k ih => rw [sumR_succ]; have := hf k; grind

/-! ## The two channel readouts -/

/-- Mass channel readout at width ratio `x`: the
hesitance deficit fraction. Reported mass is outside
mass scaled by `1 - mu x`. -/
@[expose] def mu (x : Rat) : Rat := x / (1 + x)

/-- Light channel loss fraction at declared load `u`
and width ratio `x`: the fraction of the sharp bounce
the boundary width absorbs. -/
@[expose] def ell (u x : Rat) : Rat := (u * x) / (1 + u * x)

/-- Width ratio recovered from a mass deficit
fraction. -/
@[expose] def widthOfMu (m : Rat) : Rat := m / (1 - m)

/-- Width ratio recovered from a light loss fraction
at declared load `u`. -/
@[expose] def widthOfEll (u l : Rat) : Rat :=
  l / (u * (1 - l))

/-- Mass the surface channel reports at width ratio
`x`, outside mass `M`. -/
@[expose] def reportedMass (x M : Rat) : Rat :=
  M / (1 + x)

/-- Mass difference between outside mass and reported
mass at width ratio `x`. -/
@[expose] def massDeficit (x M : Rat) : Rat :=
  M - reportedMass x M

/-- Light bounce amplitude at impedance ratio `z`,
declared load `u`, width ratio `x`: BounceInterface
effective reflection at load `u * x`, reused. -/
@[expose] def bounceAmp (z u x : Rat) : Rat :=
  LeanPool.BounceInterface.rEff z (u * x)

/-- Physical width at width ratio `x` and declared
scale height `H`. -/
@[expose] def sigmaOf (H x : Rat) : Rat := x * H

theorem mu_zero : mu 0 = 0 := by unfold mu; grind

theorem ell_zero (u : Rat) : ell u 0 = 0 := by
  unfold ell; grind

theorem mu_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ mu x :=
  div_nonneg_of_nonneg_of_pos hx (by grind)

theorem mu_lt_one {x : Rat} (hx : 0 ≤ x) : mu x < 1 := by
  unfold mu
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + x)]
  grind

theorem mu_pos {x : Rat} (hx : 0 < x) : 0 < mu x :=
  div_pos_of_pos_of_pos hx (by grind)

theorem ell_nonneg {u x : Rat} (hu : 0 ≤ u)
    (hx : 0 ≤ x) : 0 ≤ ell u x :=
  div_nonneg_of_nonneg_of_pos
    (Rat.mul_nonneg hu hx)
    (by have := Rat.mul_nonneg hu hx; grind)

theorem ell_lt_one {u x : Rat} (hu : 0 ≤ u)
    (hx : 0 ≤ x) : ell u x < 1 := by
  unfold ell
  have h := Rat.mul_nonneg hu hx
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + u * x)]
  grind

theorem ell_pos {u x : Rat} (hu : 0 < u)
    (hx : 0 < x) : 0 < ell u x :=
  div_pos_of_pos_of_pos (Rat.mul_pos hu hx)
    (by have := Rat.mul_pos hu hx; grind)

theorem one_sub_mu {x : Rat} (hx : 0 ≤ x) :
    1 - mu x = 1 / (1 + x) := by
  unfold mu; grind

theorem one_sub_ell {u x : Rat} (hu : 0 ≤ u)
    (hx : 0 ≤ x) :
    1 - ell u x = 1 / (1 + u * x) := by
  unfold ell
  have h := Rat.mul_nonneg hu hx
  grind

theorem widthOfMu_mu {x : Rat} (hx : 0 ≤ x) :
    widthOfMu (mu x) = x := by
  unfold widthOfMu mu; grind

theorem mu_widthOfMu {m : Rat} (_hm0 : 0 ≤ m)
    (hm1 : m < 1) : mu (widthOfMu m) = m := by
  unfold mu widthOfMu; grind

theorem widthOfEll_ell {u x : Rat} (hu : 0 < u)
    (hx : 0 ≤ x) : widthOfEll u (ell u x) = x := by
  unfold widthOfEll ell
  have h := Rat.mul_nonneg (by grind : (0 : Rat) ≤ u) hx
  grind

theorem ell_widthOfEll {u l : Rat} (hu : 0 < u)
    (_hl0 : 0 ≤ l) (hl1 : l < 1) :
    ell u (widthOfEll u l) = l := by
  unfold ell widthOfEll
  have hu' : u ≠ 0 := by grind
  have hl' : (1 : Rat) - l ≠ 0 := by grind
  have e : u * (l / (u * (1 - l))) = l / (1 - l) := by
    grind
  rw [e]; grind

theorem mu_strict_mono {x y : Rat} (hx : 0 ≤ x)
    (hxy : x < y) : mu x < mu y := by
  have hdiff : mu y - mu x
      = (y - x) / ((1 + x) * (1 + y)) := by
    unfold mu; grind
  have hden : (0 : Rat) < (1 + x) * (1 + y) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : (0 : Rat) < mu y - mu x := by
    rw [hdiff, Rat.lt_div_iff hden]; grind
  grind

theorem mu_inj {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : mu x = mu y) : x = y := by
  by_cases hc : x = y
  · exact hc
  · exfalso
    cases (Rat.le_total (a := x) (b := y)) with
    | inl hle =>
      have hlt : x < y :=
        Rat.lt_iff_le_and_ne.mpr ⟨hle, hc⟩
      have := mu_strict_mono hx hlt; grind
    | inr hle =>
      have hlt : y < x :=
        Rat.lt_iff_le_and_ne.mpr
          ⟨hle, fun he => hc he.symm⟩
      have := mu_strict_mono hy hlt; grind

theorem ell_strict_mono {u x y : Rat} (hu : 0 < u)
    (hx : 0 ≤ x) (hxy : x < y) :
    ell u x < ell u y := by
  have hdiff : ell u y - ell u x
      = u * (y - x) / ((1 + u * x) * (1 + u * y)) := by
    unfold ell
    have h1 := Rat.mul_nonneg (by grind : (0:Rat) ≤ u) hx
    have h2 : (0 : Rat) ≤ u * y :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hden : (0 : Rat)
      < (1 + u * x) * (1 + u * y) := by
    have h1 := Rat.mul_nonneg (by grind : (0:Rat) ≤ u) hx
    have h2 : (0 : Rat) ≤ u * y :=
      Rat.mul_nonneg (by grind) (by grind)
    exact Rat.mul_pos (by grind) (by grind)
  have hpos : (0 : Rat) < ell u y - ell u x := by
    rw [hdiff, Rat.lt_div_iff hden]
    have := Rat.mul_pos hu (show (0:Rat) < y - x by grind)
    grind
  grind

theorem ell_inj {u x y : Rat} (hu : 0 < u)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ell u x = ell u y) : x = y := by
  by_cases hc : x = y
  · exact hc
  · exfalso
    cases (Rat.le_total (a := x) (b := y)) with
    | inl hle =>
      have hlt : x < y :=
        Rat.lt_iff_le_and_ne.mpr ⟨hle, hc⟩
      have := ell_strict_mono hu hx hlt; grind
    | inr hle =>
      have hlt : y < x :=
        Rat.lt_iff_le_and_ne.mpr
          ⟨hle, fun he => hc he.symm⟩
      have := ell_strict_mono hu hy hlt; grind

/-- The two readouts are the same shape at different
declared loads: light loss is mass deficit of the
loaded width. -/
theorem ell_eq_mu (u x : Rat) : ell u x = mu (u * x) := by
  unfold ell mu; grind

theorem reportedMass_eq {x M : Rat} (hx : 0 ≤ x) :
    reportedMass x M = (1 - mu x) * M := by
  unfold reportedMass mu; grind

theorem massDeficit_eq {x M : Rat} (hx : 0 ≤ x) :
    massDeficit x M = mu x * M := by
  unfold massDeficit reportedMass mu; grind

theorem massDeficit_over_reported {x M : Rat}
    (_hx : 0 ≤ x) (_hM : 0 < M) :
    massDeficit x M / reportedMass x M = x := by
  unfold massDeficit reportedMass; grind

theorem bounceAmp_eq (z u x : Rat) :
    bounceAmp z u x
      = LeanPool.BounceInterface.rSharp z
        / (1 + u * x) := by
  unfold bounceAmp LeanPool.BounceInterface.rEff
    LeanPool.BounceInterface.atten
  grind

theorem bounceAmp_loss {z u x : Rat} (hu : 0 ≤ u)
    (hx : 0 ≤ x) :
    bounceAmp z u x
      = LeanPool.BounceInterface.rSharp z
        * (1 - ell u x) := by
  rw [bounceAmp_eq, one_sub_ell hu hx]; grind

theorem bounceAmp_abs_lt_sharp {z u x : Rat}
    (hz : 1 < z) (hu : 0 < u) (hx : 0 < x) :
    bounceAmp z u x
      < LeanPool.BounceInterface.rSharp z
    ∧ 0 < bounceAmp z u x := by
  have hr : 0 < LeanPool.BounceInterface.rSharp z := by
    unfold LeanPool.BounceInterface.rSharp
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
    grind
  have hload : 0 < u * x := Rat.mul_pos hu hx
  have hlt := LeanPool.BounceInterface.rEff_lt_sharp
    hz hload
  have hpos : 0 < bounceAmp z u x := by
    unfold bounceAmp LeanPool.BounceInterface.rEff
    exact Rat.mul_pos hr
      (LeanPool.BounceInterface.atten_pos
        (by grind))
  exact ⟨hlt, hpos⟩

theorem width_from_bounce {z u x : Rat} (_hz : 1 < z)
    (_hu : 0 < u) (_hx : 0 ≤ x) :
    (LeanPool.BounceInterface.rSharp z
        / bounceAmp z u x - 1) / u = x := by
  have hr : LeanPool.BounceInterface.rSharp z ≠ 0 := by
    unfold LeanPool.BounceInterface.rSharp
    intro hc
    have hnum : z - 1 = 0 := by
      by_cases hd : z + 1 = 0
      · grind
      · have h2 := congrArg (fun t => t * (z + 1)) hc
        simp only [Rat.zero_mul] at h2
        have e : (z - 1) / (z + 1) * (z + 1) = z - 1 := by
          grind
        grind
    grind
  rw [bounceAmp_eq]
  have h := Rat.mul_nonneg (by grind : (0:Rat) ≤ u) _hx
  grind

theorem sigmaOf_pos {H x : Rat} (hH : 0 < H)
    (hx : 0 < x) : 0 < sigmaOf H x :=
  Rat.mul_pos hx hH

/-! ## Main: channel maps and exact inversion -/

theorem channel_maps_and_inversion
    {u x m l : Rat} (hu : 0 < u) (hx : 0 ≤ x)
    (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hl0 : 0 ≤ l) (hl1 : l < 1) :
    0 ≤ mu x ∧ mu x < 1
      ∧ 0 ≤ ell u x ∧ ell u x < 1
      ∧ widthOfMu (mu x) = x
      ∧ mu (widthOfMu m) = m
      ∧ widthOfEll u (ell u x) = x
      ∧ ell u (widthOfEll u l) = l
      ∧ ell u x = mu (u * x)
      ∧ (mu x = 0 ↔ x = 0)
      ∧ (ell u x = 0 ↔ x = 0) := by
  refine ⟨mu_nonneg hx, mu_lt_one hx,
    ell_nonneg (by grind) hx, ell_lt_one (by grind) hx,
    widthOfMu_mu hx, mu_widthOfMu hm0 hm1,
    widthOfEll_ell hu hx, ell_widthOfEll hu hl0 hl1,
    ell_eq_mu u x, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hc : x = 0
      · exact hc
      · have := mu_pos (show (0:Rat) < x by grind)
        grind
    · intro h; rw [h]; exact mu_zero
  · constructor
    · intro h
      by_cases hc : x = 0
      · exact hc
      · have := ell_pos hu (show (0:Rat) < x by grind)
        grind
    · intro h; rw [h]; exact ell_zero u

/-! ## Main: mass channel readout -/

theorem mass_channel_readout
    {x M : Rat} (hx : 0 ≤ x) (hM : 0 < M) :
    reportedMass x M = (1 - mu x) * M
      ∧ massDeficit x M = mu x * M
      ∧ massDeficit x M / reportedMass x M = x
      ∧ (reportedMass x M < M ↔ 0 < x)
      ∧ (massDeficit x M = 0 ↔ x = 0)
      ∧ widthOfMu (massDeficit x M / M) = x := by
  refine ⟨reportedMass_eq hx, massDeficit_eq hx,
    massDeficit_over_reported hx hM, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hc : x = 0
      · rw [hc] at h
        unfold reportedMass at h; grind
      · grind
    · intro h
      rw [reportedMass_eq hx]
      have hmu := mu_pos h
      have h2 := Rat.mul_lt_mul_of_pos_right
        (show (1 : Rat) - mu x < 1 by grind) hM
      grind
  · constructor
    · intro h
      rw [massDeficit_eq hx] at h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 =>
        by_cases hc : x = 0
        · exact hc
        · have := mu_pos (show (0:Rat) < x by grind)
          grind
      | inr h1 => grind
    · intro h; rw [h]
      unfold massDeficit reportedMass; grind
  · rw [massDeficit_eq hx]
    have e : mu x * M / M = mu x := by grind
    rw [e]; exact widthOfMu_mu hx

/-! ## Main: light bounce channel readout -/

theorem light_bounce_channel_readout
    {z u x : Rat} (hz : 1 < z) (hu : 0 < u)
    (hx : 0 ≤ x) :
    bounceAmp z u x
        = LeanPool.BounceInterface.rSharp z
          * (1 - ell u x)
      ∧ (LeanPool.BounceInterface.rSharp z
          / bounceAmp z u x - 1) / u = x
      ∧ 0 < bounceAmp z u x
      ∧ (bounceAmp z u x
          < LeanPool.BounceInterface.rSharp z
        ↔ 0 < x)
      ∧ widthOfEll u
          (1 - bounceAmp z u x
            / LeanPool.BounceInterface.rSharp z)
        = x := by
  have hr : 0 < LeanPool.BounceInterface.rSharp z := by
    unfold LeanPool.BounceInterface.rSharp
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
    grind
  refine ⟨bounceAmp_loss (by grind) hx,
    width_from_bounce hz hu hx, ?_, ?_, ?_⟩
  · unfold bounceAmp LeanPool.BounceInterface.rEff
    exact Rat.mul_pos hr
      (LeanPool.BounceInterface.atten_pos
        (Rat.mul_nonneg (by grind) hx))
  · constructor
    · intro h
      by_cases hc : x = 0
      · rw [hc] at h
        unfold bounceAmp at h
        simp only [Rat.mul_zero,
          LeanPool.BounceInterface.rEff_zero_load] at h
        grind
      · grind
    · intro h
      exact (bounceAmp_abs_lt_sharp hz hu h).1
  · have e : 1 - bounceAmp z u x
        / LeanPool.BounceInterface.rSharp z
        = ell u x := by
      rw [bounceAmp_loss (by grind) hx]; grind
    rw [e]; exact widthOfEll_ell hu hx

end

end LeanPool.LightBounceMassFeedback
