/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Neutrino density resonance, interface width, and the
antineutrino sign

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known relations and the
specified dynamics. No oscillation parameter, density,
energy, or width value is assigned anywhere.

The spine is Joe's density and width picture tested on
the one place established physics already runs on it:
a neutrino crossing matter. The known matter effect
(MSW) says the effective mixing is governed by a
detuning between a vacuum term and a matter potential
proportional to density. At one exact density the
detuning vanishes, mixing is maximal, and the
eigenvalue gap is at its floor. Away from that density
on either side the mixing falls off symmetrically, so
the mixing readout alone cannot tell which side of
resonance the neutrino is on. For antineutrinos the
matter potential carries the opposite sign, so when
the vacuum term is positive there is no resonance at
any positive density at all: a sign obstruction, not
a tuning problem.

The candidate addition is the interface width. How
adiabatically the crossing happens is governed in this
model by a declared width `sigma` over which the
potential changes by a declared amount. The
adiabaticity parameter built from the resonance gap
and that width crosses one exactly at a width that
falls out of the relations; wider is strictly more
adiabatic, and the jump bound falls strictly. Whether
any physical boundary realizes this width law remains
open and is not claimed. What is claimed is exactly
what is proved: resonance, symmetry, sign, threshold,
evolution, attainment, and the kill criteria.

Conventional relations credited directly: the
two-flavor matter mixing relations below are the
standard MSW relations as summarized in the Particle
Data Group review of neutrino oscillations, Section 14.5,
equations (14.58) and (14.60)–(14.63). The
width adiabaticity law, jump score, ramp, and
population step are separate candidate model
assumptions (see WidthDynamics, where half the jump
score is specified as the admissible jump fraction);
no Landau-Zener probability is derived or claimed.
Known relations used as declared inputs: matter
potential `k * rho` for declared coupling `k` and
density `rho`; resonance potential `D * c` for declared
vacuum scale `D` and declared `c` standing for the
cosine of twice the vacuum mixing angle; gap squared
`(D * c - A) * (D * c - A) + (D * s) * (D * s)` for
declared `s` standing for the sine of twice the vacuum
mixing angle; effective mixing squared
`(D * s) * (D * s) / gapSq`. The pair `c, s` is not
assigned and no trigonometric identity between them is
needed or used. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 Lean source. Exact `Rat` throughout; no
square root, floating point, or Mathlib.
-/

namespace LeanPool.NeutrinoDensityResonance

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

theorem div_lt_div_of_lt_of_pos
    {a b c : Rat} (hc : 0 < c) (h : a < b) :
    a / c < b / c := by
  rw [Rat.div_lt_iff hc]
  have h1 : b / c * c = b := by grind
  grind

theorem div_le_div_of_le_of_pos
    {a b c : Rat} (hc : 0 < c) (h : a ≤ b) :
    a / c ≤ b / c := by
  by_cases he : a = b
  · rw [he]; grind
  · have := div_lt_div_of_lt_of_pos hc
      (show a < b by grind)
    grind

theorem div_lt_div_of_num_pos_of_den_lt
    {x y z : Rat} (hx : 0 < x) (hy : 0 < y) (h : y < z) :
    x / z < x / y := by
  rw [Rat.div_lt_iff (show (0 : Rat) < z by grind)]
  have hy' : y ≠ 0 := by grind
  have hpos : 0 < x / y :=
    div_pos_of_pos_of_pos hx hy
  have hmul := (Rat.mul_lt_mul_left hpos).mpr h
  have he : x / y * y = x := by grind
  grind

theorem div_eq_zero_of_den_ne {a b : Rat} (hb : b ≠ 0) :
    a / b = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : a / b * b = 0 := by rw [h]; grind
    have h2 : a / b * b = a := by grind
    grind
  · intro h; rw [h]; grind

theorem div_neg_of_neg_of_pos {a b : Rat}
    (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  rw [Rat.div_lt_iff hb]; grind

theorem le_div_of_pos {a b c : Rat} (hb : 0 < b) :
    a ≤ c / b ↔ a * b ≤ c := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ b)
    have he : c / b * b = c := by grind
    grind
  · intro h
    by_cases hc : a ≤ c / b
    · exact hc
    · exfalso
      have hlt : c / b < a := by grind
      have h1 := (Rat.mul_lt_mul_right hb).mpr hlt
      have he : c / b * b = c := by grind
      grind

theorem div_le_of_pos {a b c : Rat} (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ b)
    have he : a / b * b = a := by grind
    grind
  · intro h
    by_cases hc : a / b ≤ c
    · exact hc
    · exfalso
      have hlt : c < a / b := by grind
      have h1 := (Rat.mul_lt_mul_right hb).mpr hlt
      have he : a / b * b = a := by grind
      grind


theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (h : 0 < n) :
    (0 : Rat) < n := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h1]
    have := nat_cast_nonneg k
    grind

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

/-! ## Absolute value and powers -/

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

theorem absR_lt_of_sq_lt {a b : Rat} (hb : 0 ≤ b)
    (h : a * a < b * b) : absR a < b := by
  by_cases hc : absR a < b
  · exact hc
  · exfalso
    have h1 : b ≤ absR a := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hb
    have h3 := Rat.mul_le_mul_of_nonneg_right h1
      (absR_nonneg a)
    rw [absR_sq] at h3
    grind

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

theorem powR_ne_zero {a : Rat} (ha : a ≠ 0) (n : Nat) :
    powR a n ≠ 0 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => exact ha h1
    | inr h1 => exact ih h1

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_abs {a : Rat} (n : Nat) :
    absR (powR a n) = powR (absR a) n := by
  induction n with
  | zero => grind [powR, absR]
  | succ k ih =>
    rw [powR_succ, powR_succ, absR_mul, ih]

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

/-! ## Declared inputs and known relations

`D` is the declared vacuum scale, `c` and `s` stand for
the cosine and sine of twice the vacuum mixing angle,
`k` is the declared matter coupling, `rho` the declared
density, `A` a matter potential, `sigma` the declared
interface width, and `delta` the declared potential
change across that width. No value is assigned to any
of them. -/

/-- Matter potential from density, known proportionality. -/
@[expose] def matterPotential (k rho : Rat) : Rat := k * rho

/-- Resonance potential: detuning vanishes here. -/
@[expose] def resonancePotential (D c : Rat) : Rat := D * c

/-- Resonance density, falls out of the relations. -/
@[expose] def resonanceDensity (D c k : Rat) : Rat :=
  D * c / k

/-- Detuning between vacuum term and matter potential. -/
@[expose] def detuning (D c A : Rat) : Rat := D * c - A

/-- Effective gap squared in matter, known relation. -/
@[expose] def gapSq (D c s A : Rat) : Rat :=
  detuning D c A * detuning D c A + (D * s) * (D * s)

/-- Effective mixing squared in matter, known relation. -/
@[expose] def sinSqM (D c s A : Rat) : Rat :=
  (D * s) * (D * s) / gapSq D c s A

/-- Complementary mixing squared in matter. -/
@[expose] def cosSqM (D c s A : Rat) : Rat :=
  detuning D c A * detuning D c A / gapSq D c s A

/-- Signed cosine readout against a declared gap whose
square is the gap squared. -/
@[expose] def cosM (D c A gap : Rat) : Rat :=
  detuning D c A / gap

/-- Antineutrino potential: the sign flips. -/
@[expose] def antiPotential (A : Rat) : Rat := -A

/-- Candidate adiabaticity: resonance gap squared times
interface width over declared potential change. -/
@[expose] def adiabaticGamma
    (D s sigma delta : Rat) : Rat :=
  (D * s) * (D * s) * sigma / delta

/-- Width at which adiabaticity is one. Falls out. -/
@[expose] def sigmaStar (D s delta : Rat) : Rat :=
  delta / ((D * s) * (D * s))

/-- Candidate jump score from adiabaticity. A score
only; WidthDynamics specifies half of it as the
admissible jump fraction in the population dynamics. -/
@[expose] def jumpBound (gamma : Rat) : Rat :=
  1 / (1 + gamma)

theorem matterPotential_pos {k rho : Rat}
    (hk : 0 < k) (hr : 0 < rho) :
    0 < matterPotential k rho :=
  Rat.mul_pos hk hr

theorem matterPotential_mono_density {k rho1 rho2 : Rat}
    (hk : 0 < k) (h : rho1 < rho2) :
    matterPotential k rho1 < matterPotential k rho2 := by
  unfold matterPotential
  exact (Rat.mul_lt_mul_left hk).mpr h

theorem matterPotential_injective {k rho1 rho2 : Rat}
    (hk : k ≠ 0)
    (h : matterPotential k rho1 = matterPotential k rho2) :
    rho1 = rho2 := by
  unfold matterPotential at h
  grind

theorem resonanceDensity_potential {D c k : Rat}
    (hk : k ≠ 0) :
    matterPotential k (resonanceDensity D c k)
      = resonancePotential D c := by
  unfold matterPotential resonanceDensity resonancePotential
  grind

theorem resonanceDensity_pos {D c k : Rat}
    (hD : 0 < D) (hc : 0 < c) (hk : 0 < k) :
    0 < resonanceDensity D c k := by
  unfold resonanceDensity
  exact div_pos_of_pos_of_pos (Rat.mul_pos hD hc) hk

theorem density_at_resonance_iff {D c k rho : Rat}
    (hk : 0 < k) :
    matterPotential k rho = resonancePotential D c
      ↔ rho = resonanceDensity D c k := by
  unfold matterPotential resonancePotential resonanceDensity
  constructor
  · intro h; grind
  · intro h; rw [h]; grind

theorem detuning_zero_iff {D c A : Rat} :
    detuning D c A = 0 ↔ A = resonancePotential D c := by
  unfold detuning resonancePotential
  constructor <;> intro h <;> grind

theorem detuning_pos_iff {D c A : Rat} :
    0 < detuning D c A ↔ A < resonancePotential D c := by
  unfold detuning resonancePotential
  constructor <;> intro h <;> grind

theorem detuning_neg_iff {D c A : Rat} :
    detuning D c A < 0 ↔ resonancePotential D c < A := by
  unfold detuning resonancePotential
  constructor <;> intro h <;> grind

theorem detuning_at_resonance (D c : Rat) :
    detuning D c (resonancePotential D c) = 0 := by
  unfold detuning resonancePotential; grind

theorem gapSq_pos {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    0 < gapSq D c s A := by
  unfold gapSq
  have h1 := sq_nonneg (detuning D c A)
  have h2 : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  grind

theorem gapSq_ge_floor (D c s A : Rat) :
    (D * s) * (D * s) ≤ gapSq D c s A := by
  unfold gapSq
  have h1 := sq_nonneg (detuning D c A)
  grind

theorem gapSq_eq_floor_iff {D c s A : Rat} :
    gapSq D c s A = (D * s) * (D * s)
      ↔ A = resonancePotential D c := by
  unfold gapSq
  constructor
  · intro h
    have h1 : detuning D c A * detuning D c A = 0 := by
      grind
    have h2 : detuning D c A = 0 := by
      cases Rat.mul_eq_zero.mp h1 with
      | inl h3 => exact h3
      | inr h3 => exact h3
    exact detuning_zero_iff.mp h2
  · intro h
    rw [h, detuning_at_resonance]; grind

theorem gapSq_at_resonance (D c s : Rat) :
    gapSq D c s (resonancePotential D c)
      = (D * s) * (D * s) := by
  unfold gapSq
  rw [detuning_at_resonance]; grind

theorem gapSq_gt_floor_of_ne {D c s A : Rat}
    (h : A ≠ resonancePotential D c) :
    (D * s) * (D * s) < gapSq D c s A := by
  have hle := gapSq_ge_floor D c s A
  by_cases he : gapSq D c s A = (D * s) * (D * s)
  · exact absurd (gapSq_eq_floor_iff.mp he) h
  · grind

theorem sinSqM_pos {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    0 < sinSqM D c s A := by
  unfold sinSqM
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs))
    (gapSq_pos hD hs)

theorem sinSqM_le_one {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    sinSqM D c s A ≤ 1 := by
  unfold sinSqM
  exact div_le_one_of_le_of_pos (gapSq_pos hD hs)
    (gapSq_ge_floor D c s A)

theorem sinSqM_eq_one_iff {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    sinSqM D c s A = 1 ↔ A = resonancePotential D c := by
  unfold sinSqM
  have hg := gapSq_pos (D := D) (c := c) (s := s) (A := A)
    hD hs
  constructor
  · intro h
    have h1 : (D * s) * (D * s) = gapSq D c s A := by
      have h2 : (D * s) * (D * s) / gapSq D c s A
          * gapSq D c s A = gapSq D c s A := by
        rw [h]; grind
      have h3 : (D * s) * (D * s) / gapSq D c s A
          * gapSq D c s A = (D * s) * (D * s) := by grind
      grind
    exact gapSq_eq_floor_iff.mp h1.symm
  · intro h
    rw [h, gapSq_at_resonance]
    have hne : (D * s) * (D * s) ≠ 0 := by
      have := Rat.mul_pos (Rat.mul_pos hD hs)
        (Rat.mul_pos hD hs)
      grind
    grind

theorem sinSqM_lt_one_of_ne {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : A ≠ resonancePotential D c) :
    sinSqM D c s A < 1 := by
  have hle := sinSqM_le_one (D := D) (c := c) (s := s)
    (A := A) hD hs
  by_cases he : sinSqM D c s A = 1
  · exact absurd ((sinSqM_eq_one_iff hD hs).mp he) h
  · grind

theorem sinSqM_at_resonance {D c s : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    sinSqM D c s (resonancePotential D c) = 1 :=
  (sinSqM_eq_one_iff hD hs).mpr rfl

theorem cosSqM_nonneg {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    0 ≤ cosSqM D c s A := by
  unfold cosSqM
  exact div_nonneg_of_nonneg_of_pos
    (sq_nonneg _) (gapSq_pos hD hs)

theorem cosSqM_lt_one {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    cosSqM D c s A < 1 := by
  unfold cosSqM gapSq
  apply div_lt_one_of_lt_of_pos
  · have h1 := sq_nonneg (detuning D c A)
    have h2 : 0 < (D * s) * (D * s) :=
      Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
    grind
  · have h2 : 0 < (D * s) * (D * s) :=
      Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
    grind

theorem cosSqM_eq_zero_iff {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    cosSqM D c s A = 0 ↔ A = resonancePotential D c := by
  unfold cosSqM
  have hg := gapSq_pos (D := D) (c := c) (s := s) (A := A)
    hD hs
  constructor
  · intro h
    rw [div_eq_zero_of_den_ne (by grind :
      gapSq D c s A ≠ 0)] at h
    have h2 : detuning D c A = 0 := by
      cases Rat.mul_eq_zero.mp h with
      | inl h3 => exact h3
      | inr h3 => exact h3
    exact detuning_zero_iff.mp h2
  · intro h
    rw [h, detuning_at_resonance]; grind

theorem sin_add_cos {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    sinSqM D c s A + cosSqM D c s A = 1 := by
  unfold sinSqM cosSqM gapSq
  have hg : detuning D c A * detuning D c A
      + (D * s) * (D * s) ≠ 0 := by
    have h := gapSq_pos (D := D) (c := c) (s := s) (A := A)
      hD hs
    unfold gapSq at h
    grind
  grind

theorem detuning_mirror (D c A : Rat) :
    detuning D c (2 * resonancePotential D c - A)
      = -detuning D c A := by
  unfold detuning resonancePotential; grind

theorem gapSq_mirror (D c s A : Rat) :
    gapSq D c s (2 * resonancePotential D c - A)
      = gapSq D c s A := by
  unfold gapSq
  rw [detuning_mirror]; grind

theorem sinSqM_mirror (D c s A : Rat) :
    sinSqM D c s (2 * resonancePotential D c - A)
      = sinSqM D c s A := by
  unfold sinSqM
  rw [gapSq_mirror]

theorem cosSqM_mirror (D c s A : Rat) :
    cosSqM D c s (2 * resonancePotential D c - A)
      = cosSqM D c s A := by
  unfold cosSqM
  rw [detuning_mirror, gapSq_mirror]; grind

theorem sinSqM_decreases_away {D c s A B : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : detuning D c A * detuning D c A
      < detuning D c B * detuning D c B) :
    sinSqM D c s B < sinSqM D c s A := by
  unfold sinSqM gapSq
  have hnum : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  have hgA : 0 < detuning D c A * detuning D c A
      + (D * s) * (D * s) := by
    have := sq_nonneg (detuning D c A); grind
  exact div_lt_div_of_num_pos_of_den_lt hnum hgA (by grind)

theorem anti_detuning {D c A : Rat} :
    detuning D c (antiPotential A) = D * c + A := by
  unfold detuning antiPotential; grind

theorem anti_no_resonance {D c A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hA : 0 < A) :
    detuning D c (antiPotential A) ≠ 0 := by
  rw [anti_detuning]
  have := Rat.mul_pos hD hc
  grind

theorem anti_gapSq_gt {D c s A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hA : 0 < A) :
    gapSq D c s A < gapSq D c s (antiPotential A) := by
  unfold gapSq
  rw [anti_detuning]
  unfold detuning
  have hDc : 0 < D * c := Rat.mul_pos hD hc
  have hprod : 0 < (D * c) * A := Rat.mul_pos hDc hA
  have hexp1 : (D * c + A) * (D * c + A)
      = (D * c - A) * (D * c - A) + 4 * ((D * c) * A) := by
    grind
  grind

theorem anti_sinSqM_lt {D c s A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hA : 0 < A) :
    sinSqM D c s (antiPotential A) < sinSqM D c s A := by
  unfold sinSqM
  have hnum : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  have hg := gapSq_pos (D := D) (c := c) (s := s) (A := A)
    hD hs
  have hgt := anti_gapSq_gt (D := D) (c := c) (s := s)
    (A := A) hD hc hA
  exact div_lt_div_of_num_pos_of_den_lt hnum hg hgt

theorem cosM_sq {D c s A gap : Rat}
    (hgap : gap * gap = gapSq D c s A)
    (hgap0 : gap ≠ 0) :
    cosM D c A gap * cosM D c A gap = cosSqM D c s A := by
  unfold cosM cosSqM
  rw [← hgap]; grind

theorem cosM_sign_below {D c A gap : Rat}
    (hgap : 0 < gap) (h : A < resonancePotential D c) :
    0 < cosM D c A gap := by
  unfold cosM
  exact div_pos_of_pos_of_pos
    (detuning_pos_iff.mpr h) hgap

theorem cosM_sign_above {D c A gap : Rat}
    (hgap : 0 < gap) (h : resonancePotential D c < A) :
    cosM D c A gap < 0 := by
  unfold cosM
  exact div_neg_of_neg_of_pos
    (detuning_neg_iff.mpr h) hgap

theorem cosM_eq_zero_iff {D c A gap : Rat}
    (hgap : gap ≠ 0) :
    cosM D c A gap = 0 ↔ A = resonancePotential D c := by
  unfold cosM
  rw [div_eq_zero_of_den_ne hgap]
  exact detuning_zero_iff

theorem potential_from_cosM {D c A gap : Rat}
    (hgap : gap ≠ 0) :
    A = resonancePotential D c - cosM D c A gap * gap := by
  unfold cosM detuning resonancePotential
  grind

theorem gamma_pos {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    0 < adiabaticGamma D s sigma delta := by
  unfold adiabaticGamma
  apply div_pos_of_pos_of_pos _ hdel
  exact Rat.mul_pos
    (Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs))
    hsig

theorem gamma_mono_sigma {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta)
    (h : sigma1 < sigma2) :
    adiabaticGamma D s sigma1 delta
      < adiabaticGamma D s sigma2 delta := by
  unfold adiabaticGamma
  apply div_lt_div_of_lt_of_pos hdel
  have hpos : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  exact (Rat.mul_lt_mul_left hpos).mpr h

theorem gamma_mono_delta {D s sigma delta1 delta2 : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hd1 : 0 < delta1) (h : delta1 < delta2) :
    adiabaticGamma D s sigma delta2
      < adiabaticGamma D s sigma delta1 := by
  unfold adiabaticGamma
  have hnum : 0 < (D * s) * (D * s) * sigma :=
    Rat.mul_pos
      (Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs))
      hsig
  exact div_lt_div_of_num_pos_of_den_lt hnum hd1 h

theorem sigmaStar_pos {D s delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta) :
    0 < sigmaStar D s delta := by
  unfold sigmaStar
  exact div_pos_of_pos_of_pos hdel
    (Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs))

theorem gamma_at_sigmaStar {D s delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta) :
    adiabaticGamma D s (sigmaStar D s delta) delta = 1 := by
  unfold adiabaticGamma sigmaStar
  have h1 : (D * s) * (D * s) ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos hD hs)
      (Rat.mul_pos hD hs)
    grind
  have h2 : delta ≠ 0 := by grind
  grind

theorem gamma_ge_one_iff {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta) :
    1 ≤ adiabaticGamma D s sigma delta
      ↔ sigmaStar D s delta ≤ sigma := by
  unfold adiabaticGamma sigmaStar
  have hpos : 0 < (D * s) * (D * s) :=
    Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
  constructor
  · intro h
    rw [le_div_of_pos hdel] at h
    rw [div_le_of_pos hpos]
    grind
  · intro h
    rw [div_le_of_pos hpos] at h
    rw [le_div_of_pos hdel]
    grind

theorem gamma_lt_one_iff {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta) :
    adiabaticGamma D s sigma delta < 1
      ↔ sigma < sigmaStar D s delta := by
  have h := gamma_ge_one_iff (D := D) (s := s)
    (sigma := sigma) (delta := delta) hD hs hdel
  constructor <;> intro hh <;> grind

theorem gamma_eq_one_iff {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta) :
    adiabaticGamma D s sigma delta = 1
      ↔ sigma = sigmaStar D s delta := by
  constructor
  · intro h
    have hge : sigmaStar D s delta ≤ sigma :=
      (gamma_ge_one_iff hD hs hdel).mp (by grind)
    by_cases he : sigma = sigmaStar D s delta
    · exact he
    · exfalso
      have hlt : sigmaStar D s delta < sigma := by grind
      have hgamma := gamma_mono_sigma hD hs hdel hlt
      rw [gamma_at_sigmaStar hD hs hdel] at hgamma
      grind
  · intro h
    rw [h]
    exact gamma_at_sigmaStar hD hs hdel

theorem jumpBound_pos {gamma : Rat} (h : 0 ≤ gamma) :
    0 < jumpBound gamma := by
  unfold jumpBound
  exact div_pos_of_pos_of_pos (by grind) (by grind)

theorem jumpBound_lt_one {gamma : Rat} (h : 0 < gamma) :
    jumpBound gamma < 1 := by
  unfold jumpBound
  exact div_lt_one_of_lt_of_pos (by grind) (by grind)

theorem jumpBound_antitone {g1 g2 : Rat}
    (h1 : 0 ≤ g1) (h : g1 < g2) :
    jumpBound g2 < jumpBound g1 := by
  unfold jumpBound
  exact div_lt_div_of_num_pos_of_den_lt (by grind)
    (by grind) (by grind)

theorem jumpBound_at_one : jumpBound 1 = 1 / 2 := by
  unfold jumpBound; grind

theorem jumpBound_le_half_iff {gamma : Rat}
    (h : 0 ≤ gamma) :
    jumpBound gamma ≤ 1 / 2 ↔ 1 ≤ gamma := by
  unfold jumpBound
  constructor
  · intro hh
    rw [div_le_of_pos (by grind : (0 : Rat) < 1 + gamma)]
      at hh
    grind
  · intro hh
    rw [div_le_of_pos (by grind : (0 : Rat) < 1 + gamma)]
    grind

/-! ## Main results: known relations, resonance, width -/

theorem known_msw_relations {D c s k rho A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hk : 0 < k)
    (hrho : 0 < rho) (hA : 0 < A) :
    matterPotential k (resonanceDensity D c k)
        = resonancePotential D c
      ∧ 0 < resonanceDensity D c k
      ∧ 0 < matterPotential k rho
      ∧ 0 < gapSq D c s A
      ∧ (D * s) * (D * s) ≤ gapSq D c s A
      ∧ 0 < sinSqM D c s A
      ∧ sinSqM D c s A ≤ 1
      ∧ 0 ≤ cosSqM D c s A
      ∧ cosSqM D c s A < 1
      ∧ sinSqM D c s A + cosSqM D c s A = 1 := by
  have _hApos := hA
  refine ⟨resonanceDensity_potential (by grind),
    resonanceDensity_pos hD hc hk,
    matterPotential_pos hk hrho,
    gapSq_pos hD hs,
    gapSq_ge_floor D c s A,
    sinSqM_pos hD hs,
    sinSqM_le_one hD hs,
    cosSqM_nonneg hD hs,
    cosSqM_lt_one hD hs,
    sin_add_cos hD hs⟩

theorem resonance_maximal_mixing {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    (sinSqM D c s A = 1 ↔ A = resonancePotential D c)
      ∧ (gapSq D c s A = (D * s) * (D * s)
        ↔ A = resonancePotential D c)
      ∧ (cosSqM D c s A = 0 ↔ A = resonancePotential D c)
      ∧ (detuning D c A = 0 ↔ A = resonancePotential D c)
      ∧ sinSqM D c s (resonancePotential D c) = 1
      ∧ gapSq D c s (resonancePotential D c)
        = (D * s) * (D * s)
      ∧ (A ≠ resonancePotential D c
        → sinSqM D c s A < 1
          ∧ (D * s) * (D * s) < gapSq D c s A)
      ∧ sinSqM D c s (2 * resonancePotential D c - A)
        = sinSqM D c s A
      ∧ gapSq D c s (2 * resonancePotential D c - A)
        = gapSq D c s A := by
  refine ⟨sinSqM_eq_one_iff hD hs,
    gapSq_eq_floor_iff,
    cosSqM_eq_zero_iff hD hs,
    detuning_zero_iff,
    sinSqM_at_resonance hD hs,
    gapSq_at_resonance D c s,
    fun h => ⟨sinSqM_lt_one_of_ne hD hs h,
      gapSq_gt_floor_of_ne h⟩,
    sinSqM_mirror D c s A,
    gapSq_mirror D c s A⟩

theorem adiabatic_width_threshold {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    0 < adiabaticGamma D s sigma delta
      ∧ 0 < sigmaStar D s delta
      ∧ adiabaticGamma D s (sigmaStar D s delta) delta = 1
      ∧ (1 ≤ adiabaticGamma D s sigma delta
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ (adiabaticGamma D s sigma delta < 1
        ↔ sigma < sigmaStar D s delta)
      ∧ (adiabaticGamma D s sigma delta = 1
        ↔ sigma = sigmaStar D s delta)
      ∧ jumpBound (adiabaticGamma D s sigma delta) < 1
      ∧ (jumpBound (adiabaticGamma D s sigma delta) ≤ 1 / 2
        ↔ sigmaStar D s delta ≤ sigma) := by
  have hg := gamma_pos hD hs hsig hdel
  refine ⟨hg,
    sigmaStar_pos hD hs hdel,
    gamma_at_sigmaStar hD hs hdel,
    gamma_ge_one_iff hD hs hdel,
    gamma_lt_one_iff hD hs hdel,
    gamma_eq_one_iff hD hs hdel,
    jumpBound_lt_one hg,
    ?_⟩
  rw [jumpBound_le_half_iff (by grind : (0 : Rat)
    ≤ adiabaticGamma D s sigma delta)]
  exact gamma_ge_one_iff hD hs hdel
