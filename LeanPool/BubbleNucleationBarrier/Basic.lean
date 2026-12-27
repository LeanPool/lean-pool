/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Bubble nucleation barrier in a density-sector ocean

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known relations and the
specified dynamics. The only numerals are structural
ones already inside those known relations: surface
cost scales with radius squared, volume gain with
radius cubed, and the Laplace pressure relation
carries its own factor.

The spine: a bubble of one density sector nucleating
inside another, in the candidate superfluid ocean.
Density is the sector. The interface width sigma is
where the surface cost lives. Classical nucleation
theory, as a known relation, splits the free energy
of a spherical bubble into a surface term that grows
with area and a volume term that grows with volume:
`G(R) = b * R^2 - a * R^3`, where `b` is the declared
surface coefficient (interface cost per area, with
geometric factors absorbed into the declared input)
and `a` is the declared volume coefficient (density
sector gain per volume, geometric factors likewise
absorbed). No values are assigned to `a` or `b`.

What falls out of that one known relation, with no
added numbers: a critical radius `2b / 3a` where the
slope vanishes, a barrier height `4b^3 / 27a^2` at
that radius, a zero crossing at `b / a`, exact sign
regimes on each side, and an exact factorization
showing the barrier is the maximum on nonnegative
radius. Below the critical radius the bubble is
driven to collapse; above it, driven to grow. That
sign split is the candidate content tested here:
whether a physical density sector realizes this
nucleation dynamics remains open and is not claimed.

Greg D. Partin's C19 foundation is credited distinctly
in the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no square root, floating
point, or Mathlib.
-/

namespace LeanPool.BubbleNucleationBarrier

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

theorem mul_neg_of_pos_of_neg
    {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

theorem mul_neg_of_neg_of_pos
    {a b : Rat} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Rat.mul_pos (show (0 : Rat) < -a by grind) hb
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

/-! ## Powers -/

theorem powR_nonneg {x : Rat} (hx : 0 ≤ x) :
    ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := powR_nonneg hx n
    have h : x ^ (n + 1) = x ^ n * x := by grind
    rw [h]
    exact Rat.mul_nonneg ih hx

theorem powR_pos {x : Rat} (hx : 0 < x) :
    ∀ n : Nat, 0 < x ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := powR_pos hx n
    have h : x ^ (n + 1) = x ^ n * x := by grind
    rw [h]
    exact Rat.mul_pos ih hx

theorem powR_ne_zero {x : Rat} (hx : x ≠ 0) :
    ∀ n : Nat, x ^ n ≠ 0
  | 0 => by grind
  | n + 1 => by
    have ih := powR_ne_zero hx n
    have h : x ^ (n + 1) = x ^ n * x := by grind
    rw [h]
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h3 => exact ih h3
    | inr h3 => exact hx h3

/-- Bernoulli bound: `(1 + t) ^ n ≥ 1 + n * t` for
nonnegative `t`. Structural; no constant is fitted. -/
theorem bernoulli {t : Rat} (ht : 0 ≤ t) :
    ∀ n : Nat, 1 + n * t ≤ (1 + t) ^ n
  | 0 => by grind
  | n + 1 => by
    have ih := bernoulli ht n
    have hpow : (1 + t) ^ (n + 1) = (1 + t) ^ n * (1 + t) := by
      grind
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
      simp
    have hnn := nat_cast_nonneg n
    have hprod : (0 : Rat) ≤ n * t * t :=
      Rat.mul_nonneg (Rat.mul_nonneg hnn ht) ht
    rw [hpow, hcast]
    have hmul : (1 + n * t) * (1 + t)
        ≤ (1 + t) ^ n * (1 + t) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    grind

/-- A factor strictly above one eventually exceeds any
declared bound. This is the attainment engine. -/
theorem exists_pow_gt {q : Rat} (hq : 1 < q) (bound : Rat) :
    ∃ n : Nat, bound < q ^ n := by
  have ht : (0 : Rat) ≤ q - 1 := by grind
  obtain ⟨n, hn⟩ := exists_nat_gt (bound / (q - 1))
  refine ⟨n, ?_⟩
  have hb := bernoulli ht n
  have hqeq : q = 1 + (q - 1) := by grind
  have hbound : bound < n * (q - 1) := by
    have hpos : (0 : Rat) < q - 1 := by grind
    rw [Rat.div_lt_iff hpos] at hn
    grind
  rw [hqeq]
  grind

theorem powR_strictMono_succ {q : Rat} (hq : 1 < q)
    (n : Nat) : q ^ n < q ^ (n + 1) := by
  have hpos := powR_pos (show (0 : Rat) < q by grind) n
  have h : q ^ (n + 1) = q ^ n * q := by grind
  rw [h]
  have := Rat.mul_lt_mul_of_pos_left hq hpos
  grind

/-! ## Definitions: the known nucleation relation -/

/-- Free energy of a bubble of radius `R`: surface cost
`b * R^2` minus volume gain `a * R^3`. Declared
coefficients `a` and `b` absorb geometric factors. -/
@[expose] def freeEnergy (a b R : Rat) : Rat :=
  b * (R * R) - a * (R * R * R)

/-- Critical radius: where the slope vanishes. Falls
out of the relation; not assigned. -/
@[expose] def critRadius (a b : Rat) : Rat :=
  2 * b / (3 * a)

/-- Barrier height: free energy at the critical radius. -/
@[expose] def barrier (a b : Rat) : Rat :=
  freeEnergy a b (critRadius a b)

/-- Zero-crossing radius: free energy vanishes here. -/
@[expose] def zeroRadius (a b : Rat) : Rat :=
  b / a

/-- Slope of the free energy in radius. -/
@[expose] def slope (a b R : Rat) : Rat :=
  2 * b * R - 3 * a * (R * R)

/-- Growth driver: sign decides collapse or growth.
Slope is `-R` times this. -/
@[expose] def growth (a b R : Rat) : Rat :=
  3 * a * R - 2 * b

/-- Laplace pressure across a spherical interface of
declared surface coefficient `gamma` at radius `R`:
the known relation `2 * gamma / R`. -/
@[expose] def laplace (gamma R : Rat) : Rat :=
  2 * gamma / R

/-- One specified evolution step: radius moves by
declared step size `h` times the growth driver.
Supercritical bubbles grow, subcritical shrink. -/
@[expose] def step (a b h R : Rat) : Rat :=
  R + h * growth a b R

/-- Iterated specified evolution. -/
@[expose] def iter (a b h : Rat) : Nat → Rat → Rat
  | 0, R => R
  | n + 1, R => step a b h (iter a b h n R)

/-! ## Algebraic identities -/

theorem freeEnergy_factor (a b R : Rat) :
    freeEnergy a b R = R * R * (b - a * R) := by
  simp [freeEnergy]; grind

theorem slope_eq_neg_mul_growth (a b R : Rat) :
    slope a b R = -R * growth a b R := by
  simp [slope, growth]; grind

theorem growth_critRadius {a b : Rat} (ha : a ≠ 0) :
    growth a b (critRadius a b) = 0 := by
  simp [growth, critRadius]
  grind

theorem slope_critRadius {a b : Rat} (ha : a ≠ 0) :
    slope a b (critRadius a b) = 0 := by
  rw [slope_eq_neg_mul_growth, growth_critRadius ha]
  grind

theorem freeEnergy_zeroRadius {a b : Rat} (ha : a ≠ 0) :
    freeEnergy a b (zeroRadius a b) = 0 := by
  rw [freeEnergy_factor]
  simp [zeroRadius]
  grind

theorem critRadius_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) : 0 < critRadius a b :=
  div_pos_of_pos_of_pos (by grind) (by grind)

theorem zeroRadius_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) : 0 < zeroRadius a b :=
  div_pos_of_pos_of_pos hb ha

theorem critRadius_lt_zeroRadius {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) :
    critRadius a b < zeroRadius a b := by
  simp only [critRadius, zeroRadius]
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 3 * a)]
  have heq : b / a * (3 * a) = 3 * b := by grind
  rw [heq]
  grind

theorem three_mul_critRadius {a b : Rat} (ha : a ≠ 0) :
    3 * critRadius a b = 2 * zeroRadius a b := by
  simp [critRadius, zeroRadius]
  grind

/-- Barrier height in closed form. The numerals fall
out of the squared and cubed terms; nothing fitted. -/
theorem barrier_formula {a b : Rat} (ha : a ≠ 0) :
    barrier a b = 4 * (b * b * b) / (27 * (a * a)) := by
  simp [barrier, freeEnergy, critRadius]
  grind

theorem barrier_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) : 0 < barrier a b := by
  rw [barrier_formula (by grind : a ≠ 0)]
  apply div_pos_of_pos_of_pos
  · have h1 := Rat.mul_pos hb hb
    have h2 := Rat.mul_pos h1 hb
    grind
  · have h1 := Rat.mul_pos ha ha
    grind

/-- Exact barrier factorization: the gap below the
barrier is a square times a linear term. This is the
maximum proof and the energy-along-evolution engine. -/
theorem barrier_sub_freeEnergy {a b : Rat} (ha : a ≠ 0)
    (R : Rat) :
    barrier a b - freeEnergy a b R
      = a * ((R - critRadius a b) * (R - critRadius a b))
        * (R + critRadius a b / 2) := by
  rw [barrier_formula ha]
  simp [freeEnergy, critRadius]
  grind

theorem freeEnergy_le_barrier {a b R : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R) :
    freeEnergy a b R ≤ barrier a b := by
  have h := barrier_sub_freeEnergy (a := a) (b := b) (by grind : a ≠ 0) R
  have hc := critRadius_pos ha hb
  have hsq := sq_nonneg (R - critRadius a b)
  have hprod : (0 : Rat)
      ≤ a * ((R - critRadius a b) * (R - critRadius a b))
        * (R + critRadius a b / 2) := by
    apply Rat.mul_nonneg _ (by grind)
    exact Rat.mul_nonneg (by grind) hsq
  grind

theorem freeEnergy_eq_barrier_iff {a b R : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R) :
    freeEnergy a b R = barrier a b
      ↔ R = critRadius a b := by
  have h := barrier_sub_freeEnergy (a := a) (b := b) (by grind : a ≠ 0) R
  have hc := critRadius_pos ha hb
  constructor
  · intro heq
    have hprod : a * ((R - critRadius a b)
        * (R - critRadius a b))
        * (R + critRadius a b / 2) = 0 := by grind
    cases Rat.mul_eq_zero.mp hprod with
    | inl h1 =>
      cases Rat.mul_eq_zero.mp h1 with
      | inl h2 => grind
      | inr h2 =>
        cases Rat.mul_eq_zero.mp h2 with
        | inl h3 => grind
        | inr h3 => grind
    | inr h1 => grind
  · intro heq
    rw [heq]
    simp [barrier]

theorem freeEnergy_lt_barrier_of_ne {a b R : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    (hne : R ≠ critRadius a b) :
    freeEnergy a b R < barrier a b := by
  have hle := freeEnergy_le_barrier ha hb hR
  have hne2 : freeEnergy a b R ≠ barrier a b := by
    intro heq
    exact hne ((freeEnergy_eq_barrier_iff ha hb hR).mp heq)
  grind

/-! ## Sign regimes -/

theorem growth_eq {a b R : Rat} (ha : a ≠ 0) :
    growth a b R = 3 * a * (R - critRadius a b) := by
  simp [growth, critRadius]
  grind

theorem growth_pos_iff {a b R : Rat} (ha : 0 < a) :
    0 < growth a b R ↔ critRadius a b < R := by
  rw [growth_eq (by grind : a ≠ 0)]
  constructor
  · intro h
    by_cases hc : critRadius a b < R
    · exact hc
    · have hle : R - critRadius a b ≤ 0 := by grind
      have := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : Rat) ≤ 3 * a by grind) hle
      grind
  · intro h
    exact Rat.mul_pos (by grind) (by grind)

theorem growth_neg_iff {a b R : Rat} (ha : 0 < a) :
    growth a b R < 0 ↔ R < critRadius a b := by
  rw [growth_eq (by grind : a ≠ 0)]
  constructor
  · intro h
    by_cases hc : R < critRadius a b
    · exact hc
    · have hge : (0 : Rat) ≤ R - critRadius a b := by grind
      have := Rat.mul_nonneg
        (show (0 : Rat) ≤ 3 * a by grind) hge
      grind
  · intro h
    exact mul_neg_of_pos_of_neg (by grind) (by grind)

theorem growth_eq_zero_iff {a b R : Rat} (ha : 0 < a) :
    growth a b R = 0 ↔ R = critRadius a b := by
  rw [growth_eq (by grind : a ≠ 0)]
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => grind
    | inr h1 => grind
  · intro h
    rw [h]; grind

theorem slope_pos_of_subcritical {a b R : Rat}
    (ha : 0 < a) (hR : 0 < R)
    (hc : R < critRadius a b) : 0 < slope a b R := by
  rw [slope_eq_neg_mul_growth]
  have hg : growth a b R < 0 :=
    (growth_neg_iff ha).mpr hc
  have h := Rat.mul_pos hR (show (0 : Rat) < -growth a b R
    by grind)
  grind

theorem slope_neg_of_supercritical {a b R : Rat}
    (ha : 0 < a) (hb : 0 < b)
    (hc : critRadius a b < R) : slope a b R < 0 := by
  rw [slope_eq_neg_mul_growth]
  have hg : 0 < growth a b R :=
    (growth_pos_iff ha).mpr hc
  have hcpos := critRadius_pos ha hb
  have h := Rat.mul_pos (show (0 : Rat) < R by grind) hg
  grind

theorem freeEnergy_pos_of_lt_zeroRadius {a b R : Rat}
    (ha : 0 < a) (hR : 0 < R)
    (hz : R < zeroRadius a b) :
    0 < freeEnergy a b R := by
  rw [freeEnergy_factor]
  have hsq : 0 < R * R := Rat.mul_pos hR hR
  have hterm : 0 < b - a * R := by
    simp [zeroRadius] at hz
    rw [Rat.lt_div_iff ha] at hz
    grind
  exact Rat.mul_pos hsq hterm

theorem freeEnergy_neg_of_gt_zeroRadius {a b R : Rat}
    (ha : 0 < a) (hb : 0 < b)
    (hz : zeroRadius a b < R) :
    freeEnergy a b R < 0 := by
  rw [freeEnergy_factor]
  have hzpos := zeroRadius_pos ha hb
  have hsq : 0 < R * R :=
    Rat.mul_pos (by grind) (by grind)
  have hterm : b - a * R < 0 := by
    simp [zeroRadius] at hz
    rw [Rat.div_lt_iff ha] at hz
    grind
  exact mul_neg_of_pos_of_neg hsq hterm

theorem freeEnergy_eq_zero_iff {a b R : Rat}
    (ha : 0 < a) (hR : R ≠ 0) :
    freeEnergy a b R = 0 ↔ R = zeroRadius a b := by
  constructor
  · intro h
    rw [freeEnergy_factor] at h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 =>
      cases Rat.mul_eq_zero.mp h1 with
      | inl h2 => exact absurd h2 hR
      | inr h2 => exact absurd h2 hR
    | inr h1 =>
      have h2 : a * R = b := by grind
      simp only [zeroRadius]
      grind
  · intro h
    rw [h]
    exact freeEnergy_zeroRadius (by grind : a ≠ 0)

theorem freeEnergy_zero_radius (a b : Rat) :
    freeEnergy a b 0 = 0 := by
  rw [freeEnergy_factor]; grind

theorem growth_strictMono {a b x y : Rat}
    (ha : 0 < a) (hxy : x < y) :
    growth a b x < growth a b y := by
  simp [growth]
  have h := Rat.mul_lt_mul_of_pos_left hxy
    (show (0 : Rat) < 3 * a by grind)
  grind

theorem growth_sub_growth (a b x y : Rat) :
    growth a b y - growth a b x = 3 * a * (y - x) := by
  simp [growth]; grind

/-! ## Main declarations 1-3 -/

/-- Main 1: the known nucleation relation and what
falls out of it with no added numbers. -/
theorem known_nucleation_relations
    {a b R : Rat} (ha : 0 < a) (hb : 0 < b) :
      freeEnergy a b R = R * R * (b - a * R)
      ∧ slope a b R = -R * growth a b R
      ∧ growth a b (critRadius a b) = 0
      ∧ slope a b (critRadius a b) = 0
      ∧ freeEnergy a b (zeroRadius a b) = 0
      ∧ 0 < critRadius a b
      ∧ critRadius a b < zeroRadius a b
      ∧ 3 * critRadius a b = 2 * zeroRadius a b
      ∧ barrier a b = 4 * (b * b * b) / (27 * (a * a))
      ∧ 0 < barrier a b := by
  exact ⟨freeEnergy_factor a b R,
    slope_eq_neg_mul_growth a b R,
    growth_critRadius (by grind),
    slope_critRadius (by grind),
    freeEnergy_zeroRadius (by grind),
    critRadius_pos ha hb,
    critRadius_lt_zeroRadius ha hb,
    three_mul_critRadius (by grind),
    barrier_formula (by grind),
    barrier_pos ha hb⟩

/-- Main 2: the barrier is the maximum free energy on
nonnegative radius, attained exactly at the critical
radius, by the exact factorization. -/
theorem barrier_is_maximum_on_nonneg_radius
    {a b R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 ≤ R) :
      barrier a b - freeEnergy a b R
        = a * ((R - critRadius a b)
            * (R - critRadius a b))
          * (R + critRadius a b / 2)
      ∧ freeEnergy a b R ≤ barrier a b
      ∧ (freeEnergy a b R = barrier a b
          ↔ R = critRadius a b)
      ∧ (R ≠ critRadius a b
          → freeEnergy a b R < barrier a b) := by
  exact ⟨barrier_sub_freeEnergy (by grind) R,
    freeEnergy_le_barrier ha hb hR,
    freeEnergy_eq_barrier_iff ha hb hR,
    fun hne =>
      freeEnergy_lt_barrier_of_ne ha hb hR hne⟩

/-- Main 3: exact sign regimes. Subcritical bubbles
face a positive slope and negative growth driver;
supercritical the reverse; free energy is positive
below the zero radius and negative above it. -/
theorem radius_sign_regimes
    {a b R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) :
      (growth a b R < 0 ↔ R < critRadius a b)
      ∧ (growth a b R = 0 ↔ R = critRadius a b)
      ∧ (0 < growth a b R ↔ critRadius a b < R)
      ∧ (R < critRadius a b → 0 < slope a b R)
      ∧ (critRadius a b < R → slope a b R < 0)
      ∧ (R < zeroRadius a b → 0 < freeEnergy a b R)
      ∧ (zeroRadius a b < R → freeEnergy a b R < 0)
      ∧ (freeEnergy a b R = 0 ↔ R = zeroRadius a b) := by
  exact ⟨growth_neg_iff ha,
    growth_eq_zero_iff ha,
    growth_pos_iff ha,
    fun hc => slope_pos_of_subcritical ha hR hc,
    fun hc => slope_neg_of_supercritical ha hb hc,
    fun hz => freeEnergy_pos_of_lt_zeroRadius ha hR hz,
    fun hz => freeEnergy_neg_of_gt_zeroRadius ha hb hz,
    freeEnergy_eq_zero_iff ha (by grind)⟩

/-! ## Further exact values -/

theorem freeEnergy_critRadius (a b : Rat) :
    freeEnergy a b (critRadius a b) = barrier a b :=
  rfl

theorem growth_zeroRadius {a b : Rat} (ha : a ≠ 0) :
    growth a b (zeroRadius a b) = b := by
  simp [growth, zeroRadius]; grind

theorem slope_zeroRadius {a b : Rat} (ha : a ≠ 0) :
    slope a b (zeroRadius a b) = -(b * b) / a := by
  simp [slope, zeroRadius]; grind

theorem slope_eq_zero_iff {a b R : Rat}
    (ha : 0 < a) (hR : R ≠ 0) :
    slope a b R = 0 ↔ R = critRadius a b := by
  rw [slope_eq_neg_mul_growth]
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 =>
      have hR0 : R = 0 := by grind
      exact absurd hR0 hR
    | inr h1 => exact (growth_eq_zero_iff ha).mp h1
  · intro h
    rw [h, growth_critRadius (a := a) (b := b) (by grind)]
    grind

theorem freeEnergy_strictMono_below_crit
    {a b x y : Rat} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ critRadius a b) :
    freeEnergy a b x < freeEnergy a b y := by
  have hcpos := critRadius_pos ha hb
  have hdiff : freeEnergy a b y - freeEnergy a b x
      = (y - x)
        * (b * (x + y)
          - a * (x * x + x * y + y * y)) := by
    simp [freeEnergy]; grind
  have hterm : 0 < b * (x + y)
      - a * (x * x + x * y + y * y) := by
    have h1 : x * x ≤ critRadius a b * x := by
      have h := Rat.mul_le_mul_of_nonneg_right
        (show x ≤ critRadius a b by grind) hx
      grind
    have h2 : y * y ≤ critRadius a b * y := by
      have h := Rat.mul_le_mul_of_nonneg_right hy
        (by grind : (0 : Rat) ≤ y)
      grind
    have h3 : x * y
        ≤ critRadius a b * (x + y) / 2 := by
      have hsq := sq_nonneg (x - y)
      have h4 : x * y ≤ (x * x + y * y) / 2 := by grind
      grind
    have hsum_strict : x * x + x * y + y * y
        < critRadius a b * (x + y)
          + critRadius a b * (x + y) / 2 := by
      by_cases hx0 : x = 0
      · rw [hx0]
        have hypos : 0 < y := by grind
        have h2s : y * y < critRadius a b * y
            + critRadius a b * y / 2 := by
          have hle : y * y ≤ critRadius a b * y := h2
          have hpos : 0 < critRadius a b * y / 2 := by
            have hmul := Rat.mul_pos hcpos hypos
            grind
          grind
        grind
      · have hxpos : 0 < x := by grind
        have h1s : x * x < critRadius a b * x := by
          have h := Rat.mul_lt_mul_of_pos_right
            (show x < critRadius a b by grind) hxpos
          grind
        grind
    have hmul := Rat.mul_lt_mul_of_pos_left
      hsum_strict ha
    have heq : a * (critRadius a b * (x + y)
          + critRadius a b * (x + y) / 2)
        = b * (x + y) := by
      have h5 : a * critRadius a b = 2 * b / 3 := by
        simp [critRadius]; grind
      grind
    grind
  have hprod : 0 < (y - x)
      * (b * (x + y)
        - a * (x * x + x * y + y * y)) :=
    Rat.mul_pos (by grind) hterm
  grind

theorem freeEnergy_strictAnti_above_crit
    {a b x y : Rat} (ha : 0 < a) (hb : 0 < b)
    (hx : critRadius a b ≤ x) (hxy : x < y) :
    freeEnergy a b y < freeEnergy a b x := by
  have hcpos := critRadius_pos ha hb
  have hdiff : freeEnergy a b x - freeEnergy a b y
      = (y - x)
        * (a * (x * x + x * y + y * y)
          - b * (x + y)) := by
    simp [freeEnergy]; grind
  have hterm : 0 < a * (x * x + x * y + y * y)
      - b * (x + y) := by
    have hxpos : 0 < x := by grind
    have h1 : critRadius a b * x ≤ x * x := by
      have h := Rat.mul_le_mul_of_nonneg_right hx
        (by grind : (0 : Rat) ≤ x)
      grind
    have h2 : critRadius a b * y < y * y := by
      have hlt : critRadius a b < y := by grind
      have h := Rat.mul_lt_mul_of_pos_right hlt
        (by grind : (0 : Rat) < y)
      grind
    have h3 : critRadius a b * y ≤ x * y := by
      have h := Rat.mul_le_mul_of_nonneg_right hx
        (by grind : (0 : Rat) ≤ y)
      grind
    have hsum : critRadius a b * x
          + critRadius a b * y + critRadius a b * y
        < x * x + x * y + y * y := by grind
    have hmul := Rat.mul_lt_mul_of_pos_left hsum ha
    have heq : a * (critRadius a b * x
          + critRadius a b * y + critRadius a b * y)
        = b * (x + y) + b * (y - x) / 3 := by
      have h5 : a * critRadius a b = 2 * b / 3 := by
        simp [critRadius]; grind
      grind
    have hpos : 0 < b * (y - x) / 3 := by
      have hmul2 := Rat.mul_pos hb
        (show (0 : Rat) < y - x by grind)
      grind
    grind
  have hprod : 0 < (y - x)
      * (a * (x * x + x * y + y * y)
        - b * (x + y)) :=
    Rat.mul_pos (by grind) hterm
  grind
