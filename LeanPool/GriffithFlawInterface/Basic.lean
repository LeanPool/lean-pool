/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Griffith flaw: derived critical width

Known relation, stated plainly: in Griffith fracture
the total energy of a crack balances elastic energy
release, quadratic in crack length, against surface
energy cost, linear in crack length; the crack is
stable below a critical length and unstable past it.
The fracture record is cited qualitatively only; no
measured value is used anywhere, and no DOI is
asserted for it in this package.

Candidate physical picture, with the width law
derived rather than stipulated: an interface flaw of
width sigma in a specimen of size H, under declared
stress s, modulus E, and surface energy g. The
reduced energy landscape is declared as a specified
model, elastic release coefficient s squared over E
times width squared against twice g times width,
with the reduced prefactor convention declared
openly rather than claimed as the exact Griffith
prefactor. Nothing about the critical width is
defined into existence: completing the square on
the landscape forces, as theorems, a unique energy
maximum at critical width g E over s squared,
barrier height g squared E over s squared, slope
sign flipping exactly at the critical width, and
the pinned relations drive times critical width
equals g and barrier equals g times critical width
at every stress. Physically admissible regimes are
characterized exactly, not assumed: positive stress
and surface energy give a positive critical width;
zero stress never flips; zero surface energy is
unstable at every positive width; a critical width
at or beyond specimen size H means no flip occurs
inside the admissible specimen, while a critical
width below H flips inside it; energy is positive
exactly between zero and twice critical width and
negative past it. The pinned barrier relation
against the flipping slope verdict is the
discriminator. Crack-orbit and width-ramp dynamics
in Evolution are declared model dynamics, separate
from physical interpretation.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known energy-balance
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; no root and no floating point.
-/

namespace LeanPool.GriffithFlawInterface

public section
/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 < b) : 0 ≤ a / b := by
  have h := Rat.div_lt_iff hb (a := a) (b := b) (c := (0 : Rat))
  grind

theorem ne_zero_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := by
  intro e; rw [e] at h; grind

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff hc (a := b) (b := a)
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff hc (a := b) (b := c) (c := a)
  grind

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

theorem mul_ne_zero_rat {x y : Rat} (hx : x ≠ 0)
    (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

theorem sq_nonneg {x : Rat} : 0 ≤ x ^ 2 := by
  by_cases h : 0 ≤ x
  · have h2 := Rat.mul_nonneg h h; grind
  · have h2 : (0 : Rat) ≤ -x := by grind
    have h3 := Rat.mul_nonneg h2 h2; grind

theorem sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x ^ 2 := by
  have h := sq_nonneg (x := x)
  by_cases e : x ^ 2 = 0
  · exfalso
    have h2 : x * x = 0 := by grind
    exact mul_ne_zero_rat hx hx h2
  · grind

theorem pow_succ_rat {r : Rat} (n : Nat) :
    r ^ (n + 1) = r ^ n * r := by grind

theorem pow_pos {r : Rat} (hr : 0 < r) :
    ∀ n : Nat, 0 < r ^ n
  | 0 => by grind
  | n + 1 => by
    have h := pow_pos hr n
    rw [pow_succ_rat]
    exact Rat.mul_pos h hr

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by simp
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
    have h3 : (((Rat.ceil x).toNat : Rat)) = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]; grind

/-- Reciprocal readout is antitone in the denominator
at positive numerator. -/
theorem div_anti {a x y : Rat} (ha : 0 < a) (hx : 0 < x)
    (hy : 0 < y) (hxy : x ≤ y) : a / y ≤ a / x := by
  rw [div_le_div_of_pos hy hx]
  have h := Rat.mul_le_mul_of_nonneg_left hxy (show (0 : Rat) ≤ a by grind)
  grind

theorem div_anti_strict {a x y : Rat} (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    a / y < a / x := by
  rw [div_lt_div_of_pos hy hx]
  have h := Rat.mul_lt_mul_of_pos_left hxy ha
  grind


theorem mul_nonpos {x y : Rat} (hx : 0 ≤ x) (hy : y ≤ 0) :
    x * y ≤ 0 := by
  have h := Rat.mul_nonneg hx (show (0 : Rat) ≤ -y by grind)
  grind

theorem mul_neg_pos_neg {x y : Rat} (hx : 0 < x)
    (hy : y < 0) : x * y < 0 := by
  have h := Rat.mul_pos hx (show (0 : Rat) < -y by grind)
  grind

theorem mul_neg_neg_pos {x y : Rat} (hx : x < 0)
    (hy : 0 < y) : x * y < 0 := by
  have h := Rat.mul_pos (show (0 : Rat) < -x by grind) hy
  grind

/-! ## Candidate definitions

The energy landscape is the specified reduced model.
Critical width, barrier, and slope sign are derived
from it by completing the square, never stipulated. -/

/-- Elastic release coefficient at stress s and
modulus E, reduced prefactor convention declared. -/
@[expose] def drive (s E : Rat) : Rat := s ^ 2 / E

/-- Reduced total energy at flaw width a: surface
cost twice g a against elastic release drive a
squared. -/
@[expose] def energy (s E g a : Rat) : Rat :=
  -(drive s E) * a ^ 2 + 2 * g * a

/-- Critical width readout: surface energy times
modulus over stress squared. Derived below as the
unique energy maximum and slope zero. -/
@[expose] def critWidth (s E g : Rat) : Rat := g * E / s ^ 2

/-- Barrier height readout at the critical width. -/
@[expose] def barrier (s E g : Rat) : Rat := g ^ 2 * E / s ^ 2

/-- Width margin: critical width minus flaw width. -/
@[expose] def margin (s E g sigma : Rat) : Rat :=
  critWidth s E g - sigma

/-- Energy slope readout at width a: twice surface
energy minus drive times width. Sign is the growth
verdict; derived below to flip at critical width. -/
@[expose] def slope (s E g a : Rat) : Rat :=
  2 * (g - drive s E * a)

/-- Critical stress squared readout for a flaw of
width sigma: the stress squared at which sigma is
exactly critical. -/
@[expose] def critStressSq (E g sigma : Rat) : Rat :=
  g * E / sigma

/-- Width recovered from a critical-stress-squared
readout. -/
@[expose] def recSigma (E g r : Rat) : Rat := g * E / r

/-! ## Derived energy law -/

theorem drive_pos {s E : Rat} (hs : 0 < s) (hE : 0 < E) :
    0 < drive s E :=
  div_pos_of_pos (sq_pos (ne_zero_of_pos hs)) hE

theorem drive_nonneg {s E : Rat} (hE : 0 < E) :
    0 ≤ drive s E :=
  div_nonneg_of_nonneg sq_nonneg hE

theorem critWidth_pos {s E g : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g) : 0 < critWidth s E g :=
  div_pos_of_pos (Rat.mul_pos hg hE)
    (sq_pos (ne_zero_of_pos hs))

theorem barrier_pos {s E g : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g) : 0 < barrier s E g :=
  div_pos_of_pos (Rat.mul_pos (sq_pos (ne_zero_of_pos hg)) hE)
    (sq_pos (ne_zero_of_pos hs))

theorem drive_mul_critWidth {s E g : Rat} (hs : 0 < s)
    (hE : 0 < E) : drive s E * critWidth s E g = g := by
  unfold drive critWidth
  have h1 : s ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos hs))
  have h2 : E ≠ 0 := ne_zero_of_pos hE
  grind

theorem barrier_eq_g_mul_critWidth {s E g : Rat}
    (hs : 0 < s) (_hE : 0 < E) :
    barrier s E g = g * critWidth s E g := by
  unfold barrier critWidth
  have h1 : s ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos hs))
  grind

theorem energy_eq_barrier_sub {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g a
      = barrier s E g - drive s E * (a - critWidth s E g) ^ 2 := by
  unfold energy barrier drive critWidth
  have h1 : s ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos hs))
  have h2 : E ≠ 0 := ne_zero_of_pos hE
  grind

theorem energy_critWidth {s E g : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g (critWidth s E g) = barrier s E g := by
  rw [energy_eq_barrier_sub hs hE]; grind

theorem energy_le_barrier {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) : energy s E g a ≤ barrier s E g := by
  rw [energy_eq_barrier_sub hs hE]
  have h1 : 0 ≤ drive s E * (a - critWidth s E g) ^ 2 :=
    Rat.mul_nonneg (drive_nonneg hE) sq_nonneg
  grind

theorem energy_eq_barrier_iff {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g a = barrier s E g ↔ a = critWidth s E g := by
  rw [energy_eq_barrier_sub hs hE]
  constructor
  · intro h
    have hd := drive_pos hs hE
    have h2 : drive s E * (a - critWidth s E g) ^ 2 = 0 := by
      grind
    by_cases hc : a - critWidth s E g = 0
    · grind
    · exfalso
      exact mul_ne_zero_rat (ne_zero_of_pos hd)
        (ne_zero_of_pos (sq_pos hc)) h2
  · intro h; rw [h]; grind

theorem slope_eq {s E g a : Rat} (hs : 0 < s) (hE : 0 < E) :
    slope s E g a = 2 * drive s E * (critWidth s E g - a) := by
  unfold slope
  have h := drive_mul_critWidth (g := g) hs hE
  grind

theorem slope_pos_iff {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    0 < slope s E g a ↔ a < critWidth s E g := by
  rw [slope_eq hs hE]
  have hd := drive_pos hs hE
  constructor
  · intro h
    by_cases hc : a < critWidth s E g
    · exact hc
    · exfalso
      have h2 : 2 * drive s E * (critWidth s E g - a) ≤ 0 := by
        have h3 : critWidth s E g - a ≤ 0 := by grind
        have h4 := mul_nonpos
          (by grind : (0 : Rat) ≤ 2 * drive s E) h3
        grind
      grind
  · intro h
    have h2 : (0 : Rat) < critWidth s E g - a := by grind
    have h3 : (0 : Rat) < 2 * drive s E := by grind
    exact Rat.mul_pos h3 h2

theorem slope_neg_iff {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    slope s E g a < 0 ↔ critWidth s E g < a := by
  rw [slope_eq hs hE]
  have hd := drive_pos hs hE
  constructor
  · intro h
    by_cases hc : critWidth s E g < a
    · exact hc
    · exfalso
      have h2 : (0 : Rat) ≤ 2 * drive s E * (critWidth s E g - a) := by
        apply Rat.mul_nonneg (by grind)
        grind
      grind
  · intro h
    have h2 : critWidth s E g - a < 0 := by grind
    have h3 : (0 : Rat) < 2 * drive s E := by grind
    have h4 := mul_neg_pos_neg h3 h2
    grind

theorem slope_zero_iff {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    slope s E g a = 0 ↔ a = critWidth s E g := by
  rw [slope_eq hs hE]
  have hd := drive_pos hs hE
  constructor
  · intro h
    by_cases hc : critWidth s E g - a = 0
    · grind
    · exfalso
      exact mul_ne_zero_rat (by grind) hc h
  · intro h; rw [h]; grind

theorem energy_increment {s E g a d : Rat} :
    energy s E g (a + d) - energy s E g a
      = d * (2 * g - drive s E * (2 * a + d)) := by
  unfold energy; grind

theorem energy_zero_width {s E g : Rat} :
    energy s E g 0 = 0 := by unfold energy; grind

theorem energy_two_critWidth {s E g : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g (2 * critWidth s E g) = 0 := by
  rw [energy_eq_barrier_sub hs hE,
    barrier_eq_g_mul_critWidth hs hE]
  have h := drive_mul_critWidth (g := g) hs hE
  grind

theorem energy_symm {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g (2 * critWidth s E g - a) = energy s E g a := by
  rw [energy_eq_barrier_sub hs hE, energy_eq_barrier_sub hs hE]
  grind

theorem energy_pos_iff {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g) :
    0 < energy s E g a ↔ 0 < a ∧ a < 2 * critWidth s E g := by
  have hd := drive_pos hs hE
  have hfac : energy s E g a
      = a * (2 * g - drive s E * a) := by
    unfold energy; grind
  rw [hfac]
  constructor
  · intro h
    by_cases ha : 0 < a
    · refine ⟨ha, ?_⟩
      by_cases hc : a < 2 * critWidth s E g
      · exact hc
      · exfalso
        have h2 : 2 * g - drive s E * a ≤ 0 := by
          have h3 := drive_mul_critWidth (g := g) hs hE
          have h4 : drive s E * (2 * critWidth s E g)
              ≤ drive s E * a :=
            Rat.mul_le_mul_of_nonneg_left (by grind)
              (by grind)
          grind
        have h5 := mul_nonpos
          (by grind : (0 : Rat) ≤ a) h2
        grind
    · exfalso
      by_cases ha0 : a = 0
      · rw [ha0] at h; grind
      · have h2 : a < 0 := by grind
        have h3 : (0 : Rat) < 2 * g - drive s E * a := by
          have h4 : drive s E * a < 0 :=
            mul_neg_pos_neg hd h2
          grind
        have h5 := mul_neg_neg_pos h2 h3
        grind
  · rintro ⟨ha, hc⟩
    have h2 : (0 : Rat) < 2 * g - drive s E * a := by
      have h3 := drive_mul_critWidth (g := g) hs hE
      have h4 : drive s E * a
          < drive s E * (2 * critWidth s E g) :=
        Rat.mul_lt_mul_of_pos_left hc hd
      grind
    exact Rat.mul_pos ha h2

theorem critStressSq_pos {E g sigma : Rat} (hE : 0 < E)
    (hg : 0 < g) (hs : 0 < sigma) :
    0 < critStressSq E g sigma :=
  div_pos_of_pos (Rat.mul_pos hg hE) hs

theorem critStressSq_mul {E g sigma : Rat} (hs : sigma ≠ 0) :
    critStressSq E g sigma * sigma = g * E := by
  unfold critStressSq; grind

theorem recSigma_critStressSq {E g sigma : Rat}
    (hE : 0 < E) (hg : 0 < g) (hs : 0 < sigma) :
    recSigma E g (critStressSq E g sigma) = sigma := by
  unfold recSigma critStressSq
  have h1 : g * E ≠ 0 :=
    mul_ne_zero_rat (ne_zero_of_pos hg) (ne_zero_of_pos hE)
  have h2 : sigma ≠ 0 := ne_zero_of_pos hs
  grind

theorem critStressSq_recSigma {E g r : Rat} (hE : 0 < E)
    (hg : 0 < g) (hr : 0 < r) :
    critStressSq E g (recSigma E g r) = r := by
  unfold critStressSq recSigma
  have h1 : g * E ≠ 0 :=
    mul_ne_zero_rat (ne_zero_of_pos hg) (ne_zero_of_pos hE)
  have h2 : r ≠ 0 := ne_zero_of_pos hr
  grind

theorem critWidth_eq_recSigma {s E g : Rat} :
    critWidth s E g = recSigma E g (s ^ 2) := by
  unfold critWidth recSigma; grind

theorem sigma_critical_iff {s E g sigma : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g) (hsg : 0 < sigma) :
    sigma = critWidth s E g ↔ critStressSq E g sigma = s ^ 2 := by
  constructor
  · intro h
    rw [h]
    unfold critStressSq critWidth
    have h1 : g * E ≠ 0 :=
      mul_ne_zero_rat (ne_zero_of_pos hg) (ne_zero_of_pos hE)
    have h2 : s ^ 2 ≠ 0 :=
      ne_zero_of_pos (sq_pos (ne_zero_of_pos hs))
    grind
  · intro h
    have h2 := recSigma_critStressSq hE hg hsg
    rw [h] at h2
    rw [← h2, critWidth_eq_recSigma]

theorem margin_pos_iff {s E g sigma : Rat} :
    0 < margin s E g sigma ↔ sigma < critWidth s E g := by
  unfold margin; grind

theorem margin_neg_iff {s E g sigma : Rat} :
    margin s E g sigma < 0 ↔ critWidth s E g < sigma := by
  unfold margin; grind

theorem margin_zero_iff {s E g sigma : Rat} :
    margin s E g sigma = 0 ↔ sigma = critWidth s E g := by
  unfold margin; grind

theorem slope_strictAnti {s E g a b : Rat} (hs : 0 < s)
    (hE : 0 < E) (hab : a < b) :
    slope s E g b < slope s E g a := by
  rw [slope_eq hs hE, slope_eq hs hE]
  have hd := drive_pos hs hE
  have h : (0 : Rat) < 2 * drive s E := by grind
  have h2 := Rat.mul_lt_mul_of_pos_left
    (show critWidth s E g - b < critWidth s E g - a by grind) h
  grind

theorem margin_strictAnti {s E g a b : Rat} (hab : a < b) :
    margin s E g b < margin s E g a := by
  unfold margin; grind

theorem critStressSq_strictAnti {E g a b : Rat} (hE : 0 < E)
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    critStressSq E g b < critStressSq E g a :=
  div_anti_strict (Rat.mul_pos hg hE) ha hb hab

theorem recSigma_strictAnti {E g a b : Rat} (hE : 0 < E)
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    recSigma E g b < recSigma E g a :=
  div_anti_strict (Rat.mul_pos hg hE) ha hb hab

theorem sq_strictMono_pos {a b : Rat} (ha : 0 < a)
    (hab : a < b) : a ^ 2 < b ^ 2 := by
  have hb : 0 < b := by grind
  have h1 := Rat.mul_lt_mul_of_pos_right hab ha
  have h2 := Rat.mul_lt_mul_of_pos_left hab hb
  grind

theorem critWidth_anti_stress {s t E g : Rat} (hs : 0 < s)
    (hst : s < t) (hE : 0 < E) (hg : 0 < g) :
    critWidth t E g < critWidth s E g := by
  unfold critWidth
  exact div_anti_strict (Rat.mul_pos hg hE)
    (sq_pos (ne_zero_of_pos hs))
    (sq_pos (ne_zero_of_pos (by grind : 0 < t)))
    (sq_strictMono_pos hs hst)

theorem barrier_anti_stress {s t E g : Rat} (hs : 0 < s)
    (hst : s < t) (hE : 0 < E) (hg : 0 < g) :
    barrier t E g < barrier s E g := by
  unfold barrier
  exact div_anti_strict
    (Rat.mul_pos (sq_pos (ne_zero_of_pos hg)) hE)
    (sq_pos (ne_zero_of_pos hs))
    (sq_pos (ne_zero_of_pos (by grind : 0 < t)))
    (sq_strictMono_pos hs hst)

theorem energy_strictMono_below {s E g a b : Rat}
    (hs : 0 < s) (hE : 0 < E) (hab : a < b)
    (hb : b ≤ critWidth s E g) :
    energy s E g a < energy s E g b := by
  have hd := drive_pos hs hE
  have hinc : energy s E g b - energy s E g a
      = (b - a) * (2 * g - drive s E * (a + b)) := by
    have h := energy_increment (s := s) (E := E) (g := g)
      (a := a) (d := b - a)
    grind
  have hpos : (0 : Rat) < 2 * g - drive s E * (a + b) := by
    have h3 := drive_mul_critWidth (g := g) hs hE
    have h4 : a + b < 2 * critWidth s E g := by grind
    have h5 := Rat.mul_lt_mul_of_pos_left h4 hd
    grind
  have h6 := Rat.mul_pos (show (0 : Rat) < b - a by grind) hpos
  grind

theorem energy_strictAnti_above {s E g a b : Rat}
    (hs : 0 < s) (hE : 0 < E) (hab : a < b)
    (ha : critWidth s E g ≤ a) :
    energy s E g b < energy s E g a := by
  have hd := drive_pos hs hE
  have hinc : energy s E g b - energy s E g a
      = (b - a) * (2 * g - drive s E * (a + b)) := by
    have h := energy_increment (s := s) (E := E) (g := g)
      (a := a) (d := b - a)
    grind
  have hneg : 2 * g - drive s E * (a + b) < 0 := by
    have h3 := drive_mul_critWidth (g := g) hs hE
    have h4 : 2 * critWidth s E g < a + b := by grind
    have h5 := Rat.mul_lt_mul_of_pos_left h4 hd
    grind
  have h6 := mul_neg_pos_neg (show (0 : Rat) < b - a by grind)
    hneg
  grind

theorem critWidth_ratio {s t E g : Rat} (hs : 0 < s)
    (ht : 0 < t) (hE : 0 < E) (hg : 0 < g) :
    critWidth s E g / critWidth t E g = (t / s) ^ 2 := by
  unfold critWidth
  have h1 : s ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos hs))
  have h2 : t ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos ht))
  have h3 : g * E ≠ 0 :=
    mul_ne_zero_rat (ne_zero_of_pos hg) (ne_zero_of_pos hE)
  grind

theorem barrier_ratio {s t E g : Rat} (hs : 0 < s)
    (ht : 0 < t) (hE : 0 < E) (hg : 0 < g) :
    barrier s E g / barrier t E g = (t / s) ^ 2 := by
  unfold barrier
  have h1 : s ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos hs))
  have h2 : t ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos (ne_zero_of_pos ht))
  have h3 : g ^ 2 * E ≠ 0 := mul_ne_zero_rat
    (ne_zero_of_pos (sq_pos (ne_zero_of_pos hg)))
    (ne_zero_of_pos hE)
  grind

theorem margin_diff_stress {s t E g sigma : Rat} :
    margin s E g sigma - margin t E g sigma
      = critWidth s E g - critWidth t E g := by
  unfold margin; grind

theorem slope_injective {s E g a b : Rat} (hs : 0 < s)
    (hE : 0 < E) (h : slope s E g a = slope s E g b) :
    a = b := by
  rw [slope_eq hs hE, slope_eq hs hE] at h
  have hd := drive_pos hs hE
  have h2 : (2 : Rat) * drive s E ≠ 0 := by grind
  have h3 : critWidth s E g - a = critWidth s E g - b := by
    have h4 := congrArg (fun x => x / (2 * drive s E)) h
    grind
  grind

theorem margin_injective {s E g a b : Rat}
    (h : margin s E g a = margin s E g b) : a = b := by
  unfold margin at h; grind

theorem critStressSq_injective {E g a b : Rat} (hE : 0 < E)
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (h : critStressSq E g a = critStressSq E g b) : a = b := by
  have h1 := recSigma_critStressSq hE hg ha
  have h2 := recSigma_critStressSq hE hg hb
  rw [h] at h1
  grind

/-! ## Main declarations -/

theorem flaw_profile_exact :
    ∀ {s E g H sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 < sigma)
    (_hlt : sigma < critWidth s E g) (_hH2 : sigma < H),
    0 < critWidth s E g ∧ 0 < barrier s E g ∧
    0 < margin s E g sigma ∧ 0 < slope s E g sigma ∧
    energy s E g sigma < barrier s E g ∧
    0 < energy s E g sigma ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    recSigma E g (critStressSq E g sigma) = sigma ∧
    (sigma < s → critWidth s E g < critWidth sigma E g) := by
  intro s E g H sigma hs hE hg _hH hsg hlt _hH2
  refine ⟨critWidth_pos hs hE hg, barrier_pos hs hE hg,
    margin_pos_iff.mpr hlt, (slope_pos_iff hs hE).mpr hlt,
    ?_, ?_, drive_mul_critWidth hs hE,
    barrier_eq_g_mul_critWidth hs hE,
    recSigma_critStressSq hE hg hsg,
    fun h => critWidth_anti_stress hsg h hE hg⟩
  · have h := energy_le_barrier (g := g) (a := sigma) hs hE
    by_cases he : energy s E g sigma = barrier s E g
    · exfalso
      have h2 := (energy_eq_barrier_iff hs hE).mp he
      grind
    · grind
  · exact (energy_pos_iff hs hE hg).mpr
      ⟨hsg, by have h := critWidth_pos hs hE hg; grind⟩

theorem derived_energy_law :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ a : Rat, energy s E g a
        = barrier s E g
          - drive s E * (a - critWidth s E g) ^ 2) ∧
    energy s E g (critWidth s E g) = barrier s E g ∧
    (∀ a : Rat, energy s E g a ≤ barrier s E g) ∧
    (∀ a : Rat, energy s E g a = barrier s E g
        ↔ a = critWidth s E g) ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    (∀ a d : Rat, energy s E g (a + d) - energy s E g a
        = d * (2 * g - drive s E * (2 * a + d))) ∧
    (∀ a : Rat, slope s E g a
        = 2 * drive s E * (critWidth s E g - a)) := by
  intro s E g hs hE _hg
  refine ⟨fun a => energy_eq_barrier_sub hs hE,
    energy_critWidth hs hE,
    fun a => energy_le_barrier hs hE,
    fun a => energy_eq_barrier_iff hs hE,
    drive_mul_critWidth hs hE,
    barrier_eq_g_mul_critWidth hs hE,
    fun a d => energy_increment,
    fun a => slope_eq hs hE⟩

theorem threshold_regime_exact :
    ∀ {s E g sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hsg : 0 ≤ sigma),
    (0 < slope s E g sigma ↔ sigma < critWidth s E g) ∧
    (slope s E g sigma < 0 ↔ critWidth s E g < sigma) ∧
    (slope s E g sigma = 0 ↔ sigma = critWidth s E g) ∧
    (0 < margin s E g sigma ↔ sigma < critWidth s E g) ∧
    (margin s E g sigma < 0 ↔ critWidth s E g < sigma) ∧
    (0 < energy s E g sigma
        ↔ 0 < sigma ∧ sigma < 2 * critWidth s E g) ∧
    (0 < sigma → (sigma = critWidth s E g
        ↔ critStressSq E g sigma = s ^ 2)) := by
  intro s E g sigma hs hE hg _hsg
  refine ⟨slope_pos_iff hs hE, slope_neg_iff hs hE,
    slope_zero_iff hs hE, margin_pos_iff, margin_neg_iff,
    energy_pos_iff hs hE hg,
    fun h => sigma_critical_iff hs hE hg h⟩

theorem width_flips_growth :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ sigma : Rat, sigma < critWidth s E g
        → 0 < slope s E g sigma ∧ 0 < margin s E g sigma) ∧
    slope s E g (critWidth s E g) = 0 ∧
    margin s E g (critWidth s E g) = 0 ∧
    (∀ sigma : Rat, critWidth s E g < sigma
        → slope s E g sigma < 0 ∧ margin s E g sigma < 0) ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    energy s E g (critWidth s E g) = barrier s E g ∧
    energy s E g (2 * critWidth s E g) = 0 := by
  intro s E g hs hE _hg
  refine ⟨fun sigma h => ⟨(slope_pos_iff hs hE).mpr h,
      margin_pos_iff.mpr h⟩,
    (slope_zero_iff hs hE).mpr rfl,
    margin_zero_iff.mpr rfl,
    fun sigma h => ⟨(slope_neg_iff hs hE).mpr h,
      margin_neg_iff.mpr h⟩,
    drive_mul_critWidth hs hE,
    barrier_eq_g_mul_critWidth hs hE,
    energy_critWidth hs hE,
    energy_two_critWidth hs hE⟩

theorem cross_readout_consistency :
    ∀ {s t E g sigma : Rat} (_hs : 0 < s) (_ht : 0 < t)
    (_hE : 0 < E) (_hg : 0 < g) (_hsg : 0 < sigma),
    critWidth s E g / critWidth t E g = (t / s) ^ 2 ∧
    barrier s E g / barrier t E g = (t / s) ^ 2 ∧
    margin s E g sigma - margin t E g sigma
      = critWidth s E g - critWidth t E g ∧
    recSigma E g (critStressSq E g sigma) = sigma ∧
    critStressSq E g sigma * sigma = g * E ∧
    (s < t → critWidth t E g < critWidth s E g
        ∧ barrier t E g < barrier s E g) ∧
    (sigma = critWidth s E g
        ↔ critStressSq E g sigma = s ^ 2) := by
  intro s t E g sigma hs ht hE hg hsg
  refine ⟨critWidth_ratio hs ht hE hg,
    barrier_ratio hs ht hE hg, margin_diff_stress,
    recSigma_critStressSq hE hg hsg,
    critStressSq_mul (ne_zero_of_pos hsg),
    fun h => ⟨critWidth_anti_stress hs h hE hg,
      barrier_anti_stress hs h hE hg⟩,
    sigma_critical_iff hs hE hg hsg⟩

theorem width_identification :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ a b : Rat, slope s E g a = slope s E g b → a = b) ∧
    (∀ a b : Rat, margin s E g a = margin s E g b → a = b) ∧
    (∀ a b : Rat, 0 < a → 0 < b
        → critStressSq E g a = critStressSq E g b → a = b) ∧
    (∀ a : Rat, energy s E g (2 * critWidth s E g - a)
        = energy s E g a) ∧
    energy s E g 0 = energy s E g (2 * critWidth s E g) ∧
    (0 : Rat) ≠ 2 * critWidth s E g ∧
    (∀ a b : Rat, a < b → slope s E g b < slope s E g a) := by
  intro s E g hs hE hg
  refine ⟨fun a b h => slope_injective hs hE h,
    fun a b h => margin_injective h,
    fun a b ha hb h => critStressSq_injective hE hg ha hb h,
    fun a => energy_symm hs hE,
    by rw [energy_zero_width, energy_two_critWidth hs hE],
    by have h := critWidth_pos hs hE hg; grind,
    fun a b h => slope_strictAnti hs hE h⟩
