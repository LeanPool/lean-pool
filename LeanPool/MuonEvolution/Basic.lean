/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Muon kappa evolution: the specified dynamics

Candidate model only. Claims only what Lean proves.

MuonAnomaly formalized the static readout
`shift kappa eps = kappa * 6931 * eps` (units `10^-11`)
for a single, frozen coupling. It had no state, no step,
and no history, so it could not say what an evolving
coupling attains, how fast two histories forget their
difference, or what a time series of readouts would
falsify. This project supplies exactly that layer: a
specified discrete dynamics for the coupling itself.

The specified dynamics is affine relaxation. A state is
one exact rational coupling `kappa`. One step moves it a
declared fraction of the way toward a declared target:

`step p kappa = p.q * kappa + (1 - p.q) * p.target`,

where `p.q` is the declared retention factor (the
fraction of the deviation from target that survives one
step), `p.target` is the declared target coupling, and
`p.eps` is the declared fractional density amplitude in
the readout. Iterating gives `evolve p kappa t`, and the
readout at step `t` is
`shiftAt p kappa t = evolve p kappa t * 6931 * p.eps`.

Every parameter is a declared input, not a derived
constant. In the background paper `kappa ~ 1` is an
underived order-of-magnitude estimate tagged [OPEN], and
nothing here derives `kappa`, the retention factor, the
target, or the amplitude. The theorems say what the
specified evolution forces *given* those inputs: closed
form, attainment of the declared residual `38`, sharp
thresholds, and falsification criteria for readout
histories. If a measured history violates one, it kills
this specified dynamics or one of its declared inputs;
there is no fitted parameter left to adjust, because the
inputs are named in every statement that uses them.

Provenance and licenses, kept separate. This Lean source
is original work by Joe Bolle and Kai, released under
Apache-2.0. Background: Joe Bolle, muon `g-2` paper,
Zenodo DOI 10.5281/zenodo.24525372 (CC BY 4.0), and the
main paper, Zenodo DOI 10.5281/zenodo.24525538
(CC BY 4.0); both are background records, distinct from
this Apache-2.0 code. The C19 lattice foundation is
Greg D. Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor, no C19
code is imported or copied, no C19 result is used, and
no derivation of `kappa`, of the retention factor, or of
this relaxation from C19 dynamics is claimed. Sector
selection and any `kappa` extracted from it remain open.
-/

namespace LeanPool.MuonEvolution

public section

/-! ## Rational helpers

Lean core has no `Rat` absolute-value lemmas in the form
needed here, and no Mathlib is used, so the small toolkit
below is proved from core `Rat` order facts. -/

/-- Absolute value on `Rat`. -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- On nonnegative input, `absRat` is the identity. -/
theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

/-- On negative input, `absRat` negates. -/
theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

/-- Absolute values are nonnegative. -/
theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

/-- Every rational is at most its absolute value. -/
theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

/-- The negation of every rational is at most its
absolute value. -/
theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

/-- Absolute value ignores sign. -/
theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

/-- Absolute value vanishes exactly at zero. -/
theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> grind

/-- Absolute value of a nonzero rational is positive. -/
theorem absRat_pos_of_ne {x : Rat} (h : x ≠ 0) :
    0 < absRat x := by
  have h1 := absRat_nonneg x
  have h2 : absRat x ≠ 0 := by
    intro hz; exact h (absRat_eq_zero_iff.mp hz)
  grind

/-- Triangle inequality for `absRat`. -/
theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  unfold absRat
  split <;> split <;> split <;> grind

/-- Triangle inequality in difference form. -/
theorem absRat_sub_le (x y : Rat) :
    absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_add_le x (-y)
  rw [absRat_neg] at h
  grind

/-- Reverse triangle inequality, used to lower-bound a
difference of readouts. -/
theorem absRat_sub_absRat_le (x y : Rat) :
    absRat x - absRat y ≤ absRat (x - y) := by
  have h := absRat_add_le (x - y) y
  grind

/-- Absolute value of a product is the product of the
absolute values. This is what turns deviation decay into
readout-deviation decay. -/
theorem absRat_mul (x y : Rat) :
    absRat (x * y) = absRat x * absRat y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [absRat]
  by_cases hy0 : y = 0
  · subst hy0; simp [absRat]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absRat_of_nonneg hx, absRat_of_nonneg hy,
      absRat_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hxy : ¬ 0 ≤ x * y := by
      intro h
      have hpos := Rat.mul_pos (show 0 < x by grind)
        (show 0 < -y by grind)
      grind
    rw [absRat_of_nonneg hx, absRat_of_neg hy,
      absRat_of_neg hxy]
    grind
  · have hxy : ¬ 0 ≤ x * y := by
      intro h
      have hpos := Rat.mul_pos (show 0 < -x by grind)
        (show 0 < y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_nonneg hy,
      absRat_of_neg hxy]
    grind
  · have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
        (show (0 : Rat) ≤ -y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_neg hy,
      absRat_of_nonneg hxy]
    grind

/-- A bound by absolute value is a two-sided bound. -/
theorem absRat_le_iff {x b : Rat} :
    absRat x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold absRat; split <;> grind

/-- A strict bound by absolute value is a strict
two-sided bound. -/
theorem absRat_lt_iff {x b : Rat} :
    absRat x < b ↔ -b < x ∧ x < b := by
  unfold absRat; split <;> grind

/-- Products of nonnegative-box quantities are monotone
in both factors. -/
theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Cancelling a positive factor from an inequality. -/
theorem le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right (by grind) hc
    grind

/-- Cancelling a positive factor from a strict
inequality. -/
theorem lt_of_mul_lt_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * c ≤ a * c :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind

/-- A square, written as a product, is nonnegative. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

/-- A square of a nonzero rational is positive. -/
theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := by
    intro hz
    rcases (by grind : x = 0 ∨ x = 0) with h' | h' <;> grind
  grind

/-! ## Powers of the retention factor

The closed form of the evolution is a power of `q`, so
the needed power facts are proved once, by induction,
without Mathlib. -/

/-- Zeroth power. -/
theorem pow_zero_rat (q : Rat) : q ^ 0 = 1 := by grind

/-- Successor power, factor on the right. -/
theorem pow_succ_rat (q : Rat) (t : Nat) :
    q ^ (t + 1) = q ^ t * q := by grind

/-- Successor power, factor on the left. -/
theorem pow_succ_rat' (q : Rat) (t : Nat) :
    q ^ (t + 1) = q * q ^ t := by grind

/-- Powers add over added exponents. -/
theorem pow_add_rat (q : Rat) (s t : Nat) :
    q ^ (s + t) = q ^ s * q ^ t := by
  induction t with
  | zero => grind
  | succ n ih =>
    have e : s + (n + 1) = (s + n) + 1 := by grind
    rw [e, pow_succ_rat, ih, pow_succ_rat]
    grind

/-- A power of a nonnegative rational is nonnegative. -/
theorem pow_nonneg_rat {q : Rat} (h : 0 ≤ q) (t : Nat) :
    0 ≤ q ^ t := by
  induction t with
  | zero => grind
  | succ n ih =>
    rw [pow_succ_rat]
    exact Rat.mul_nonneg ih h

/-- A power of a positive rational is positive. -/
theorem pow_pos_rat {q : Rat} (h : 0 < q) (t : Nat) :
    0 < q ^ t := by
  induction t with
  | zero => grind
  | succ n ih =>
    rw [pow_succ_rat]
    exact Rat.mul_pos ih h

/-- A power of a nonzero rational is nonzero. -/
theorem pow_ne_zero_rat {q : Rat} (h : q ≠ 0) (t : Nat) :
    q ^ t ≠ 0 := by
  induction t with
  | zero => grind
  | succ n ih =>
    rw [pow_succ_rat]
    intro hz
    rcases (by grind : q ^ n = 0 ∨ q = 0) with h' | h'
    · exact ih h'
    · exact h h'

/-- Powers are monotone in the base on nonnegative
bases. -/
theorem pow_le_pow_rat {a b : Rat} (ha : 0 ≤ a)
    (hab : a ≤ b) (t : Nat) : a ^ t ≤ b ^ t := by
  induction t with
  | zero => grind
  | succ n ih =>
    rw [pow_succ_rat, pow_succ_rat]
    exact mul_le_mul_nonneg ih hab (pow_nonneg_rat ha n) ha

/-- Powers of one. -/
theorem one_pow_rat (t : Nat) : (1 : Rat) ^ t = 1 := by
  induction t with
  | zero => grind
  | succ n ih => rw [pow_succ_rat, ih]; grind

/-- A retention factor in `[0, 1]` has all powers in
`[0, 1]`: deviation never grows. -/
theorem pow_le_one_rat {q : Rat} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (t : Nat) : q ^ t ≤ 1 := by
  have h := pow_le_pow_rat h0 h1 t
  have hone : (1 : Rat) ^ t = 1 := one_pow_rat t
  grind

/-- Powers of a retention factor in `[0, 1]` decrease
with time: later deviation is no larger. -/
theorem pow_antitone_rat {q : Rat} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    {s t : Nat} (hst : s ≤ t) : q ^ t ≤ q ^ s := by
  obtain ⟨d, hd⟩ : ∃ d, t = s + d := ⟨t - s, by grind⟩
  rw [hd, pow_add_rat]
  have hle := pow_le_one_rat h0 h1 d
  have hnn := pow_nonneg_rat h0 s
  have h := Rat.mul_le_mul_of_nonneg_left hle hnn
  grind

/-- Absolute value of a power. -/
theorem absRat_pow (q : Rat) (t : Nat) :
    absRat (q ^ t) = (absRat q) ^ t := by
  induction t with
  | zero => rw [pow_zero_rat, pow_zero_rat, absRat_of_nonneg (by grind)]
  | succ n ih => rw [pow_succ_rat, pow_succ_rat, absRat_mul, ih]

/-! ## Declared inputs (not derived)

All numbers below are declared inputs from the
background paper, in units of `10^-11` where applicable.
None is derived here; `kappa` in particular remains
underived, and the evolution parameters introduced below
are likewise declared, not extracted from any lattice
construction. -/

/-- Declared lattice-QCD HVP contribution, `6931`, in
units of `10^-11` (background paper Sec. 2.3). The
readout scale. Input, not derived. -/
@[expose] def hvp : Rat := 6931

/-- Declared dispersive HVP contribution, `6845`, in
units of `10^-11` (Sec. 2.3). Input, not derived. -/
@[expose] def hvpDispersive : Rat := 6845

/-- Declared residual between experiment and the lattice
prediction, `38`, in units of `10^-11` (Abstract,
Sec. 2.4). This is the attainment target of the evolved
readout. Input, not derived. -/
@[expose] def residual : Rat := 38

/-- Declared residual uncertainty, `63`, in units of
`10^-11`: the residual is `38(63)`. Input. -/
@[expose] def residualSigma : Rat := 63

/-- Declared method gap, `223`, in units of `10^-11`
(Abstract, Secs. 2.5, 5.6): a total-prediction shift,
not the difference of the rounded HVP values. Input. -/
@[expose] def methodGap : Rat := 223

/-- Lower end of the declared amplitude box: `2%`. -/
@[expose] def epsLo : Rat := 1 / 50

/-- Upper end of the declared amplitude box: `5%`. -/
@[expose] def epsHi : Rat := 1 / 20

/-- The HVP scale is positive. -/
theorem hvp_pos : 0 < hvp := by unfold hvp; grind

/-- The residual is positive. -/
theorem residual_pos : 0 < residual := by
  unfold residual; grind

/-- The method gap exceeds the residual. -/
theorem residual_lt_gap : residual < methodGap := by
  unfold residual methodGap; grind

/-- The amplitude box is nonempty and positive. -/
theorem eps_box_pos : 0 < epsLo ∧ epsLo ≤ epsHi := by
  unfold epsLo epsHi; grind

/-- Rounded HVP values differ by `86`, leaving `137` of
the declared `223` gap unaccounted at face value. Pure
arithmetic on declared inputs, stated so the gap is
never silently identified with the HVP difference. -/
theorem hvp_gap_arithmetic :
    hvp - hvpDispersive = 86 ∧
    methodGap - (hvp - hvpDispersive) = 137 := by
  unfold hvp hvpDispersive methodGap; grind

/-! ## The specified dynamics -/

/-- Declared parameters of the kappa evolution:
retention factor `q` (fraction of the deviation from
target surviving one step), target coupling `target`,
and readout amplitude `eps`. All three are declared
inputs. In particular `target` is not a derived value of
`kappa`, and `q` is not extracted from any lattice
dynamics; both are hypotheses of the specified model,
named in every theorem that uses them. -/
structure Params where
  q : Rat
  target : Rat
  eps : Rat

/-- One relaxation step: keep the fraction `q` of the
current coupling and move the complementary fraction
toward the target. Equivalently, the deviation from
target is multiplied by `q`. -/
@[expose] def step (p : Params) (kappa : Rat) : Rat :=
  p.q * kappa + (1 - p.q) * p.target

/-- The evolved coupling after `t` steps from initial
coupling `kappa`, by recursion on `t`. This iterated
state, not a frozen coupling, is the object of the
project. -/
@[expose] def evolve (p : Params) (kappa : Rat) : Nat → Rat
  | 0 => kappa
  | t + 1 => step p (evolve p kappa t)

/-- The static readout of a coupling at amplitude `eps`:
`kappa * 6931 * eps`, units `10^-11`. This is the
MuonAnomaly readout, used here only as the observable
of an evolved state. -/
@[expose] def shiftOf (eps kappa : Rat) : Rat :=
  kappa * hvp * eps

/-- Readout of the evolved coupling at step `t`. -/
@[expose] def shiftAt (p : Params) (kappa : Rat) (t : Nat) :
    Rat :=
  shiftOf p.eps (evolve p kappa t)

/-- Readout of the target coupling: the value every
history relaxes toward, attained exactly only as the
theorems state. -/
@[expose] def targetShift (p : Params) : Rat :=
  shiftOf p.eps p.target

/-- Deviation of the evolved coupling from target. -/
@[expose] def deviationAt (p : Params) (kappa : Rat)
    (t : Nat) : Rat :=
  evolve p kappa t - p.target

/-- Deviation of the evolved readout from the target
readout. -/
@[expose] def shiftDeviationAt (p : Params) (kappa : Rat)
    (t : Nat) : Rat :=
  shiftAt p kappa t - targetShift p

/-- One driven step: retention `q` plus a constant
external deposit `G` per step. The driven variant is
what makes attainment by explicit construction possible
from an arbitrary initial coupling. -/
@[expose] def drivenStep (p : Params) (G kappa : Rat) : Rat :=
  p.q * kappa + G

/-- The driven evolved coupling after `t` steps. -/
@[expose] def drivenEvolve (p : Params) (G kappa : Rat) :
    Nat → Rat
  | 0 => kappa
  | t + 1 => drivenStep p G (drivenEvolve p G kappa t)

/-- Readout of the driven evolved coupling at step `t`. -/
@[expose] def drivenShiftAt (p : Params) (G kappa : Rat)
    (t : Nat) : Rat :=
  shiftOf p.eps (drivenEvolve p G kappa t)

/-- Geometric sum `1 + q + ... + q^(t-1)`, the total
weight of a constant per-step deposit after `t` steps. -/
@[expose] def geom (q : Rat) : Nat → Rat
  | 0 => 0
  | t + 1 => geom q t + q ^ t

/-- The coupling that attains readout `R` at amplitude
`eps`: `R / (6931 * eps)`. Meaningful when `eps ≠ 0`;
every theorem using it says so. This is a readout
inverse, not a derivation of `kappa`: it names the value
attainment would require. -/
@[expose] def kappaFor (eps R : Rat) : Rat :=
  R / (hvp * eps)

/-- The amplitude that attains readout `R` at coupling
`kappa`: `R / (6931 * kappa)`. The tradeoff partner of
`kappaFor`; the readout sees only the product. -/
@[expose] def epsFor (kappa R : Rat) : Rat :=
  R / (hvp * kappa)

/-! ## First unfolding facts -/

/-- Evolution at step zero is the initial coupling. -/
theorem evolve_zero (p : Params) (kappa : Rat) :
    evolve p kappa 0 = kappa := rfl

/-- Evolution at a successor step is one relaxation step
applied to the previous evolved coupling. -/
theorem evolve_succ (p : Params) (kappa : Rat) (t : Nat) :
    evolve p kappa (t + 1) = step p (evolve p kappa t) := rfl

/-- One step, unfolded. -/
theorem step_unfold (p : Params) (kappa : Rat) :
    step p kappa = p.q * kappa + (1 - p.q) * p.target := rfl

/-- One step in deviation form: the deviation from
target is multiplied by exactly `q`. This single identity
drives the whole development. -/
theorem step_sub_target (p : Params) (kappa : Rat) :
    step p kappa - p.target = p.q * (kappa - p.target) := by
  unfold step; grind

/-- The target is a fixed point of one step, for every
retention factor. -/
theorem step_target (p : Params) :
    step p p.target = p.target := by
  unfold step; grind

/-- Retention `1` freezes the coupling: no evolution. -/
theorem step_q_one {p : Params} (h : p.q = 1) (kappa : Rat) :
    step p kappa = kappa := by
  unfold step; rw [h]; grind

/-- Retention `0` jumps to the target in one step,
whatever the initial coupling was. -/
theorem step_q_zero {p : Params} (h : p.q = 0) (kappa : Rat) :
    step p kappa = p.target := by
  unfold step; rw [h]; grind

/-- Readout at step zero is the static readout of the
initial coupling. -/
theorem shiftAt_zero (p : Params) (kappa : Rat) :
    shiftAt p kappa 0 = shiftOf p.eps kappa := rfl

/-- The readout is linear in the coupling, with slope
`6931 * eps`. -/
theorem shiftOf_linear (eps a b : Rat) :
    shiftOf eps (a + b) = shiftOf eps a + shiftOf eps b := by
  unfold shiftOf; grind

/-- The readout of a difference is the difference of
readouts. -/
theorem shiftOf_sub (eps a b : Rat) :
    shiftOf eps (a - b) = shiftOf eps a - shiftOf eps b := by
  unfold shiftOf; grind

/-- The readout vanishes exactly when the coupling or
the amplitude vanishes; the HVP scale never does. -/
theorem shiftOf_eq_zero_iff {eps kappa : Rat} :
    shiftOf eps kappa = 0 ↔ kappa = 0 ∨ eps = 0 := by
  unfold shiftOf hvp
  constructor
  · intro h
    by_cases hk : kappa = 0
    · exact Or.inl hk
    · right
      by_cases he : eps = 0
      · exact he
      · exfalso
        have : kappa * 6931 * eps ≠ 0 := by
          intro hz
          rcases (by grind : kappa * 6931 = 0 ∨ eps = 0) with
            h' | h'
          · rcases (by grind : kappa = 0 ∨ (6931 : Rat) = 0)
              with h'' | h'' <;> grind
          · grind
        exact this h
  · rintro (rfl | rfl) <;> grind

/-- Sign of the readout at positive amplitude is the
sign of the coupling. -/
theorem shiftOf_pos_iff {eps kappa : Rat} (he : 0 < eps) :
    0 < shiftOf eps kappa ↔ 0 < kappa := by
  unfold shiftOf hvp
  constructor
  · intro h
    by_cases hk : 0 < kappa
    · exact hk
    · exfalso
      have h1 : kappa * 6931 ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right
          (show kappa ≤ 0 by grind) (show (0 : Rat) ≤ 6931 by grind)
        grind
      have h2 : kappa * 6931 * eps ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right h1
          (show (0 : Rat) ≤ eps by grind)
        grind
      grind
  · intro hk
    exact Rat.mul_pos (Rat.mul_pos hk (by grind)) he

/-- `kappaFor` really attains its readout, when the
amplitude is nonzero. -/
theorem shiftOf_kappaFor {eps R : Rat} (he : eps ≠ 0) :
    shiftOf eps (kappaFor eps R) = R := by
  unfold shiftOf kappaFor hvp
  have hne : (6931 : Rat) * eps ≠ 0 := by
    intro hz
    rcases (by grind : (6931 : Rat) = 0 ∨ eps = 0) with h | h
    · grind
    · exact he h
  grind

/-- `epsFor` really attains its readout, when the
coupling is nonzero. -/
theorem shiftOf_epsFor {kappa R : Rat} (hk : kappa ≠ 0) :
    shiftOf (epsFor kappa R) kappa = R := by
  unfold shiftOf epsFor hvp
  have hne : (6931 : Rat) * kappa ≠ 0 := by
    intro hz
    rcases (by grind : (6931 : Rat) = 0 ∨ kappa = 0) with h | h
    · grind
    · exact hk h
  grind

/-- Attainment of a readout pins the coupling exactly,
at nonzero amplitude: there is no second coupling with
the same readout. -/
theorem kappa_eq_kappaFor_of_shiftOf {eps kappa R : Rat}
    (he : eps ≠ 0) (h : shiftOf eps kappa = R) :
    kappa = kappaFor eps R := by
  unfold shiftOf kappaFor hvp at *
  have hne : (6931 : Rat) * eps ≠ 0 := by
    intro hz
    rcases (by grind : (6931 : Rat) = 0 ∨ eps = 0) with h' | h'
    · grind
    · exact he h'
  grind

/-- The geometric sum at zero steps is zero: no deposit
has landed yet. -/
theorem geom_zero (q : Rat) : geom q 0 = 0 := rfl

/-- The geometric sum at one step is one: the first
deposit lands undiscounted. -/
theorem geom_one (q : Rat) : geom q 1 = 1 := by
  show geom q 0 + q ^ 0 = 1
  rw [geom_zero, pow_zero_rat]; grind

/-- Successor form of the geometric sum. -/
theorem geom_succ (q : Rat) (t : Nat) :
    geom q (t + 1) = geom q t + q ^ t := rfl

/-- Closed form of the geometric sum away from `q = 1`:
`(1 - q) * geom q t = 1 - q ^ t`. Stated multiplied out
so it holds with no division. -/
theorem geom_mul_one_sub (q : Rat) (t : Nat) :
    (1 - q) * geom q t = 1 - q ^ t := by
  induction t with
  | zero => unfold geom; grind
  | succ n ih =>
    rw [geom_succ, pow_succ_rat]
    grind

/-- Step identity for the geometric sum:
`q * geom q t + 1 = geom q t + q ^ t`. This is the
recurrence a constant deposit actually satisfies; it
follows from the multiplied-out closed form and is what
makes the driven closed form an induction. -/
theorem geom_step_identity (q : Rat) (t : Nat) :
    q * geom q t + 1 = geom q t + q ^ t := by
  have h := geom_mul_one_sub q t
  grind

/-- At retention `1` the geometric sum counts steps:
each deposit lands at full weight forever. -/
theorem geom_one_retention (t : Nat) :
    geom 1 t = (t : Rat) := by
  induction t with
  | zero => unfold geom; grind
  | succ n ih =>
    rw [geom_succ, ih, one_pow_rat]
    grind

/-- The geometric sum of a nonnegative retention factor
is nonnegative. -/
theorem geom_nonneg {q : Rat} (h : 0 ≤ q) (t : Nat) :
    0 ≤ geom q t := by
  induction t with
  | zero => unfold geom; grind
  | succ n ih =>
    rw [geom_succ]
    have := pow_nonneg_rat h n
    grind

/-- The geometric sum grows with the number of steps at
nonnegative retention. -/
theorem geom_mono {q : Rat} (h : 0 ≤ q) {s t : Nat}
    (hst : s ≤ t) : geom q s ≤ geom q t := by
  obtain ⟨d, hd⟩ : ∃ d, t = s + d := ⟨t - s, by grind⟩
  subst hd
  induction d with
  | zero => grind
  | succ n ih =>
    have e : s + (n + 1) = (s + n) + 1 := by grind
    rw [e, geom_succ]
    have := pow_nonneg_rat h (s + n)
    grind

/-- Driven evolution at step zero. -/
theorem drivenEvolve_zero (p : Params) (G kappa : Rat) :
    drivenEvolve p G kappa 0 = kappa := rfl

/-- Driven evolution at a successor step. -/
theorem drivenEvolve_succ (p : Params) (G kappa : Rat)
    (t : Nat) :
    drivenEvolve p G kappa (t + 1) =
      drivenStep p G (drivenEvolve p G kappa t) := rfl

/-- The undriven step is the driven step with deposit
`(1 - q) * target`: relaxation is constant driving
toward the target, seen from the other side. -/
theorem step_eq_drivenStep (p : Params) (kappa : Rat) :
    step p kappa = drivenStep p ((1 - p.q) * p.target) kappa := by
  unfold step drivenStep; grind

end

end LeanPool.MuonEvolution
