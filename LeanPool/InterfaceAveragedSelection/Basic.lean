/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Interface-averaged selection: derived width law

Known relation, stated plainly: in discrete
replicator and selection dynamics the share ratio of
one type against a rival multiplies by the fitness
ratio each step, selection favors the type exactly
while its fitness exceeds the rival fitness, is
neutral at equality, and the exclusion direction
flips past equality. The replicator and selection
record is cited qualitatively only; no measured
value is used anywhere, and no DOI is asserted for
it in this package.

Candidate physical picture, with the width law
derived rather than stipulated: type one occupies
a bulk sector of measure H with fitness a and an
interface sector of measure sigma with declared
interface fitness c. Specified mixing dynamics in
Evolution drive the density to uniform over the
total measure H plus sigma, and the average fitness
at uniform density is then proved, as a theorem,
to be H times a plus sigma times c over H plus
sigma. That derived average is the effective
fitness against rival fitness b. Physically
admissible regimes are characterized exactly, not
assumed: in the flip regime c below b below a,
selection flips exactly past critical width
H times a minus b over b minus c; when c is at or
above b there is no flip ever; when a and c are at
or below b there is no win at any width. The
pinned fitness-ratio and balance-share relation
against the flipping selection direction is the
discriminator. The discrete mixing and replicator
dynamics are declared model dynamics, separate
from physical interpretation.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known selection
relation, the measure averaging, and the specified
dynamics. No values are assigned and no data is
invented. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root and no floating point.
-/

namespace LeanPool.InterfaceAveragedSelection

public section
/-! ## Rational helpers -/


theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem ne_zero_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := by
  intro e; rw [e] at h; grind

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := Rat.lt_div_iff hc

theorem div_lt_iff_of_pos {a b c : Rat} (hb : 0 < b) :
    a / b < c ↔ a < c * b := Rat.div_lt_iff hb

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff hc (a := b) (b := a)
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff hc (a := b) (b := c) (c := a)
  grind

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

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

theorem sq_pos_of_pos {x : Rat} (hx : 0 < x) : 0 < x ^ 2 := by
  have h := Rat.mul_pos hx hx
  grind

theorem sq_le_sq_of_nonneg {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h hx
  have h2 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0:Rat) ≤ y)
  grind

theorem sq_lt_sq_of_nonneg {x y : Rat} (hx : 0 ≤ x) (h : x < y) :
    x ^ 2 < y ^ 2 := by
  have hy : 0 < y := by grind
  have h1 := Rat.mul_lt_mul_of_pos_right h hy
  have h2 : x * x ≤ x * y := by
    apply Rat.mul_le_mul_of_nonneg_left _ hx
    grind
  grind


/-! ## Extra rational helpers -/

theorem mul_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := Rat.mul_le_mul_of_nonneg_left hb ha
  grind

theorem div_lt_div_same_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b / c ↔ a < b := by
  rw [div_lt_div_of_pos hc hc]
  constructor <;> intro h
  · apply Classical.byContradiction; intro hcon
    have h2 : b * c ≤ a * c :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind
  · exact Rat.mul_lt_mul_of_pos_right h hc

theorem div_le_div_same_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b / c ↔ a ≤ b := by
  rw [div_le_div_of_pos hc hc]
  constructor <;> intro h
  · apply Classical.byContradiction; intro hcon
    have h2 : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right (by grind) hc
    grind
  · exact Rat.mul_le_mul_of_nonneg_right h (by grind)

theorem sq_nonneg_rat (x : Rat) : 0 ≤ x ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h := mul_nonneg_of_nonneg hx hx
    grind
  · have h := mul_nonneg_of_nonneg (show (0:Rat) ≤ -x by grind)
      (show (0:Rat) ≤ -x by grind)
    grind

theorem div_nonneg_of_nonneg {x y : Rat} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ x / y := by
  by_cases hy0 : y = 0
  · rw [hy0]; grind
  · rw [le_div_iff_of_pos (show (0:Rat) < y by grind)]
    grind

/-! ## Candidate definitions

The effective fitness is defined as the average
fitness of the uniform-density state; its closed
form in the width is derived as a theorem below,
not stipulated. -/

/-- Average fitness of a two-sector state: bulk
measure H at density u and fitness a, interface
measure sigma at density v and fitness c. -/
@[expose] def avgFitnessState (H sigma a c u v : Rat) :
    Rat :=
  (H * u * a + sigma * v * c) / (H * u + sigma * v)

/-- Effective fitness: average fitness at uniform
density over bulk plus interface measure. -/
@[expose] def effFit (a c H sigma : Rat) : Rat :=
  avgFitnessState H sigma a c 1 1

/-- Critical width where selection is neutral in
the flip regime. -/
@[expose] def critSigma (a b c H : Rat) : Rat :=
  H * (a - b) / (b - c)
/-- Selection margin: effective fitness minus rival. -/
@[expose] def selMargin (a b c H sigma : Rat) : Rat :=
  effFit a c H sigma - b
/-- Width margin: critical width minus width. -/
@[expose] def widthMargin (a b c H sigma : Rat) : Rat :=
  critSigma a b c H - sigma
/-- Fitness ratio: effective fitness over rival. -/
@[expose] def fitRatio (a b c H sigma : Rat) : Rat :=
  effFit a c H sigma / b
/-- Balance share readout: effective fitness over
effective fitness plus rival. Above one half exactly
while type one is favored, one half at neutrality. -/
@[expose] def balanceShare (a b c H sigma : Rat) : Rat :=
  effFit a c H sigma / (effFit a c H sigma + b)
/-- Sharp balance share at zero width. -/
@[expose] def sharpBalance (a b : Rat) : Rat :=
  a / (a + b)
/-- Width recovered from an effective fitness
readout. -/
@[expose] def recSigma (a c H r : Rat) : Rat :=
  H * (a - r) / (r - c)
/-- Width recovered from a fitness ratio readout. -/
@[expose] def recSigmaRatio (a b c H q : Rat) : Rat :=
  H * (a - b * q) / (b * q - c)
/-- Width recovered from a balance share readout. -/
@[expose] def recSigmaBalance (a b c H p : Rat) : Rat :=
  H * (a * (1 - p) - b * p) / (b * p - c * (1 - p))

/-! ## Derived width law -/

theorem uniform_avg_eq {H sigma a c rho : Rat}
    (hrho : rho ≠ 0) (htot : H + sigma ≠ 0) :
    avgFitnessState H sigma a c rho rho
      = (H * a + sigma * c) / (H + sigma) := by
  unfold avgFitnessState; grind

theorem effFit_eq {a c H sigma : Rat}
    (htot : H + sigma ≠ 0) :
    effFit a c H sigma
      = (H * a + sigma * c) / (H + sigma) :=
  uniform_avg_eq (by grind) htot

theorem avg_state_between_of_le {H sigma a c u v : Rat}
    (hH : 0 ≤ H) (hs : 0 ≤ sigma) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hP : 0 < H * u + sigma * v)
    (hac : a ≤ c) :
    a ≤ avgFitnessState H sigma a c u v ∧
    avgFitnessState H sigma a c u v ≤ c := by
  unfold avgFitnessState
  constructor
  · rw [le_div_iff_of_pos hP]
    have h1 : (0:Rat) ≤ sigma * v * (c - a) :=
      Rat.mul_nonneg (Rat.mul_nonneg hs hv) (by grind)
    grind
  · rw [div_le_iff_of_pos hP]
    have h1 : (0:Rat) ≤ H * u * (c - a) :=
      Rat.mul_nonneg (Rat.mul_nonneg hH hu) (by grind)
    grind

theorem avg_state_between_of_ge {H sigma a c u v : Rat}
    (hH : 0 ≤ H) (hs : 0 ≤ sigma) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hP : 0 < H * u + sigma * v)
    (hac : c ≤ a) :
    c ≤ avgFitnessState H sigma a c u v ∧
    avgFitnessState H sigma a c u v ≤ a := by
  unfold avgFitnessState
  constructor
  · rw [le_div_iff_of_pos hP]
    have h1 : (0:Rat) ≤ H * u * (a - c) :=
      Rat.mul_nonneg (Rat.mul_nonneg hH hu) (by grind)
    grind
  · rw [div_le_iff_of_pos hP]
    have h1 : (0:Rat) ≤ sigma * v * (a - c) :=
      Rat.mul_nonneg (Rat.mul_nonneg hs hv) (by grind)
    grind

theorem avg_state_between_min_max {H sigma a c u v : Rat}
    (hH : 0 ≤ H) (hs : 0 ≤ sigma) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hP : 0 < H * u + sigma * v) :
    min a c ≤ avgFitnessState H sigma a c u v ∧
    avgFitnessState H sigma a c u v ≤ max a c := by
  by_cases hac : a ≤ c
  · have h := avg_state_between_of_le (H := H) (sigma := sigma)
      (a := a) (c := c) (u := u) (v := v) hH hs hu hv hP hac
    have hmin : min a c ≤ a := by grind
    have hmax : c ≤ max a c := by grind
    constructor <;> grind
  · have h := avg_state_between_of_ge (H := H) (sigma := sigma)
      (a := a) (c := c) (u := u) (v := v) hH hs hu hv hP
      (by grind)
    have hmin : min a c ≤ c := by grind
    have hmax : a ≤ max a c := by grind
    constructor <;> grind

/-! ## Profile identities -/

theorem effFit_pos {a c H sigma : Rat} (ha : 0 < a)
    (hc : 0 ≤ c) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effFit a c H sigma := by
  rw [effFit_eq (by grind)]
  apply div_pos_of_pos _ (by grind)
  have h1 : (0:Rat) ≤ sigma * c := Rat.mul_nonneg hs hc
  have h2 : (0:Rat) < H * a := Rat.mul_pos hH ha
  grind

theorem effFit_gt_interface {a c H sigma : Rat}
    (hca : c < a) (hH : 0 < H) (hs : 0 ≤ sigma) :
    c < effFit a c H sigma := by
  rw [effFit_eq (by grind),
    lt_div_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have h1 : (0:Rat) < H * (a - c) := Rat.mul_pos hH (by grind)
  grind

theorem effFit_le_sharp {a c H sigma : Rat} (hca : c ≤ a)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effFit a c H sigma ≤ a := by
  rw [effFit_eq (by grind),
    div_le_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have h1 : (0:Rat) ≤ sigma * (a - c) :=
    Rat.mul_nonneg hs (by grind)
  grind

theorem effFit_lt_sharp {a c H sigma : Rat} (hca : c < a)
    (hH : 0 < H) (hs : 0 < sigma) :
    effFit a c H sigma < a := by
  rw [effFit_eq (by grind),
    div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have h1 : (0:Rat) < sigma * (a - c) :=
    Rat.mul_pos hs (by grind)
  grind

theorem effFit_zero_width (a c H : Rat) (hH : H ≠ 0) :
    effFit a c H 0 = a := by
  rw [effFit_eq (by grind)]; grind

theorem effFit_at_crit {a b c H : Rat} (hcb : c ≠ b)
    (hH : H ≠ 0) (htot : H + critSigma a b c H ≠ 0) :
    effFit a c H (critSigma a b c H) = b := by
  rw [effFit_eq htot]
  unfold critSigma at *; grind

theorem fitRatio_at_crit {a b c H : Rat} (hcb : c ≠ b)
    (hb : b ≠ 0) (hH : H ≠ 0)
    (htot : H + critSigma a b c H ≠ 0) :
    fitRatio a b c H (critSigma a b c H) = 1 := by
  unfold fitRatio
  rw [effFit_at_crit hcb hH htot]; grind

theorem balance_at_crit {a b c H : Rat} (hcb : c ≠ b)
    (hb : b ≠ 0) (hH : H ≠ 0)
    (htot : H + critSigma a b c H ≠ 0) :
    balanceShare a b c H (critSigma a b c H) = 1 / 2 := by
  unfold balanceShare
  rw [effFit_at_crit hcb hH htot]; grind

theorem selMargin_at_crit {a b c H : Rat} (hcb : c ≠ b)
    (hH : H ≠ 0) (htot : H + critSigma a b c H ≠ 0) :
    selMargin a b c H (critSigma a b c H) = 0 := by
  unfold selMargin
  rw [effFit_at_crit hcb hH htot]; grind

theorem widthMargin_at_crit (a b c H : Rat) :
    widthMargin a b c H (critSigma a b c H) = 0 := by
  unfold widthMargin; grind

theorem ratio_mul_one_sub_balance {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  unfold fitRatio balanceShare; grind

theorem eff_mul_one_sub_balance {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    effFit a c H sigma * (1 - balanceShare a b c H sigma)
      = b * balanceShare a b c H sigma := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  unfold balanceShare; grind

theorem balance_pos {a b c H sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < balanceShare a b c H sigma := by
  unfold balanceShare
  exact div_pos_of_pos (effFit_pos ha hc hH hs)
    (by have := effFit_pos ha hc hH hs; grind)

theorem balance_lt_one {a b c H sigma : Rat} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) : balanceShare a b c H sigma < 1 := by
  unfold balanceShare
  rw [div_lt_iff_of_pos (by
    have := effFit_pos ha hc hH hs; grind :
    (0:Rat) < effFit a c H sigma + b)]
  grind

theorem balance_le_sharp {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    balanceShare a b c H sigma ≤ sharpBalance a b := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have hle : effFit a c H sigma ≤ a :=
    effFit_le_sharp hca hH hs
  unfold balanceShare sharpBalance
  rw [div_le_div_of_pos (by grind) (by grind)]
  have h1 := Rat.mul_le_mul_of_nonneg_left hle
    (by grind : (0:Rat) ≤ b)
  grind

theorem balance_zero_width {a b c H : Rat} (hH : H ≠ 0) :
    balanceShare a b c H 0 = sharpBalance a b := by
  unfold balanceShare sharpBalance
  rw [effFit_zero_width a c H hH]

theorem recSigma_effFit {a c H sigma : Rat} (hca : c ≠ a)
    (hH : H ≠ 0) (htot : H + sigma ≠ 0) :
    recSigma a c H (effFit a c H sigma) = sigma := by
  rw [effFit_eq htot]
  unfold recSigma; grind

theorem effFit_recSigma {a c H r : Rat} (hrc : r ≠ c)
    (htot : H + recSigma a c H r ≠ 0) :
    effFit a c H (recSigma a c H r) = r := by
  rw [effFit_eq htot]
  unfold recSigma at *; grind

theorem recSigmaRatio_fitRatio {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≠ a)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recSigmaRatio a b c H (fitRatio a b c H sigma)
      = sigma := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have hstep : recSigmaRatio a b c H
        (fitRatio a b c H sigma)
      = recSigma a c H (effFit a c H sigma) := by
    unfold recSigmaRatio fitRatio recSigma; grind
  rw [hstep]
  exact recSigma_effFit hca (by grind) (by grind)

theorem fitRatio_recSigmaRatio {a b c H q : Rat}
    (hb : b ≠ 0) (hqc : b * q ≠ c)
    (htot : H + recSigmaRatio a b c H q ≠ 0) :
    fitRatio a b c H (recSigmaRatio a b c H q) = q := by
  have hstep : recSigmaRatio a b c H q
      = recSigma a c H (b * q) := by
    unfold recSigmaRatio recSigma; grind
  unfold fitRatio
  rw [hstep, effFit_recSigma (by grind) (by
    rw [← hstep]; exact htot)]
  grind

theorem recSigmaBalance_balance {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≠ a)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recSigmaBalance a b c H (balanceShare a b c H sigma)
      = sigma := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have hstep : recSigmaBalance a b c H
        (balanceShare a b c H sigma)
      = H * (a - effFit a c H sigma)
        / (effFit a c H sigma - c) := by
    unfold recSigmaBalance balanceShare; grind
  rw [hstep]
  have h2 : H * (a - effFit a c H sigma)
        / (effFit a c H sigma - c)
      = recSigma a c H (effFit a c H sigma) := rfl
  rw [h2]
  exact recSigma_effFit hca (by grind) (by grind)

theorem balance_recSigmaBalance {a b c H p : Rat}
    (hb : b ≠ 0) (hp : p ≠ 0) (hp1 : p ≠ 1)
    (hden : b * p - c * (1 - p) ≠ 0)
    (htot : H + recSigmaBalance a b c H p ≠ 0) :
    balanceShare a b c H (recSigmaBalance a b c H p)
      = p := by
  have hstep : recSigmaBalance a b c H p
      = recSigma a c H (b * p / (1 - p)) := by
    have hp1' : (1:Rat) - p ≠ 0 := by grind
    have hden' : b * p / (1 - p) - c ≠ 0 := by grind
    unfold recSigmaBalance recSigma; grind
  have heff : effFit a c H (recSigmaBalance a b c H p)
      = b * p / (1 - p) := by
    rw [hstep]
    apply effFit_recSigma _ (by rw [← hstep]; exact htot)
    intro hcon
    apply hden
    have hp1' : (1:Rat) - p ≠ 0 := by grind
    grind
  unfold balanceShare
  rw [heff]; grind

/-! ## Selection regime in the flip ordering -/

theorem eff_sub_rival {a b c H sigma : Rat}
    (htot : H + sigma ≠ 0) :
    effFit a c H sigma - b
      = (H * (a - b) + sigma * (c - b)) / (H + sigma) := by
  rw [effFit_eq htot]; grind

theorem rival_lt_eff_iff {a b c H sigma : Rat}
    (hcb : c < b) (hH : 0 < H) (hs : 0 ≤ sigma) :
    b < effFit a c H sigma ↔ sigma < critSigma a b c H := by
  rw [effFit_eq (by grind), critSigma,
    lt_div_iff_of_pos (by grind : (0:Rat) < H + sigma),
    lt_div_iff_of_pos (by grind : (0:Rat) < b - c)]
  constructor <;> intro h <;> grind

theorem eff_eq_rival_iff {a b c H sigma : Rat}
    (hcb : c < b) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effFit a c H sigma = b ↔ sigma = critSigma a b c H := by
  constructor <;> intro h
  · have hsub := eff_sub_rival (a := a) (b := b) (c := c)
      (H := H) (sigma := sigma) (by grind)
    rw [h] at hsub
    unfold critSigma
    have hnum : H * (a - b) + sigma * (c - b) = 0 := by
      grind
    grind
  · rw [h]
    apply effFit_at_crit (by grind) (by grind)
    rw [← h]; grind

theorem eff_lt_rival_iff {a b c H sigma : Rat}
    (hcb : c < b) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effFit a c H sigma < b ↔ critSigma a b c H < sigma := by
  rw [effFit_eq (by grind), critSigma,
    div_lt_iff_of_pos (by grind : (0:Rat) < H + sigma),
    div_lt_iff_of_pos (by grind : (0:Rat) < b - c)]
  constructor <;> intro h <;> grind

theorem one_lt_ratio_iff {a b c H sigma : Rat}
    (hb : 0 < b) (hcb : c < b) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    1 < fitRatio a b c H sigma
      ↔ sigma < critSigma a b c H := by
  unfold fitRatio
  rw [lt_div_iff_of_pos hb]
  have h := rival_lt_eff_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem ratio_eq_one_iff {a b c H sigma : Rat}
    (hb : 0 < b) (hcb : c < b) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    fitRatio a b c H sigma = 1
      ↔ sigma = critSigma a b c H := by
  unfold fitRatio
  have h := eff_eq_rival_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh
  · apply h.mp; grind
  · have := h.mpr hh; grind

theorem ratio_lt_one_iff {a b c H sigma : Rat}
    (hb : 0 < b) (hcb : c < b) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    fitRatio a b c H sigma < 1
      ↔ critSigma a b c H < sigma := by
  unfold fitRatio
  rw [div_lt_iff_of_pos hb]
  have h := eff_lt_rival_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem half_lt_balance_iff {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 / 2 < balanceShare a b c H sigma
      ↔ sigma < critSigma a b c H := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  unfold balanceShare
  rw [lt_div_iff_of_pos (by grind :
    (0:Rat) < effFit a c H sigma + b)]
  have h := rival_lt_eff_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem balance_eq_half_iff {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    balanceShare a b c H sigma = 1 / 2
      ↔ sigma = critSigma a b c H := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have h := eff_eq_rival_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  unfold balanceShare
  constructor <;> intro hh
  · apply h.mp; grind
  · have := h.mpr hh; grind

theorem balance_lt_half_iff {a b c H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    balanceShare a b c H sigma < 1 / 2
      ↔ critSigma a b c H < sigma := by
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  unfold balanceShare
  rw [div_lt_iff_of_pos (by grind :
    (0:Rat) < effFit a c H sigma + b)]
  have h := eff_lt_rival_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem selMargin_pos_iff {a b c H sigma : Rat}
    (hcb : c < b) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < selMargin a b c H sigma
      ↔ sigma < critSigma a b c H := by
  unfold selMargin
  have h := rival_lt_eff_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem selMargin_eq_zero_iff {a b c H sigma : Rat}
    (hcb : c < b) (hH : 0 < H) (hs : 0 ≤ sigma) :
    selMargin a b c H sigma = 0
      ↔ sigma = critSigma a b c H := by
  unfold selMargin
  have h := eff_eq_rival_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem selMargin_neg_iff {a b c H sigma : Rat}
    (hcb : c < b) (hH : 0 < H) (hs : 0 ≤ sigma) :
    selMargin a b c H sigma < 0
      ↔ critSigma a b c H < sigma := by
  unfold selMargin
  have h := eff_lt_rival_iff (a := a) (b := b) (c := c) (H := H)
      (sigma := sigma) hcb hH hs
  constructor <;> intro hh <;> grind

theorem widthMargin_pos_iff (a b c H sigma : Rat) :
    0 < widthMargin a b c H sigma
      ↔ sigma < critSigma a b c H := by
  unfold widthMargin; constructor <;> intro h <;> grind

theorem widthMargin_eq_zero_iff (a b c H sigma : Rat) :
    widthMargin a b c H sigma = 0
      ↔ sigma = critSigma a b c H := by
  unfold widthMargin; constructor <;> intro h <;> grind

theorem widthMargin_neg_iff (a b c H sigma : Rat) :
    widthMargin a b c H sigma < 0
      ↔ critSigma a b c H < sigma := by
  unfold widthMargin; constructor <;> intro h <;> grind

theorem crit_pos_iff {a b c H : Rat} (hcb : c < b)
    (hH : 0 < H) : 0 < critSigma a b c H ↔ b < a := by
  unfold critSigma
  rw [lt_div_iff_of_pos (by grind : (0:Rat) < b - c)]
  constructor <;> intro h
  · apply Classical.byContradiction; intro hcon
    have h2 : H * (a - b) ≤ 0 := by
      have hh := Rat.mul_le_mul_of_nonneg_left
        (show a - b ≤ 0 by grind) (by grind : (0:Rat) ≤ H)
      grind
    grind
  · have hh := Rat.mul_pos hH (show (0:Rat) < a - b by grind)
    grind

/-! ## Admissible regime characterizations -/

theorem eff_ge_rival_of_interface_ge {a b c H sigma : Rat}
    (hab : b ≤ a) (hcb : b ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) : b ≤ effFit a c H sigma := by
  rw [effFit_eq (by grind),
    le_div_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have h1 : (0:Rat) ≤ H * (a - b) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : (0:Rat) ≤ sigma * (c - b) :=
    Rat.mul_nonneg hs (by grind)
  grind

theorem eff_gt_rival_of_interface_gt {a b c H sigma : Rat}
    (hab : b < a) (hcb : b ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) : b < effFit a c H sigma := by
  rw [effFit_eq (by grind),
    lt_div_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have h1 : (0:Rat) < H * (a - b) := Rat.mul_pos hH (by grind)
  have h2 : (0:Rat) ≤ sigma * (c - b) :=
    Rat.mul_nonneg hs (by grind)
  grind

theorem eff_le_rival_of_no_win {a b c H sigma : Rat}
    (hab : a ≤ b) (hcb : c ≤ b) (hH : 0 < H)
    (hs : 0 ≤ sigma) : effFit a c H sigma ≤ b := by
  rw [effFit_eq (by grind),
    div_le_iff_of_pos (by grind : (0:Rat) < H + sigma)]
  have h1 : (0:Rat) ≤ H * (b - a) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : (0:Rat) ≤ sigma * (b - c) :=
    Rat.mul_nonneg hs (by grind)
  grind

theorem eff_between {a c H sigma : Rat} (hca : c ≤ a)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    c ≤ effFit a c H sigma ∧ effFit a c H sigma ≤ a := by
  have h := avg_state_between_of_ge (H := H) (sigma := sigma)
    (a := a) (c := c) (u := 1) (v := 1) (by grind) hs
    (by grind) (by grind) (by grind) hca
  exact h

/-! ## Identification and monotonicity -/

theorem effFit_inj {a c H s1 s2 : Rat} (hca : c ≠ a)
    (hH : H ≠ 0) (h1 : H + s1 ≠ 0) (h2 : H + s2 ≠ 0)
    (h : effFit a c H s1 = effFit a c H s2) : s1 = s2 := by
  have e1 := recSigma_effFit hca hH h1
  have e2 := recSigma_effFit hca hH h2
  rw [h] at e1; grind

theorem balance_inj {a b c H s1 s2 : Rat} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≠ a) (hH : 0 < H)
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : balanceShare a b c H s1
      = balanceShare a b c H s2) : s1 = s2 := by
  have e1 := recSigmaBalance_balance ha hb hc hca hH h1
  have e2 := recSigmaBalance_balance ha hb hc hca hH h2
  rw [h] at e1; grind

theorem effFit_antitone {a c H s1 s2 : Rat} (hca : c < a)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 < s2) :
    effFit a c H s2 < effFit a c H s1 := by
  rw [effFit_eq (by grind : H + s2 ≠ 0),
    effFit_eq (by grind : H + s1 ≠ 0),
    div_lt_div_of_pos (by grind : (0:Rat) < H + s2)
      (by grind : (0:Rat) < H + s1)]
  have hprod : (0:Rat) < H * (s2 - s1) * (a - c) :=
    Rat.mul_pos (Rat.mul_pos hH (by grind)) (by grind)
  grind

theorem balance_antitone {a b c H s1 s2 : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c < a)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 < s2) :
    balanceShare a b c H s2 < balanceShare a b c H s1 := by
  have he1 : (0:Rat) < effFit a c H s1 :=
    effFit_pos ha hc hH h1
  have he2 : (0:Rat) < effFit a c H s2 :=
    effFit_pos ha hc hH (by grind)
  have hlt : effFit a c H s2 < effFit a c H s1 :=
    effFit_antitone hca hH h1 h
  unfold balanceShare
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have hh := Rat.mul_lt_mul_of_pos_right hlt hb
  grind

theorem effFit_mono_a {a1 a2 c H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (h : a1 < a2) :
    effFit a1 c H sigma < effFit a2 c H sigma := by
  rw [effFit_eq (by grind : H + sigma ≠ 0),
    effFit_eq (by grind : H + sigma ≠ 0),
    div_lt_div_same_pos (by grind : (0:Rat) < H + sigma)]
  have hh := Rat.mul_lt_mul_of_pos_left h hH
  grind

theorem effFit_mono_c {a c1 c2 H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (h : c1 < c2) :
    effFit a c1 H sigma < effFit a c2 H sigma := by
  rw [effFit_eq (by grind : H + sigma ≠ 0),
    effFit_eq (by grind : H + sigma ≠ 0),
    div_lt_div_same_pos (by grind : (0:Rat) < H + sigma)]
  have hh := Rat.mul_lt_mul_of_pos_left h hs
  grind

theorem recSigma_antitone {a c H r1 r2 : Rat} (hca : c < a)
    (hH : 0 < H) (h1 : c < r1) (h : r1 ≤ r2) :
    recSigma a c H r2 ≤ recSigma a c H r1 := by
  unfold recSigma
  have h2 : (0:Rat) < r2 - c := by grind
  rw [div_le_div_of_pos h2 (by grind : (0:Rat) < r1 - c)]
  have hprod : (0:Rat) ≤ H * (a - c) * (r2 - r1) :=
    Rat.mul_nonneg
      (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  grind

theorem crit_mono_a {a1 a2 b c H : Rat} (hcb : c < b)
    (hH : 0 < H) (h : a1 < a2) :
    critSigma a1 b c H < critSigma a2 b c H := by
  unfold critSigma
  rw [div_lt_div_same_pos (by grind : (0:Rat) < b - c)]
  exact Rat.mul_lt_mul_of_pos_left (by grind) hH

theorem crit_mono_H {a b c H1 H2 : Rat} (hcb : c < b)
    (hab : b < a) (h : H1 < H2) :
    critSigma a b c H1 < critSigma a b c H2 := by
  unfold critSigma
  rw [div_lt_div_same_pos (by grind : (0:Rat) < b - c)]
  have hh := Rat.mul_lt_mul_of_pos_right h
    (show (0:Rat) < a - b by grind)
  grind

theorem crit_mono_c {a b c1 c2 H : Rat} (hab : b < a)
    (hc2 : c2 < b) (hH : 0 < H) (h : c1 < c2) :
    critSigma a b c1 H < critSigma a b c2 H := by
  unfold critSigma
  rw [div_lt_div_of_pos (by grind : (0:Rat) < b - c1)
    (by grind : (0:Rat) < b - c2)]
  have hprod : (0:Rat) < H * (a - b) * (c2 - c1) :=
    Rat.mul_pos (Rat.mul_pos hH (by grind)) (by grind)
  grind

/-! ## Main declarations -/

theorem averaged_profile_exact :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (_hlt : sigma < critSigma a b c H),
    effFit a c H sigma = (H * a + sigma * c) / (H + sigma) ∧
    c < effFit a c H sigma ∧ effFit a c H sigma ≤ a ∧
    b < effFit a c H sigma ∧ 1 < fitRatio a b c H sigma ∧
    0 < selMargin a b c H sigma ∧
    1 / 2 < balanceShare a b c H sigma ∧
    balanceShare a b c H sigma ≤ sharpBalance a b ∧
    balanceShare a b c H sigma < 1 ∧
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma ∧
    effFit a c H sigma * (1 - balanceShare a b c H sigma)
      = b * balanceShare a b c H sigma ∧
    recSigma a c H (effFit a c H sigma) = sigma ∧
    recSigmaRatio a b c H (fitRatio a b c H sigma)
      = sigma ∧
    recSigmaBalance a b c H (balanceShare a b c H sigma)
      = sigma ∧
    0 < widthMargin a b c H sigma := by
  intro a b c H sigma ha hb hc hcb hab hH hs hlt
  exact ⟨effFit_eq (by grind),
    effFit_gt_interface (by grind) hH hs,
    effFit_le_sharp (by grind) hH hs,
    (rival_lt_eff_iff hcb hH hs).mpr hlt,
    (one_lt_ratio_iff hb hcb hH hs).mpr hlt,
    (selMargin_pos_iff hcb hH hs).mpr hlt,
    (half_lt_balance_iff ha hb hc hcb hH hs).mpr hlt,
    balance_le_sharp ha hb hc (by grind) hH hs,
    balance_lt_one ha hb hc hH hs,
    ratio_mul_one_sub_balance ha hb hc hH hs,
    eff_mul_one_sub_balance ha hb hc hH hs,
    recSigma_effFit (by grind) (by grind) (by grind),
    recSigmaRatio_fitRatio ha hb hc (by grind) hH hs,
    recSigmaBalance_balance ha hb hc (by grind) hH hs,
    (widthMargin_pos_iff a b c H sigma).mpr hlt⟩

theorem selection_regime_exact :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hH : 0 < H) (_hs : 0 ≤ sigma),
    (b < effFit a c H sigma ↔ sigma < critSigma a b c H) ∧
    (effFit a c H sigma = b ↔ sigma = critSigma a b c H) ∧
    (effFit a c H sigma < b ↔ critSigma a b c H < sigma) ∧
    (1 < fitRatio a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (fitRatio a b c H sigma = 1
      ↔ sigma = critSigma a b c H) ∧
    (fitRatio a b c H sigma < 1
      ↔ critSigma a b c H < sigma) ∧
    (1 / 2 < balanceShare a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (balanceShare a b c H sigma = 1 / 2
      ↔ sigma = critSigma a b c H) ∧
    (balanceShare a b c H sigma < 1 / 2
      ↔ critSigma a b c H < sigma) ∧
    (0 < selMargin a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (selMargin a b c H sigma = 0
      ↔ sigma = critSigma a b c H) ∧
    (selMargin a b c H sigma < 0
      ↔ critSigma a b c H < sigma) ∧
    (0 < widthMargin a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (widthMargin a b c H sigma = 0
      ↔ sigma = critSigma a b c H) ∧
    (widthMargin a b c H sigma < 0
      ↔ critSigma a b c H < sigma) ∧
    (0 < critSigma a b c H ↔ b < a) := by
  intro a b c H sigma ha hb hc hcb hH hs
  exact ⟨rival_lt_eff_iff hcb hH hs,
    eff_eq_rival_iff hcb hH hs,
    eff_lt_rival_iff hcb hH hs,
    one_lt_ratio_iff hb hcb hH hs,
    ratio_eq_one_iff hb hcb hH hs,
    ratio_lt_one_iff hb hcb hH hs,
    half_lt_balance_iff ha hb hc hcb hH hs,
    balance_eq_half_iff ha hb hc hcb hH hs,
    balance_lt_half_iff ha hb hc hcb hH hs,
    selMargin_pos_iff hcb hH hs,
    selMargin_eq_zero_iff hcb hH hs,
    selMargin_neg_iff hcb hH hs,
    widthMargin_pos_iff a b c H sigma,
    widthMargin_eq_zero_iff a b c H sigma,
    widthMargin_neg_iff a b c H sigma,
    crit_pos_iff hcb hH⟩

theorem width_flips_selection :
    ∀ {a b c H sigma : Rat}
    (_hc : 0 ≤ c) (_hcb : c < b) (_hab : b < a)
    (_hb : 0 < b) (_hH : 0 < H)
    (_hbelow : 0 ≤ sigma) (_hlt : sigma < critSigma a b c H),
    b < effFit a c H sigma ∧
    effFit a c H (critSigma a b c H) = b ∧
    fitRatio a b c H (critSigma a b c H) = 1 ∧
    balanceShare a b c H (critSigma a b c H) = 1 / 2 ∧
    selMargin a b c H (critSigma a b c H) = 0 ∧
    widthMargin a b c H (critSigma a b c H) = 0 ∧
    (∀ w : Rat, 0 ≤ w → critSigma a b c H < w →
      effFit a c H w < b ∧ fitRatio a b c H w < 1 ∧
      balanceShare a b c H w < 1 / 2 ∧
      selMargin a b c H w < 0 ∧
      fitRatio a b c H w * (1 - balanceShare a b c H w)
        = balanceShare a b c H w) ∧
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma ∧
    0 < critSigma a b c H := by
  intro a b c H sigma hc hcb hab hb hH hbelow hlt
  have ha : (0:Rat) < a := by grind
  have hcritpos : (0:Rat) < critSigma a b c H :=
    (crit_pos_iff hcb hH).mpr hab
  have htot : H + critSigma a b c H ≠ 0 := by grind
  refine ⟨(rival_lt_eff_iff hcb hH hbelow).mpr hlt,
    effFit_at_crit (by grind) (by grind) htot,
    fitRatio_at_crit (by grind) (by grind) (by grind) htot,
    balance_at_crit (by grind) (by grind) (by grind) htot,
    selMargin_at_crit (by grind) (by grind) htot,
    widthMargin_at_crit a b c H, fun w hw hpast => ?_,
    ratio_mul_one_sub_balance ha hb hc hH hbelow,
    hcritpos⟩
  exact ⟨(eff_lt_rival_iff hcb hH hw).mpr hpast,
    (ratio_lt_one_iff hb hcb hH hw).mpr hpast,
    (balance_lt_half_iff ha hb hc hcb hH hw).mpr hpast,
    (selMargin_neg_iff hcb hH hw).mpr hpast,
    ratio_mul_one_sub_balance ha hb hc hH hw⟩

theorem cross_readout_consistency :
    ∀ {a1 a2 b c H sigma : Rat}
    (_h1 : 0 < a1) (_h2 : 0 < a2) (_hb : 0 < b)
    (_hc : 0 ≤ c) (_hca1 : c < a1) (_hca2 : c < a2)
    (_hH : 0 < H) (_hs : 0 ≤ sigma),
    recSigma a1 c H (effFit a1 c H sigma) = sigma ∧
    recSigma a2 c H (effFit a2 c H sigma) = sigma ∧
    recSigmaBalance a1 b c H (balanceShare a1 b c H sigma)
      = sigma ∧
    recSigmaBalance a2 b c H (balanceShare a2 b c H sigma)
      = sigma ∧
    (effFit a1 c H sigma - c) / (effFit a2 c H sigma - c)
      = (a1 - c) / (a2 - c) ∧
    balanceShare a1 b c H sigma
        - balanceShare a2 b c H sigma
      = b * H * (a1 - a2)
        / ((effFit a1 c H sigma + b)
          * (effFit a2 c H sigma + b) * (H + sigma)) ∧
    fitRatio a1 b c H sigma
        * (1 - balanceShare a1 b c H sigma)
      = balanceShare a1 b c H sigma ∧
    fitRatio a2 b c H sigma
        * (1 - balanceShare a2 b c H sigma)
      = balanceShare a2 b c H sigma := by
  intro a1 a2 b c H sigma h1 h2 hb hc hca1 hca2 hH hs
  refine ⟨recSigma_effFit (by grind) (by grind) (by grind),
    recSigma_effFit (by grind) (by grind) (by grind),
    recSigmaBalance_balance h1 hb hc (by grind) hH hs,
    recSigmaBalance_balance h2 hb hc (by grind) hH hs,
    ?_, ?_,
    ratio_mul_one_sub_balance h1 hb hc hH hs,
    ratio_mul_one_sub_balance h2 hb hc hH hs⟩
  · rw [effFit_eq (by grind : H + sigma ≠ 0),
      effFit_eq (by grind : H + sigma ≠ 0)]
    have hd1 : (H * a1 + sigma * c) / (H + sigma) - c ≠ 0 := by
      have hgt : c < (H * a1 + sigma * c) / (H + sigma) := by
        rw [lt_div_iff_of_pos (by grind : (0:Rat) < H + sigma)]
        have hprod : (0:Rat) < H * (a1 - c) :=
          Rat.mul_pos hH (by grind)
        grind
      grind
    have hd2 : a2 - c ≠ 0 := by grind
    have hd3 : H + sigma ≠ 0 := by grind
    grind
  · have he1 : (0:Rat) < effFit a1 c H sigma :=
      effFit_pos h1 hc hH hs
    have he2 : (0:Rat) < effFit a2 c H sigma :=
      effFit_pos h2 hc hH hs
    have hdiff : effFit a1 c H sigma - effFit a2 c H sigma
        = H * (a1 - a2) / (H + sigma) := by
      rw [effFit_eq (by grind : H + sigma ≠ 0),
        effFit_eq (by grind : H + sigma ≠ 0)]
      have hd : H + sigma ≠ 0 := by grind
      grind
    unfold balanceShare
    have hd1 : effFit a1 c H sigma + b ≠ 0 := by grind
    have hd2 : effFit a2 c H sigma + b ≠ 0 := by grind
    have hd3 : H + sigma ≠ 0 := by grind
    grind

theorem width_identification :
    ∀ {a b c H s1 s2 r q p : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hca : c < a) (_hH : 0 < H)
    (_h1 : 0 ≤ s1) (_h2 : 0 ≤ s2) (_hrc : r ≠ c)
    (_hqc : b * q ≠ c) (_hp : p ≠ 0) (_hp1 : p ≠ 1)
    (_hden : b * p - c * (1 - p) ≠ 0)
    (_htotr : H + recSigma a c H r ≠ 0)
    (_htotq : H + recSigmaRatio a b c H q ≠ 0)
    (_htotp : H + recSigmaBalance a b c H p ≠ 0),
    (effFit a c H s1 = effFit a c H s2 → s1 = s2) ∧
    (balanceShare a b c H s1 = balanceShare a b c H s2
      → s1 = s2) ∧
    recSigma a c H (effFit a c H s1) = s1 ∧
    effFit a c H (recSigma a c H r) = r ∧
    recSigmaRatio a b c H (fitRatio a b c H s1) = s1 ∧
    fitRatio a b c H (recSigmaRatio a b c H q) = q ∧
    recSigmaBalance a b c H (balanceShare a b c H s1)
      = s1 ∧
    balanceShare a b c H (recSigmaBalance a b c H p)
      = p := by
  intro a b c H s1 s2 r q p ha hb hc hca hH h1 h2 hrc hqc
    hp hp1 hden htotr htotq htotp
  exact ⟨fun h => effFit_inj (by grind) (by grind) (by grind)
      (by grind) h,
    fun h => balance_inj ha hb hc (by grind) hH h1 h2 h,
    recSigma_effFit (by grind) (by grind) (by grind),
    effFit_recSigma hrc htotr,
    recSigmaRatio_fitRatio ha hb hc (by grind) hH h1,
    fitRatio_recSigmaRatio (by grind) hqc htotq,
    recSigmaBalance_balance ha hb hc (by grind) hH h1,
    balance_recSigmaBalance (by grind) hp hp1 hden htotp⟩

theorem monotonicity_exact :
    ∀ {a a1 a2 b c c1 c2 H H1 H2 s1 s2 r1 r2 : Rat}
    (_ha : 0 < a) (_h1 : 0 < a1) (_hb : 0 < b)
    (_hc : 0 ≤ c) (_hca : c < a) (_hcb : c < b)
    (_hab : b < a) (_hH : 0 < H) (_hs1 : 0 < s1)
    (_hs : s1 < s2) (_har : a1 < a2) (_hcr : c1 < c2)
    (_hc2 : c2 < b) (_hHr : H1 < H2)
    (_hr1 : c < r1) (_hr : r1 ≤ r2),
    effFit a c H s2 < effFit a c H s1 ∧
    fitRatio a b c H s2 < fitRatio a b c H s1 ∧
    balanceShare a b c H s2 < balanceShare a b c H s1 ∧
    selMargin a b c H s2 < selMargin a b c H s1 ∧
    effFit a1 c H s1 < effFit a2 c H s1 ∧
    effFit a c1 H s1 < effFit a c2 H s1 ∧
    recSigma a c H r2 ≤ recSigma a c H r1 ∧
    critSigma a1 b c H < critSigma a2 b c H ∧
    critSigma a b c H1 < critSigma a b c H2 ∧
    critSigma a b c1 H < critSigma a b c2 H ∧
    widthMargin a b c H s2 < widthMargin a b c H s1 := by
  intro a a1 a2 b c c1 c2 H H1 H2 s1 s2 r1 r2 ha h1 hb hc
    hca hcb hab hH hs1 hs har hcr hc2 hHr hr1 hr
  have heff : effFit a c H s2 < effFit a c H s1 :=
    effFit_antitone hca hH (by grind) hs
  exact ⟨heff, by
      unfold fitRatio
      rw [div_lt_div_same_pos hb]; exact heff,
    balance_antitone ha hb hc hca hH (by grind) hs,
    by unfold selMargin; grind,
    effFit_mono_a hH (by grind) har,
    effFit_mono_c hH hs1 hcr,
    recSigma_antitone hca hH hr1 hr,
    crit_mono_a hcb hH har,
    crit_mono_H hcb hab hHr,
    crit_mono_c hab hc2 hH hcr,
    by unfold widthMargin; grind⟩
