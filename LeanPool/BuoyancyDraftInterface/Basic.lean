/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-! # Buoyancy draft: derived width law from composition and balance

Known relation, cited: Archimedes' principle (Archimedes, On Floating
Bodies, cited qualitatively only; no measured value is used anywhere
and no DOI is asserted). A floating body displaces fluid whose mass
balances the body mass. For the constant-cross-section specimen here,
per unit area, displaced fluid mass at draft d in fluid of density f
is f * d, and composed specimen mass per unit area is the layer sum
below; the balance f * d = mass is that Archimedes balance in
constant-cross-section form, not a new law. The mass and draft
formulas are its direct consequences.

Candidate physical picture, with the width law derived rather than
stipulated: a specimen of height H composed of bulk density a over
thickness H - sigma and interface density c over width sigma, in fluid
of declared density f. Nothing is defined by a softening substitution.
Mass per unit area is the declared composition of the two layers; the
specified Archimedes balance f * d = mass forces, as theorems, a unique
equilibrium draft, mass and mean density affine in width, a critical
width at which draft exactly meets specimen height, and a float verdict
flip across that width while fluid density times draft stays pinned at
composed mass. Draft dynamics are driven by the imbalance itself, so the
fixed point, geometric approach, overshoot past unit rate, and retreat
under negative rate are derived. Physically admissible regimes are
characterized exactly, not assumed: heavy interface sinks past critical
width, light interface flips the verdict the other way at the same
critical width, light-enough layers always float, dense layers never
float, sharp and full widths are exact, and zero fluid density is
degenerate with no balance draft at positive mass. Interval draft
readouts are intersected with the feasible specimen range before width
bounds are stated. Declared draft, ramp, and accumulation dynamics are
separate from physical interpretation.

Candidate model only. Claims only what Lean proves. No added numbers:
every quantity is a declared input variable or falls out of the known
buoyancy balance relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization; Partin is not a
coauthor and no C19 result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this Apache-2.0
source. Exact `Rat` throughout; no root and no floating point.
-/

namespace LeanPool.BuoyancyDraftInterface

public section
/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (_ha : 0 < a) (_hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff _hb]; grind

theorem div_nonneg_of_nonneg {a b : Rat} (_ha : 0 ≤ a)
    (_hb : 0 < b) : 0 ≤ a / b := by
  have h := Rat.div_lt_iff _hb (a := a) (b := b) (c := (0 : Rat))
  grind

theorem ne_zero_of_pos {x : Rat} (_h : 0 < x) : x ≠ 0 := by
  intro e; rw [e] at _h; grind

theorem mul_pos_rat {a b : Rat} (_ha : 0 < a) (_hb : 0 < b) :
    0 < a * b := by
  have := Rat.mul_lt_mul_of_pos_left _hb _ha
  grind

theorem mul_nonneg_rat {a b : Rat} (_ha : 0 ≤ a)
    (_hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0]; grind
  · by_cases hb0 : b = 0
    · rw [hb0]; grind
    · have := mul_pos_rat (show 0 < a by grind)
        (show 0 < b by grind)
      grind


theorem div_le_iff_pos {a b c : Rat} (_hb : 0 < b) :
    (a / b ≤ c ↔ a ≤ c * b) := by
  have h1 := Rat.div_lt_iff _hb (a := a) (b := b) (c := c)
  have h2 := Rat.lt_div_iff _hb (a := c) (b := a) (c := b)
  constructor <;> intro h <;> grind

theorem le_div_iff_pos {a b c : Rat} (_hc : 0 < c) :
    (a ≤ b / c ↔ a * c ≤ b) := by
  have h1 := Rat.lt_div_iff _hc (a := a) (b := b) (c := c)
  have h2 := Rat.div_lt_iff _hc (a := b) (b := c) (c := a)
  constructor <;> intro h <;> grind

theorem div_lt_iff_neg {a b c : Rat} (_hb : b < 0) :
    (a / b < c ↔ c * b < a) := by
  have hbne : b ≠ 0 := by grind
  have heq : a / b = - (a / (-b)) := by grind
  rw [heq]
  have h1 := Rat.lt_div_iff (show (0:Rat) < -b by grind)
    (a := -c) (b := a) (c := -b)
  constructor <;> intro h <;> grind

theorem lt_div_iff_neg {a b c : Rat} (_hc : c < 0) :
    (a < b / c ↔ b < a * c) := by
  have hcne : c ≠ 0 := by grind
  have heq : b / c = - (b / (-c)) := by grind
  rw [heq]
  have h1 := Rat.div_lt_iff (show (0:Rat) < -c by grind)
    (a := b) (b := -c) (c := -a)
  constructor <;> intro h <;> grind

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
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    rw [h]; grind

theorem nat_cast_succ (n : Nat) :
    ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind

theorem pow_nonneg_rat {r : Rat} (_hr : 0 ≤ r) (n : Nat) :
    0 ≤ r ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : r ^ (k + 1) = r ^ k * r := by grind
    rw [h]; exact mul_nonneg_rat ih _hr

theorem pow_le_one_rat {r : Rat} (_h0 : 0 ≤ r) (_h1 : r ≤ 1)
    (n : Nat) : r ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : r ^ (k + 1) = r ^ k * r := by grind
    rw [h]
    have hprod : 0 ≤ (1 - r ^ k) * r :=
      mul_nonneg_rat (by grind) _h0
    have hprod2 : 0 ≤ r ^ k * (1 - r) :=
      mul_nonneg_rat (pow_nonneg_rat _h0 k) (by grind)
    grind

theorem pow_ne_zero_rat {r : Rat} (_hr : r ≠ 0) (n : Nat) :
    r ^ n ≠ 0 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : r ^ (k + 1) = r ^ k * r := by grind
    rw [h]
    intro e
    by_cases hk : r ^ k = 0
    · exact ih hk
    · have : r = 0 := by
        by_cases hr0 : r = 0
        · exact hr0
        · exfalso
          have h1 : (r ^ k)⁻¹ * (r ^ k * r) = r := by grind
          rw [e] at h1
          grind
      exact _hr this

/-! ## Declared composition and balance -/

/-- Mass per unit area of the composed specimen:
bulk density a over thickness H - sigma plus
interface density c over width sigma. Declared
composition, not a softening substitution. -/
@[expose] def massPerArea (a c H sigma : Rat) : Rat :=
  a * (H - sigma) + c * sigma

/-- Mean density of the composed specimen. -/
@[expose] def meanDensity (a c H sigma : Rat) : Rat :=
  massPerArea a c H sigma / H

/-- Equilibrium draft: the depth at which displaced
fluid mass per unit area balances composed mass.
The balance law f * draft = mass is a theorem. -/
@[expose] def draft (a c f H sigma : Rat) : Rat :=
  massPerArea a c H sigma / f

/-- Freeboard: specimen height above the waterline. -/
@[expose] def freeboard (a c f H sigma : Rat) : Rat :=
  H - draft a c f H sigma

/-- Buoyancy reserve per unit area at full
submersion. -/
@[expose] def reserve (a c f H sigma : Rat) : Rat :=
  f * H - massPerArea a c H sigma

/-- Force imbalance per unit area at draft depth d:
composed mass minus displaced fluid mass. -/
@[expose] def imbalance (a c f H sigma d : Rat) : Rat :=
  massPerArea a c H sigma - f * d

/-- Critical interface width at which draft exactly
meets specimen height. Derived crossing, proved
below; not stipulated. -/
@[expose] def critWidth (a c f H : Rat) : Rat :=
  H * (f - a) / (c - a)

/-- Width recovered from a mass readout. -/
@[expose] def widthOfMass (a c H m : Rat) : Rat :=
  (m - a * H) / (c - a)

/-- Width recovered from a draft readout. -/
@[expose] def widthOfDraft (a c f H d : Rat) : Rat :=
  widthOfMass a c H (f * d)

/-- Declared draft step driven by the imbalance
itself, at declared rate lam. -/
@[expose] def draftStep (a c f H sigma lam d : Rat) : Rat :=
  d + lam * imbalance a c f H sigma d / f

/-- Declared width ramp. -/
@[expose] def widthRamp (s0 delta : Rat) (n : Nat) : Rat :=
  s0 + (n : Rat) * delta

theorem mass_eq {a c H sigma : Rat} :
    massPerArea a c H sigma = a * H + (c - a) * sigma := by
  unfold massPerArea; grind

theorem mass_zero_width {a c H : Rat} :
    massPerArea a c H 0 = a * H := by
  unfold massPerArea; grind

theorem mass_full_width {a c H : Rat} :
    massPerArea a c H H = c * H := by
  unfold massPerArea; grind

theorem mean_eq {a c H sigma : Rat} (_hH : H ≠ 0) :
    meanDensity a c H sigma = a + (c - a) * sigma / H := by
  unfold meanDensity massPerArea; grind

theorem balance_draft {a c f H sigma : Rat} (_hf : f ≠ 0) :
    f * draft a c f H sigma = massPerArea a c H sigma := by
  unfold draft; grind

theorem balance_unique {a c f H sigma d : Rat} (_hf : f ≠ 0) :
    (f * d = massPerArea a c H sigma ↔
      d = draft a c f H sigma) := by
  unfold draft; grind

theorem imbalance_draft {a c f H sigma : Rat} (_hf : f ≠ 0) :
    imbalance a c f H sigma (draft a c f H sigma) = 0 := by
  unfold imbalance draft; grind

theorem imbalance_eq {a c f H sigma d : Rat} (_hf : f ≠ 0) :
    imbalance a c f H sigma d
      = f * (draft a c f H sigma - d) := by
  unfold imbalance draft; grind

theorem imbalance_pos_iff {a c f H sigma d : Rat}
    (_hf : 0 < f) :
    (0 < imbalance a c f H sigma d ↔
      d < draft a c f H sigma) := by
  rw [imbalance_eq (ne_zero_of_pos _hf)]
  constructor
  · intro h
    by_cases hle : d < draft a c f H sigma
    · exact hle
    · exfalso
      have hprod : f * (draft a c f H sigma - d) ≤ 0 := by
        have := mul_nonneg_rat (by grind : (0:Rat) ≤ f)
          (show (0:Rat) ≤ d - draft a c f H sigma by grind)
        grind
      grind
  · intro h
    exact mul_pos_rat _hf (by grind)

theorem imbalance_neg_iff {a c f H sigma d : Rat}
    (_hf : 0 < f) :
    (imbalance a c f H sigma d < 0 ↔
      draft a c f H sigma < d) := by
  rw [imbalance_eq (ne_zero_of_pos _hf)]
  constructor
  · intro h
    by_cases hle : draft a c f H sigma < d
    · exact hle
    · exfalso
      have hprod : 0 ≤ f * (draft a c f H sigma - d) :=
        mul_nonneg_rat (by grind) (by grind)
      grind
  · intro h
    have := mul_pos_rat _hf
      (show (0:Rat) < d - draft a c f H sigma by grind)
    grind

theorem mass_pos {a c H sigma : Rat} (_ha : 0 < a)
    (_hc : 0 < c) (_hH : 0 < H) (_hs0 : 0 ≤ sigma)
    (_hsH : sigma ≤ H) : 0 < massPerArea a c H sigma := by
  unfold massPerArea
  by_cases hs : sigma = H
  · rw [hs]; have := mul_pos_rat _hc _hH; grind
  · have h1 : 0 < a * (H - sigma) :=
      mul_pos_rat _ha (by grind)
    have h2 : 0 ≤ c * sigma :=
      mul_nonneg_rat (by grind) _hs0
    grind

theorem draft_pos {a c f H sigma : Rat} (_ha : 0 < a)
    (_hc : 0 < c) (_hf : 0 < f) (_hH : 0 < H)
    (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) :
    0 < draft a c f H sigma :=
  div_pos_of_pos (mass_pos _ha _hc _hH _hs0 _hsH) _hf

theorem crit_mass {a c f H : Rat} (_hca : c ≠ a) :
    massPerArea a c H (critWidth a c f H) = f * H := by
  unfold massPerArea critWidth; grind

theorem draft_at_crit {a c f H : Rat} (_hf : f ≠ 0)
    (_hca : c ≠ a) : draft a c f H (critWidth a c f H) = H := by
  unfold draft
  rw [crit_mass _hca]; grind

theorem crit_pos_heavy {a c f H : Rat} (_hH : 0 < H)
    (_h1 : a < f) (_h2 : f < c) :
    0 < critWidth a c f H := by
  unfold critWidth
  have hc : (0:Rat) < c - a := by grind
  rw [Rat.lt_div_iff hc]
  have := mul_pos_rat _hH (show (0:Rat) < f - a by grind)
  grind

theorem crit_lt_height_heavy {a c f H : Rat} (_hH : 0 < H)
    (_h1 : a < f) (_h2 : f < c) :
    critWidth a c f H < H := by
  unfold critWidth
  have hc : (0:Rat) < c - a := by grind
  rw [Rat.div_lt_iff hc]
  have := Rat.mul_lt_mul_of_pos_left
    (show f - a < c - a by grind) _hH
  grind

theorem draft_lt_height_iff {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (draft a c f H sigma < H ↔
      sigma < critWidth a c f H) := by
  unfold draft critWidth massPerArea
  have hc : (0:Rat) < c - a := by grind
  rw [Rat.div_lt_iff _hf, Rat.lt_div_iff hc]
  grind

theorem height_lt_draft_iff {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (H < draft a c f H sigma ↔
      critWidth a c f H < sigma) := by
  unfold draft critWidth massPerArea
  have hc : (0:Rat) < c - a := by grind
  rw [Rat.lt_div_iff _hf, Rat.div_lt_iff hc]
  grind

theorem draft_eq_height_iff {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (draft a c f H sigma = H ↔
      sigma = critWidth a c f H) := by
  constructor
  · intro h
    by_cases hne : sigma = critWidth a c f H
    · exact hne
    · exfalso
      by_cases hlt : sigma < critWidth a c f H
      · have := (draft_lt_height_iff _hf _hca).mpr hlt; grind
      · have hgt : critWidth a c f H < sigma := by grind
        have := (height_lt_draft_iff _hf _hca).mpr hgt; grind
  · intro h; rw [h]
    exact draft_at_crit (ne_zero_of_pos _hf) (by grind)

theorem reserve_pos_iff {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (0 < reserve a c f H sigma ↔
      sigma < critWidth a c f H) := by
  unfold reserve critWidth massPerArea
  have hc : (0:Rat) < c - a := by grind
  rw [Rat.lt_div_iff hc]
  grind

theorem reserve_neg_iff {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (reserve a c f H sigma < 0 ↔
      critWidth a c f H < sigma) := by
  unfold reserve critWidth massPerArea
  have hc : (0:Rat) < c - a := by grind
  rw [Rat.div_lt_iff hc]
  grind

theorem freeboard_pos_iff {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (0 < freeboard a c f H sigma ↔
      sigma < critWidth a c f H) := by
  unfold freeboard
  have h := draft_lt_height_iff (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) _hf _hca
  grind

theorem freeboard_pos_of_draft_lt {a c f H sigma : Rat}
    (_h : draft a c f H sigma < H) :
    0 < freeboard a c f H sigma := by
  unfold freeboard; grind

theorem reserve_pos_of_sigma_lt_crit {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c)
    (_h : sigma < critWidth a c f H) :
    0 < reserve a c f H sigma :=
  (reserve_pos_iff _hf _hca).mpr _h

theorem reserve_neg_of_crit_lt_sigma {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c)
    (_h : critWidth a c f H < sigma) :
    reserve a c f H sigma < 0 :=
  (reserve_neg_iff _hf _hca).mpr _h

theorem mean_lt_of_draft_lt {a c f H sigma : Rat}
    (_hf : 0 < f) (_hH : 0 < H)
    (_h : draft a c f H sigma < H) :
    meanDensity a c H sigma < f := by
  unfold meanDensity draft at *
  rw [Rat.div_lt_iff _hH, Rat.div_lt_iff _hf] at *
  grind

theorem widthOfMass_mass {a c H sigma : Rat} (_hca : c ≠ a) :
    widthOfMass a c H (massPerArea a c H sigma) = sigma := by
  unfold widthOfMass massPerArea; grind

theorem mass_widthOfMass {a c H m : Rat} (_hca : c ≠ a) :
    massPerArea a c H (widthOfMass a c H m) = m := by
  unfold widthOfMass massPerArea; grind

theorem widthOfDraft_draft {a c f H sigma : Rat}
    (_hf : f ≠ 0) (_hca : c ≠ a) :
    widthOfDraft a c f H (draft a c f H sigma) = sigma := by
  unfold widthOfDraft draft
  have h : f * (massPerArea a c H sigma / f)
      = massPerArea a c H sigma := by grind
  rw [h]; exact widthOfMass_mass _hca

theorem draft_widthOfDraft {a c f H d : Rat}
    (_hf : f ≠ 0) (_hca : c ≠ a) :
    draft a c f H (widthOfDraft a c f H d) = d := by
  unfold draft widthOfDraft
  rw [mass_widthOfMass _hca]; grind

theorem mass_injective {a c H s1 s2 : Rat} (_hca : c ≠ a)
    (_h : massPerArea a c H s1 = massPerArea a c H s2) :
    s1 = s2 := by
  unfold massPerArea at _h; grind

theorem draft_injective {a c f H s1 s2 : Rat} (_hf : f ≠ 0)
    (_hca : c ≠ a)
    (_h : draft a c f H s1 = draft a c f H s2) : s1 = s2 := by
  apply mass_injective (H := H) _hca
  have h1 := balance_draft (a := a) (c := c) (f := f) (H := H)
    (sigma := s1) _hf
  have h2 := balance_draft (a := a) (c := c) (f := f) (H := H)
    (sigma := s2) _hf
  rw [_h] at h1; grind

theorem freeboard_injective {a c f H s1 s2 : Rat}
    (_hf : f ≠ 0) (_hca : c ≠ a)
    (_h : freeboard a c f H s1 = freeboard a c f H s2) :
    s1 = s2 := by
  unfold freeboard at _h
  exact draft_injective (H := H) _hf _hca (by grind)

theorem reserve_injective {a c f H s1 s2 : Rat}
    (_hca : c ≠ a)
    (_h : reserve a c f H s1 = reserve a c f H s2) :
    s1 = s2 := by
  unfold reserve at _h
  exact mass_injective (H := H) _hca (by grind)

theorem mean_injective {a c H s1 s2 : Rat} (_hH : H ≠ 0)
    (_hca : c ≠ a)
    (_h : meanDensity a c H s1 = meanDensity a c H s2) :
    s1 = s2 := by
  unfold meanDensity at _h
  apply mass_injective (H := H) _hca
  grind

theorem mass_mono {a c H s1 s2 : Rat} (_hca : a < c)
    (_h : s1 ≤ s2) :
    massPerArea a c H s1 ≤ massPerArea a c H s2 := by
  unfold massPerArea
  have hprod : 0 ≤ (c - a) * (s2 - s1) :=
    mul_nonneg_rat (by grind) (by grind)
  grind

theorem mass_antitone {a c H s1 s2 : Rat} (_hca : c < a)
    (_h : s1 ≤ s2) :
    massPerArea a c H s2 ≤ massPerArea a c H s1 := by
  unfold massPerArea
  have hprod : 0 ≤ (a - c) * (s2 - s1) :=
    mul_nonneg_rat (by grind) (by grind)
  grind

theorem draft_mono {a c f H s1 s2 : Rat} (_hf : 0 < f)
    (_hca : a < c) (_h : s1 ≤ s2) :
    draft a c f H s1 ≤ draft a c f H s2 := by
  unfold draft
  have hm := mass_mono (a := a) (c := c) (H := H) _hca _h
  have hdiv : massPerArea a c H s1 / f
      ≤ massPerArea a c H s2 / f := by
    rw [div_le_iff_pos _hf]
    have h2 : massPerArea a c H s1
        ≤ (massPerArea a c H s2 / f) * f := by grind
    grind
  exact hdiv

theorem draft_strict_mono {a c f H s1 s2 : Rat}
    (_hf : 0 < f) (_hca : a < c) (_h : s1 < s2) :
    draft a c f H s1 < draft a c f H s2 := by
  unfold draft
  rw [Rat.div_lt_iff _hf]
  have heq : massPerArea a c H s2 / f * f
      = massPerArea a c H s2 := by grind
  rw [heq]
  unfold massPerArea
  have hprod : 0 < (c - a) * (s2 - s1) :=
    mul_pos_rat (by grind) (by grind)
  grind

theorem reserve_antitone {a c f H s1 s2 : Rat}
    (_hca : a < c) (_h : s1 ≤ s2) :
    reserve a c f H s2 ≤ reserve a c f H s1 := by
  unfold reserve
  have hm := mass_mono (a := a) (c := c) (H := H) _hca _h
  grind

theorem freeboard_antitone {a c f H s1 s2 : Rat}
    (_hf : 0 < f) (_hca : a < c) (_h : s1 ≤ s2) :
    freeboard a c f H s2 ≤ freeboard a c f H s1 := by
  unfold freeboard
  have hd := draft_mono (a := a) (c := c) (f := f) (H := H)
    _hf _hca _h
  grind

theorem cross_balance {a c f1 f2 H sigma : Rat}
    (_hf1 : 0 < f1) (_hf2 : 0 < f2) :
    f1 * draft a c f1 H sigma
      = f2 * draft a c f2 H sigma := by
  rw [balance_draft (ne_zero_of_pos _hf1),
    balance_draft (ne_zero_of_pos _hf2)]

theorem draft_antitone_fluid {a c f1 f2 H sigma : Rat}
    (_ha : 0 < a) (_hc : 0 < c) (_hf1 : 0 < f1)
    (_hH : 0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H)
    (_h : f1 < f2) :
    draft a c f2 H sigma < draft a c f1 H sigma := by
  unfold draft
  have hm := mass_pos _ha _hc _hH _hs0 _hsH
  have hf2 : 0 < f2 := by grind
  rw [Rat.div_lt_iff hf2]
  have heq : massPerArea a c H sigma / f1 * f2
      = massPerArea a c H sigma * f2 / f1 := by grind
  rw [heq, Rat.lt_div_iff _hf1]
  have hprod : massPerArea a c H sigma * f1
      < massPerArea a c H sigma * f2 :=
    Rat.mul_lt_mul_of_pos_left _h hm
  grind

theorem reserve_fluid_diff {a c f1 f2 H sigma : Rat} :
    reserve a c f2 H sigma - reserve a c f1 H sigma
      = (f2 - f1) * H := by
  unfold reserve; grind

theorem mean_eq_balance {a c f H sigma : Rat}
    (_hH : H ≠ 0) (_hf : f ≠ 0) :
    meanDensity a c H sigma
      = f * draft a c f H sigma / H := by
  unfold meanDensity
  rw [balance_draft _hf]

theorem draftStep_fixed {a c f H sigma lam : Rat}
    (_hf : f ≠ 0) :
    draftStep a c f H sigma lam (draft a c f H sigma)
      = draft a c f H sigma := by
  unfold draftStep
  rw [imbalance_draft _hf]; grind

theorem draftStep_deviation {a c f H sigma lam d : Rat}
    (_hf : f ≠ 0) :
    draftStep a c f H sigma lam d - draft a c f H sigma
      = (1 - lam) * (d - draft a c f H sigma) := by
  unfold draftStep imbalance draft; grind

theorem draftStep_imbalance {a c f H sigma lam d : Rat}
    (_hf : f ≠ 0) :
    imbalance a c f H sigma (draftStep a c f H sigma lam d)
      = (1 - lam) * imbalance a c f H sigma d := by
  unfold draftStep imbalance; grind

theorem draftStep_one {a c f H sigma d : Rat}
    (_hf : f ≠ 0) :
    draftStep a c f H sigma 1 d = draft a c f H sigma := by
  have h := draftStep_deviation (a := a) (c := c) (f := f)
    (H := H) (sigma := sigma) (lam := 1) (d := d) _hf
  grind

theorem draftStep_zero_lam {a c f H sigma d : Rat} :
    draftStep a c f H sigma 0 d = d := by
  unfold draftStep; grind

theorem widthRamp_zero (s0 delta : Rat) :
    widthRamp s0 delta 0 = s0 := by
  unfold widthRamp; grind

theorem widthRamp_succ (s0 delta : Rat) (n : Nat) :
    widthRamp s0 delta (n + 1)
      = widthRamp s0 delta n + delta := by
  unfold widthRamp
  rw [nat_cast_succ]; grind

theorem widthRamp_mono {s0 delta : Rat} (_hd : 0 ≤ delta)
    {m n : Nat} (_h : m ≤ n) :
    widthRamp s0 delta m ≤ widthRamp s0 delta n := by
  unfold widthRamp
  obtain ⟨k, hk⟩ : ∃ k : Nat, n = m + k := ⟨n - m, by omega⟩
  rw [hk]
  have hcast : ((m + k : Nat) : Rat)
      = (m : Rat) + (k : Rat) := by grind
  rw [hcast]
  have hprod : 0 ≤ (k : Rat) * delta :=
    mul_nonneg_rat (nat_cast_nonneg k) _hd
  grind

theorem draft_zero_width {a c f H sigma : Rat}
    (_h : sigma = 0) : draft a c f H sigma = a * H / f := by
  rw [_h]; unfold draft; rw [mass_zero_width]

theorem draft_full_width {a c f H sigma : Rat}
    (_h : sigma = H) : draft a c f H sigma = c * H / f := by
  rw [_h]; unfold draft; rw [mass_full_width]

theorem reserve_at_crit {a c f H : Rat} (_hca : c ≠ a) :
    reserve a c f H (critWidth a c f H) = 0 := by
  unfold reserve; rw [crit_mass _hca]; grind

theorem freeboard_at_crit {a c f H : Rat} (_hf : f ≠ 0)
    (_hca : c ≠ a) :
    freeboard a c f H (critWidth a c f H) = 0 := by
  unfold freeboard; rw [draft_at_crit _hf _hca]; grind

/-! ## Main declarations -/

theorem buoyancy_profile_exact {a c f H sigma : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf : 0 < f) (_hH : 0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (_h1 : a < f) (_h2 : f < c) (_hlt : sigma < critWidth a c f H) :
    0 < massPerArea a c H sigma ∧ 0 < draft a c f H sigma ∧ draft a c f H sigma < H ∧ 0 < freeboard a c f H sigma ∧ 0 < reserve a c f H sigma ∧ f * draft a c f H sigma = massPerArea a c H sigma ∧ meanDensity a c H sigma < f ∧ widthOfMass a c H (massPerArea a c H sigma) = sigma ∧ imbalance a c f H sigma (draft a c f H sigma) = 0 ∧ 0 < critWidth a c f H ∧ critWidth a c f H < H := by
  exact ⟨mass_pos _ha _hc _hH _hs0 _hsH, draft_pos _ha _hc _hf _hH _hs0 _hsH, (draft_lt_height_iff _hf (by grind)).mpr _hlt, freeboard_pos_of_draft_lt ((draft_lt_height_iff _hf (by grind)).mpr _hlt), reserve_pos_of_sigma_lt_crit _hf (by grind) _hlt, balance_draft (ne_zero_of_pos _hf), mean_lt_of_draft_lt _hf _hH ((draft_lt_height_iff _hf (by grind)).mpr _hlt), widthOfMass_mass (by grind), imbalance_draft (ne_zero_of_pos _hf), crit_pos_heavy _hH _h1 _h2, crit_lt_height_heavy _hH _h1 _h2⟩

theorem derived_draft_law {a c f H sigma d lam : Rat} (_hf : f ≠ 0) (_hH : H ≠ 0) (_hca : c ≠ a) :
    (f * d = massPerArea a c H sigma ↔ d = draft a c f H sigma) ∧ massPerArea a c H sigma = a * H + (c - a) * sigma ∧ meanDensity a c H sigma = a + (c - a) * sigma / H ∧ imbalance a c f H sigma d = f * (draft a c f H sigma - d) ∧ draftStep a c f H sigma lam (draft a c f H sigma) = draft a c f H sigma ∧ draftStep a c f H sigma lam d - draft a c f H sigma = (1 - lam) * (d - draft a c f H sigma) ∧ imbalance a c f H sigma (draftStep a c f H sigma lam d) = (1 - lam) * imbalance a c f H sigma d ∧ draftStep a c f H sigma 1 d = draft a c f H sigma ∧ widthOfMass a c H (massPerArea a c H sigma) = sigma ∧ draft a c f H (critWidth a c f H) = H := by
  exact ⟨balance_unique _hf, mass_eq, mean_eq _hH, imbalance_eq _hf, draftStep_fixed _hf, draftStep_deviation _hf, draftStep_imbalance _hf, draftStep_one _hf, widthOfMass_mass _hca, draft_at_crit _hf _hca⟩

theorem threshold_regime_exact {a c f H sigma : Rat} (_hf : 0 < f) (_hca : a < c) :
    (draft a c f H sigma < H ↔ sigma < critWidth a c f H) ∧ (H < draft a c f H sigma ↔ critWidth a c f H < sigma) ∧ (draft a c f H sigma = H ↔ sigma = critWidth a c f H) ∧ (0 < reserve a c f H sigma ↔ sigma < critWidth a c f H) ∧ (reserve a c f H sigma < 0 ↔ critWidth a c f H < sigma) ∧ (0 < freeboard a c f H sigma ↔ sigma < critWidth a c f H) ∧ draft a c f H (critWidth a c f H) = H := by
  exact ⟨draft_lt_height_iff _hf _hca, height_lt_draft_iff _hf _hca, draft_eq_height_iff _hf _hca, reserve_pos_iff _hf _hca, reserve_neg_iff _hf _hca, freeboard_pos_iff _hf _hca, draft_at_crit (ne_zero_of_pos _hf) (by grind)⟩

theorem width_flips_float {a c f H s1 s2 : Rat} (_hf : 0 < f) (_hH : 0 < H) (_h1 : a < f) (_h2 : f < c) (_hlt1 : s1 < critWidth a c f H) (_hlt2 : critWidth a c f H < s2) :
    draft a c f H s1 < H ∧ H < draft a c f H s2 ∧ 0 < reserve a c f H s1 ∧ reserve a c f H s2 < 0 ∧ f * draft a c f H s1 = massPerArea a c H s1 ∧ f * draft a c f H s2 = massPerArea a c H s2 ∧ 0 < critWidth a c f H ∧ critWidth a c f H < H := by
  exact ⟨(draft_lt_height_iff _hf (by grind)).mpr _hlt1, (height_lt_draft_iff _hf (by grind)).mpr _hlt2, reserve_pos_of_sigma_lt_crit _hf (by grind) _hlt1, reserve_neg_of_crit_lt_sigma _hf (by grind) _hlt2, balance_draft (ne_zero_of_pos _hf), balance_draft (ne_zero_of_pos _hf), crit_pos_heavy _hH _h1 _h2, crit_lt_height_heavy _hH _h1 _h2⟩

theorem cross_readout_consistency {a c f1 f2 H sigma : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf1 : 0 < f1) (_hf2 : 0 < f2) (_hH : 0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (_hca : c ≠ a) :
    f1 * draft a c f1 H sigma = f2 * draft a c f2 H sigma ∧ widthOfDraft a c f1 H (draft a c f1 H sigma) = sigma ∧ widthOfDraft a c f2 H (draft a c f2 H sigma) = sigma ∧ (f1 < f2 → draft a c f2 H sigma < draft a c f1 H sigma) ∧ reserve a c f2 H sigma - reserve a c f1 H sigma = (f2 - f1) * H ∧ meanDensity a c H sigma = f1 * draft a c f1 H sigma / H := by
  exact ⟨cross_balance _hf1 _hf2, widthOfDraft_draft (ne_zero_of_pos _hf1) _hca, widthOfDraft_draft (ne_zero_of_pos _hf2) _hca, fun h => draft_antitone_fluid _ha _hc _hf1 _hH _hs0 _hsH h, reserve_fluid_diff, mean_eq_balance (ne_zero_of_pos _hH) (ne_zero_of_pos _hf1)⟩

theorem width_identification {a c f H s1 s2 : Rat} (_hf : f ≠ 0) (_hH : H ≠ 0) (_hca : c ≠ a) :
    (massPerArea a c H s1 = massPerArea a c H s2 → s1 = s2) ∧ (draft a c f H s1 = draft a c f H s2 → s1 = s2) ∧ (freeboard a c f H s1 = freeboard a c f H s2 → s1 = s2) ∧ (reserve a c f H s1 = reserve a c f H s2 → s1 = s2) ∧ (meanDensity a c H s1 = meanDensity a c H s2 → s1 = s2) ∧ widthOfMass a c H (massPerArea a c H s1) = s1 ∧ widthOfDraft a c f H (draft a c f H s1) = s1 := by
  exact ⟨fun h => mass_injective _hca h, fun h => draft_injective _hf _hca h, fun h => freeboard_injective _hf _hca h, fun h => reserve_injective _hca h, fun h => mean_injective _hH _hca h, widthOfMass_mass _hca, widthOfDraft_draft _hf _hca⟩
