/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
/-! # Fabry-Perot interface: peak pinned, trough rises

Known relation, stated plainly: a Fabry-Perot etalon
has Airy transmission one over one plus the
coefficient of finesse times the squared sine of
half the phase difference. Transmission is exactly
one at resonance, falls to its trough one over one
plus the coefficient at antiresonance, and crosses
half maximum exactly where coefficient times squared
sine equals one, so a half-maximum crossing inside
the phase range exists exactly when the coefficient
is at least one. The Fabry-Perot record is cited
qualitatively only; no measured value is used
anywhere, and no DOI is asserted for it in this
package. The squared sine is a declared phase load
`s` in the unit interval. Candidate: an interface of
width sigma against scale H softens the sharp
coefficient F to F times H over H plus sigma.

Discriminator: width cannot touch the peak. The
resonance transmission stays exactly one at every
width, while the trough rises, the contrast falls,
and the half-maximum crossing dies exactly past the
critical width H times F minus one: past it the
whole fringe sits above half maximum. A pinned peak
with a rising trough is the readout.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Airy
relation and the specified dynamics. No values are
assigned and no data is invented. Greg D. Partin's
C19 foundation is credited distinctly in the card
and formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; no root and no floating point.
-/

public section
/-! ## Rational helpers -/

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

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

theorem sq_pos {a : Rat} (ha : 0 < a) : 0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]; exact Rat.mul_pos ha ha

theorem sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  by_cases ha : 0 ≤ a
  · have e : a ^ 2 = a * a := by grind
    rw [e]; exact Rat.mul_nonneg ha ha
  · have e : a ^ 2 = (-a) * (-a) := by grind
    rw [e]; exact Rat.mul_nonneg (by grind) (by grind)

theorem sq_lt_sq {a b : Rat} (ha : 0 < a) (h : a < b) :
    a ^ 2 < b ^ 2 := by
  have h1 : 0 < (b - a) * (b + a) :=
    Rat.mul_pos (by grind) (by grind)
  have e1 : a ^ 2 = a * a := by grind
  have e2 : b ^ 2 = b * b := by grind
  grind

theorem sq_le_sq {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  by_cases ha0 : a = 0
  · have hb : 0 ≤ b := by grind
    have e : b ^ 2 = b * b := by grind
    have hbsq : 0 ≤ b ^ 2 := sq_nonneg b
    have easq : a ^ 2 = 0 := by grind
    grind
  · by_cases hb : a = b
    · grind
    · have hlt := sq_lt_sq (a := a) (b := b) (by grind) (by grind)
      grind

/-! ## Candidate definitions -/

/-- Effective coefficient of finesse: sharp coefficient
`F` softened by width `sigma` against scale `H`. -/
@[expose] def effF (F H sigma : Rat) : Rat :=
  F * H / (H + sigma)
/-- Airy transmission at coefficient `a` and declared
squared-sine phase load `s`. -/
@[expose] def airy (a s : Rat) : Rat := 1 / (1 + a * s)
/-- Transmission of the candidate etalon. -/
@[expose] def transmit (F H sigma s : Rat) : Rat :=
  airy (effF F H sigma) s
/-- Sharp transmission at coefficient `F`. -/
@[expose] def sharpTrans (F s : Rat) : Rat := airy F s
/-- Trough readout: transmission at antiresonance,
phase load one. -/
@[expose] def trough (F H sigma : Rat) : Rat :=
  transmit F H sigma 1
/-- Fringe contrast, peak minus trough over peak plus
trough, with peak pinned at one. -/
@[expose] def contrast (F H sigma : Rat) : Rat :=
  effF F H sigma / (2 + effF F H sigma)
/-- Phase load at half maximum. -/
@[expose] def halfS (F H sigma : Rat) : Rat :=
  1 / effF F H sigma
/-- Critical width: past it the half-maximum crossing
leaves the phase range and the fringe sits above
half maximum. -/
@[expose] def critSigma (F H : Rat) : Rat := H * (F - 1)
/-- Half-maximum margin: effective coefficient minus
one; sign is exactly the crossing regime. -/
@[expose] def halfMargin (F H sigma : Rat) : Rat :=
  effF F H sigma - 1
/-- Width recovered from a transmission readout `t`
at phase load `s`. -/
@[expose] def recSigma (F H s t : Rat) : Rat :=
  H * (F * s * t / (1 - t) - 1)
/-- Coefficient recovered from a transmission readout
`t` at phase load `s`. -/
@[expose] def coeffOf (s t : Rat) : Rat := (1 - t) / (s * t)
/-- Reciprocal transmission, affine in phase load. -/
@[expose] def invTrans (F H sigma s : Rat) : Rat :=
  1 + effF F H sigma * s

theorem effF_pos {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) : 0 < effF F H sigma := by
  unfold effF
  exact div_pos_of_pos (Rat.mul_pos hF hH) (by grind)

theorem effF_zero {F H : Rat} (hH : 0 < H) :
    effF F H 0 = F := by
  unfold effF
  have e : H ≠ 0 := by grind
  grind

theorem effF_le {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) : effF F H sigma ≤ F := by
  unfold effF
  rw [div_le_iff_of_pos (by grind : (0 : Rat) < H + sigma)]
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ F by grind) hs
  grind

theorem effF_lt {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 < sigma) : effF F H sigma < F := by
  unfold effF
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < H + sigma)]
  have h := Rat.mul_pos hF hs
  grind

theorem effF_strictAnti_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    effF F H b < effF F H a := by
  unfold effF
  rw [div_lt_div_of_pos (by grind : (0 : Rat) < H + b)
    (by grind : (0 : Rat) < H + a)]
  have h1 := Rat.mul_pos hF hH
  have h2 : F * H * (H + a) < F * H * (H + b) := by
    have h3 := Rat.mul_pos h1 (show (0 : Rat) < b - a by grind)
    grind
  grind

theorem effF_anti_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    effF F H b ≤ effF F H a := by
  by_cases hab : a = b
  · grind
  · have hlt := effF_strictAnti_sigma hF hH ha
      (show a < b by grind)
    grind

theorem effF_inj_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : effF F H a = effF F H b) : a = b := by
  by_cases hab : a < b
  · have hlt := effF_strictAnti_sigma hF hH ha hab
    grind
  · by_cases hba : b < a
    · have hlt := effF_strictAnti_sigma hF hH hb hba
      grind
    · grind

theorem effF_eq_one_iff {F H sigma : Rat} (_hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effF F H sigma = 1 ↔ sigma = critSigma F H := by
  unfold effF critSigma
  have h1 : (0 : Rat) < H + sigma := by grind
  constructor
  · intro h
    have e : F * H = H + sigma := by
      have h2 : F * H / (H + sigma) * (H + sigma)
          = 1 * (H + sigma) := by rw [h]
      have e1 : (H + sigma) ≠ 0 := by grind
      grind
    grind
  · intro h
    have e1 : (H + sigma) ≠ 0 := by grind
    grind

theorem effF_ge_one_iff {F H sigma : Rat} (_hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 ≤ effF F H sigma ↔ sigma ≤ critSigma F H := by
  unfold effF critSigma
  have h1 : (0 : Rat) < H + sigma := by grind
  rw [le_div_iff_of_pos h1]
  constructor <;> intro h <;> grind

theorem effF_lt_one_iff {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effF F H sigma < 1 ↔ critSigma F H < sigma := by
  have h := effF_ge_one_iff hF hH hs
  grind

theorem halfMargin_sign {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    (0 < halfMargin F H sigma ↔ sigma < critSigma F H)
      ∧ (halfMargin F H sigma = 0
        ↔ sigma = critSigma F H)
      ∧ (halfMargin F H sigma < 0
        ↔ critSigma F H < sigma) := by
  unfold halfMargin
  have h1 := effF_ge_one_iff hF hH hs
  have h2 := effF_eq_one_iff hF hH hs
  have h3 := effF_lt_one_iff hF hH hs
  refine ⟨⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => h2.mp (by grind), fun h => by
      have h4 := h2.mpr h; grind⟩,
    ⟨fun h => h3.mp (by grind), fun h => by
      have h4 := h3.mpr h; grind⟩⟩
  · by_cases hc : sigma < critSigma F H
    · exact hc
    · by_cases heq : sigma = critSigma F H
      · have h4 := h2.mpr heq; grind
      · have hlt : effF F H sigma < 1 := h3.mpr (by grind)
        grind
  · by_cases hc : 0 < effF F H sigma - 1
    · exact hc
    · have hle : effF F H sigma ≤ 1 := by grind
      by_cases heq : effF F H sigma = 1
      · have h4 := h2.mp heq; grind
      · have hlt : effF F H sigma < 1 := by grind
        have h5 := h3.mp hlt
        grind

theorem airy_pos {a s : Rat} (ha : 0 < a) (hs : 0 ≤ s) :
    0 < airy a s := by
  unfold airy
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
  exact div_pos_of_pos (by grind) (by grind)

theorem airy_le_one {a s : Rat} (ha : 0 < a) (hs : 0 ≤ s) :
    airy a s ≤ 1 := by
  unfold airy
  rw [div_le_iff_of_pos (by
    have h := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
    grind : (0 : Rat) < 1 + a * s)]
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
  grind

theorem airy_zero_s {a : Rat} : airy a 0 = 1 := by
  unfold airy; grind

theorem airy_eq_one_iff {a s : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) : airy a s = 1 ↔ s = 0 := by
  unfold airy
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
  have e : (1 + a * s) ≠ 0 := by grind
  constructor
  · intro heq
    have h2 : a * s = 0 := by grind
    by_cases hc : s = 0
    · exact hc
    · have h3 := Rat.mul_pos ha (show (0 : Rat) < s by grind)
      grind
  · intro heq; rw [heq]; grind

theorem airy_lt_one_iff {a s : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) : airy a s < 1 ↔ 0 < s := by
  have h1 := airy_le_one ha hs
  have h2 := airy_eq_one_iff ha hs
  constructor
  · intro h
    by_cases hc : 0 < s
    · exact hc
    · have heq : s = 0 := by grind
      have h3 := h2.mpr heq
      grind
  · intro h
    by_cases hc : airy a s < 1
    · exact hc
    · have heq : airy a s = 1 := by grind
      have h3 := h2.mp heq
      grind

theorem airy_strictAnti_s {a s v : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) (h : s < v) : airy a v < airy a s := by
  unfold airy
  have h1 : (0 : Rat) < 1 + a * v := by
    have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind)
      (show (0 : Rat) ≤ v by grind)
    grind
  have h2 : (0 : Rat) < 1 + a * s := by
    have h3 := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
    grind
  rw [div_lt_div_of_pos h1 h2]
  have h3 := Rat.mul_pos ha (show (0 : Rat) < v - s by grind)
  grind

theorem airy_anti_s {a s v : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) (h : s ≤ v) : airy a v ≤ airy a s := by
  by_cases hsv : s = v
  · grind
  · have hlt := airy_strictAnti_s ha hs (show s < v by grind)
    grind

theorem airy_strictAnti_a {a b s : Rat} (ha : 0 < a)
    (hs : 0 < s) (h : a < b) : airy b s < airy a s := by
  unfold airy
  have hb : 0 < b := by grind
  have h1 : (0 : Rat) < 1 + b * s := by
    have h2 := Rat.mul_pos hb hs; grind
  have h2 : (0 : Rat) < 1 + a * s := by
    have h3 := Rat.mul_pos ha hs; grind
  rw [div_lt_div_of_pos h1 h2]
  have h3 := Rat.mul_pos hs (show (0 : Rat) < b - a by grind)
  grind

theorem airy_anti_a {a b s : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) (h : a ≤ b) : airy b s ≤ airy a s := by
  by_cases hab : a = b
  · grind
  · by_cases hs0 : s = 0
    · rw [hs0]; unfold airy; grind
    · have hlt := airy_strictAnti_a ha (show 0 < s by grind)
        (show a < b by grind)
      grind

theorem airy_eq_iff_a {a b s : Rat} (ha : 0 < a)
    (hb : 0 < b) (hs : 0 < s) :
    airy a s = airy b s ↔ a = b := by
  constructor
  · intro h
    by_cases hab : a < b
    · have hlt := airy_strictAnti_a ha hs hab; grind
    · by_cases hba : b < a
      · have hlt := airy_strictAnti_a hb hs hba; grind
      · grind
  · intro h; rw [h]

theorem airy_half_iff {a s : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) : airy a s = 1 / 2 ↔ a * s = 1 := by
  unfold airy
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
  have e : (1 + a * s) ≠ 0 := by grind
  constructor <;> intro heq <;> grind

theorem airy_le_half_iff {a s : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) : airy a s ≤ 1 / 2 ↔ 1 ≤ a * s := by
  unfold airy
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ a by grind) hs
  rw [div_le_iff_of_pos (by grind : (0 : Rat) < 1 + a * s)]
  constructor <;> intro heq <;> grind

theorem airy_gt_half_iff {a s : Rat} (ha : 0 < a)
    (hs : 0 ≤ s) : 1 / 2 < airy a s ↔ a * s < 1 := by
  have h := airy_le_half_iff ha hs
  grind

theorem transmit_pos {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s) :
    0 < transmit F H sigma s :=
  airy_pos (effF_pos hF hH hs) hv

theorem transmit_le_one {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s) :
    transmit F H sigma s ≤ 1 :=
  airy_le_one (effF_pos hF hH hs) hv

theorem transmit_peak {F H sigma : Rat} :
    transmit F H sigma 0 = 1 := airy_zero_s

theorem transmit_eq_one_iff {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s) :
    transmit F H sigma s = 1 ↔ s = 0 :=
  airy_eq_one_iff (effF_pos hF hH hs) hv

theorem transmit_lt_one_iff {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s) :
    transmit F H sigma s < 1 ↔ 0 < s :=
  airy_lt_one_iff (effF_pos hF hH hs) hv

theorem transmit_sharp {F H s : Rat} (hH : 0 < H) :
    transmit F H 0 s = sharpTrans F s := by
  unfold transmit sharpTrans
  rw [effF_zero hH]

theorem trough_eq {F H sigma : Rat} :
    trough F H sigma = 1 / (1 + effF F H sigma) := by
  unfold trough transmit airy; grind

theorem trough_pos {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < trough F H sigma :=
  transmit_pos hF hH hs (by grind)

theorem trough_lt_one {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    trough F H sigma < 1 := by
  unfold trough
  exact (transmit_lt_one_iff hF hH hs (by grind)).mpr (by grind)

theorem trough_sharp {F H : Rat} (hH : 0 < H) :
    trough F H 0 = 1 / (1 + F) := by
  rw [trough_eq, effF_zero hH]

theorem contrast_eq {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    contrast F H sigma
      = (1 - trough F H sigma) / (1 + trough F H sigma) := by
  have he := effF_pos hF hH hs
  rw [trough_eq]
  unfold contrast
  have e1 : (1 + effF F H sigma) ≠ 0 := by grind
  have e2 : (2 + effF F H sigma) ≠ 0 := by grind
  grind

theorem contrast_pos {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < contrast F H sigma := by
  unfold contrast
  exact div_pos_of_pos (effF_pos hF hH hs)
    (by have := effF_pos hF hH hs; grind)

theorem contrast_lt_one {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    contrast F H sigma < 1 := by
  unfold contrast
  have he := effF_pos hF hH hs
  rw [Rat.div_lt_iff (by grind : (0 : Rat)
    < 2 + effF F H sigma)]
  grind

theorem contrast_strictAnti_sigma {F H a b : Rat}
    (hF : 0 < F) (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    contrast F H b < contrast F H a := by
  unfold contrast
  have hea := effF_pos hF hH ha
  have heb := effF_pos hF hH (by grind : (0 : Rat) ≤ b)
  have hlt := effF_strictAnti_sigma hF hH ha h
  rw [div_lt_div_of_pos (by grind : (0 : Rat)
      < 2 + effF F H b) (by grind : (0 : Rat)
      < 2 + effF F H a)]
  have h1 : effF F H b * 2 < effF F H a * 2 := by grind
  grind

theorem contrast_anti_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    contrast F H b ≤ contrast F H a := by
  by_cases hab : a = b
  · grind
  · have hlt := contrast_strictAnti_sigma hF hH ha
      (show a < b by grind)
    grind

theorem halfS_pos {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) : 0 < halfS F H sigma := by
  unfold halfS
  exact div_pos_of_pos (by grind) (effF_pos hF hH hs)

theorem halfS_eq {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    halfS F H sigma = (H + sigma) / (F * H) := by
  unfold halfS effF
  have e1 : (H + sigma) ≠ 0 := by grind
  have e2 : F * H ≠ 0 := by
    have := Rat.mul_pos hF hH; grind
  grind

theorem transmit_halfS {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transmit F H sigma (halfS F H sigma) = 1 / 2 := by
  unfold transmit halfS
  have he := effF_pos hF hH hs
  have hhalf : (0 : Rat) ≤ 1 / effF F H sigma := by
    have hpos := div_pos_of_pos (show (0 : Rat) < 1 by grind) he
    grind
  exact (airy_half_iff he hhalf).mpr (by
    have e : effF F H sigma ≠ 0 := by grind
    grind)

theorem halfS_le_one_iff {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    halfS F H sigma ≤ 1 ↔ sigma ≤ critSigma F H := by
  unfold halfS
  have he := effF_pos hF hH hs
  rw [div_le_iff_of_pos he]
  have h := effF_ge_one_iff hF hH hs
  constructor <;> intro hle
  · exact h.mp (by grind)
  · have h2 := h.mpr hle; grind

theorem halfS_strictMono_sigma {F H a b : Rat}
    (hF : 0 < F) (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    halfS F H a < halfS F H b := by
  rw [halfS_eq hF hH ha, halfS_eq hF hH (by grind)]
  rw [div_lt_div_of_pos (by
      have := Rat.mul_pos hF hH; grind : (0 : Rat) < F * H)
    (by have := Rat.mul_pos hF hH; grind : (0 : Rat)
      < F * H)]
  have h1 := Rat.mul_pos hF hH
  have h2 : (H + a) * (F * H) < (H + b) * (F * H) := by
    have h3 := Rat.mul_pos h1 (show (0 : Rat) < b - a by grind)
    grind
  grind

theorem invTrans_eq {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s) :
    invTrans F H sigma s = 1 / transmit F H sigma s := by
  unfold invTrans transmit airy
  have he := effF_pos hF hH hs
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ effF F H sigma
    by grind) hv
  have e : (1 + effF F H sigma * s) ≠ 0 := by grind
  grind

theorem coeffOf_transmit {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 < s) :
    coeffOf s (transmit F H sigma s) = effF F H sigma := by
  unfold coeffOf transmit airy
  have he := effF_pos hF hH hs
  have h := Rat.mul_pos he hv
  have e1 : (1 + effF F H sigma * s) ≠ 0 := by grind
  have e2 : s * (1 / (1 + effF F H sigma * s)) ≠ 0 := by
    have hpos : 0 < s * (1 / (1 + effF F H sigma * s)) :=
      Rat.mul_pos hv (div_pos_of_pos (by grind) (by grind))
    grind
  grind

theorem recSigma_transmit {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 < s) :
    recSigma F H s (transmit F H sigma s) = sigma := by
  unfold recSigma transmit airy effF
  have he : 0 < F * H / (H + sigma) :=
    div_pos_of_pos (Rat.mul_pos hF hH) (by grind)
  have h := Rat.mul_pos he hv
  have e1 : (H + sigma) ≠ 0 := by grind
  have e2 : (1 + F * H / (H + sigma) * s) ≠ 0 := by grind
  have e3 : (1 - 1 / (1 + F * H / (H + sigma) * s)) ≠ 0 := by
    have hlt : 1 / (1 + F * H / (H + sigma) * s) < 1 := by
      rw [Rat.div_lt_iff (by grind : (0 : Rat)
        < 1 + F * H / (H + sigma) * s)]
      grind
    grind
  grind

theorem recSigma_trough {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recSigma F H 1 (trough F H sigma) = sigma := by
  unfold trough
  exact recSigma_transmit hF hH hs (by grind)

theorem transmit_recSigma {F H s t : Rat} (hF : 0 < F)
    (hH : 0 < H) (hv : 0 < s) (ht0 : 0 < t) (ht1 : t < 1) :
    transmit F H (recSigma F H s t) s = t := by
  unfold transmit airy effF recSigma
  have e1 : (1 - t) ≠ 0 := by grind
  have e2 : t ≠ 0 := by grind
  have e3 : (H + H * (F * s * t / (1 - t) - 1)) ≠ 0 := by
    have hpos : 0 < H * (F * s * t / (1 - t)) := by
      apply Rat.mul_pos hH
      apply div_pos_of_pos _ (by grind)
      exact Rat.mul_pos (Rat.mul_pos hF hv) ht0
    grind
  grind

theorem trough_recSigma {F H t : Rat} (hF : 0 < F)
    (hH : 0 < H) (ht0 : 0 < t) (ht1 : t < 1) :
    trough F H (recSigma F H 1 t) = t := by
  unfold trough
  exact transmit_recSigma hF hH (by grind) ht0 ht1

theorem recSigma_nonneg_iff {F H s t : Rat} (hF : 0 < F)
    (hH : 0 < H) (hv : 0 < s) (_ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ recSigma F H s t ↔ sharpTrans F s ≤ t := by
  unfold recSigma sharpTrans airy
  have hFs := Rat.mul_pos hF hv
  constructor
  · intro h
    have h2 : 1 ≤ F * s * t / (1 - t) := by
      by_cases hc : 1 ≤ F * s * t / (1 - t)
      · exact hc
      · have h3 : F * s * t / (1 - t) - 1 < 0 := by grind
        have h4 := Rat.mul_pos hH
          (show (0 : Rat) < -(F * s * t / (1 - t) - 1) by grind)
        grind
    rw [le_div_iff_of_pos (by grind : (0 : Rat) < 1 - t)] at h2
    rw [div_le_iff_of_pos (by
      have h3 := Rat.mul_pos hF hv; grind : (0 : Rat)
      < 1 + F * s)]
    grind
  · intro h
    rw [div_le_iff_of_pos (by
      have h3 := Rat.mul_pos hF hv; grind : (0 : Rat)
      < 1 + F * s)] at h
    have h2 : 1 ≤ F * s * t / (1 - t) := by
      rw [le_div_iff_of_pos (by grind : (0 : Rat) < 1 - t)]
      grind
    have h3 := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
      (show (0 : Rat) ≤ F * s * t / (1 - t) - 1 by grind)
    grind

theorem recSigma_strictMono_t {F H s t u : Rat}
    (hF : 0 < F) (hH : 0 < H) (hv : 0 < s)
    (_ht0 : 0 < t) (ht1 : t < 1) (hu1 : u < 1)
    (h : t < u) :
    recSigma F H s t < recSigma F H s u := by
  unfold recSigma
  have hFs := Rat.mul_pos hF hv
  have h1 : F * s * t / (1 - t) < F * s * u / (1 - u) := by
    rw [div_lt_div_of_pos (by grind : (0 : Rat) < 1 - t)
      (by grind : (0 : Rat) < 1 - u)]
    have h2 : F * s * t * (1 - u) < F * s * u * (1 - t) := by
      have h3 := Rat.mul_pos hFs (show (0 : Rat) < u - t by grind)
      grind
    grind
  have h2 := Rat.mul_pos hH
    (show (0 : Rat) < (F * s * u / (1 - u) - 1)
      - (F * s * t / (1 - t) - 1) by grind)
  grind

theorem recSigma_mono_t {F H s t u : Rat} (hF : 0 < F)
    (hH : 0 < H) (hv : 0 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (hu1 : u < 1) (h : t ≤ u) :
    recSigma F H s t ≤ recSigma F H s u := by
  by_cases htu : t = u
  · grind
  · have hlt := recSigma_strictMono_t hF hH hv ht0 ht1 hu1
      (show t < u by grind)
    grind

theorem transmit_strictMono_sigma {F H a b s : Rat}
    (hF : 0 < F) (hH : 0 < H) (ha : 0 ≤ a) (h : a < b)
    (hv : 0 < s) : transmit F H a s < transmit F H b s := by
  unfold transmit
  exact airy_strictAnti_a (effF_pos hF hH (by grind)) hv
    (effF_strictAnti_sigma hF hH ha h)

theorem transmit_mono_sigma {F H a b s : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) (hv : 0 ≤ s) :
    transmit F H a s ≤ transmit F H b s := by
  unfold transmit
  exact airy_anti_a (effF_pos hF hH (by grind)) hv
    (effF_anti_sigma hF hH ha h)

theorem trough_strictMono_sigma {F H a b : Rat}
    (hF : 0 < F) (hH : 0 < H) (ha : 0 ≤ a) (h : a < b) :
    trough F H a < trough F H b := by
  unfold trough
  exact transmit_strictMono_sigma hF hH ha h (by grind)

theorem trough_mono_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    trough F H a ≤ trough F H b := by
  unfold trough
  exact transmit_mono_sigma hF hH ha h (by grind)

theorem transmit_gt_sharp {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 < sigma) (hv : 0 < s) :
    sharpTrans F s < transmit F H sigma s := by
  rw [← transmit_sharp hH]
  exact transmit_strictMono_sigma hF hH (by grind) hs hv

theorem transmit_eq_sharp_iff {F H sigma s : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hv : 0 ≤ s) :
    transmit F H sigma s = sharpTrans F s
      ↔ sigma = 0 ∨ s = 0 := by
  constructor
  · intro h
    by_cases hs0 : sigma = 0
    · exact Or.inl hs0
    · by_cases hv0 : s = 0
      · exact Or.inr hv0
      · have hgt := transmit_gt_sharp hF hH
          (show 0 < sigma by grind) (show 0 < s by grind)
        grind
  · intro h
    rcases h with hs0 | hv0
    · rw [hs0]; exact transmit_sharp hH
    · rw [hv0]; unfold sharpTrans; exact transmit_peak.trans
        (airy_zero_s).symm

theorem transmit_strictAnti_s {F H sigma s v : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hv : 0 ≤ s) (h : s < v) :
    transmit F H sigma v < transmit F H sigma s :=
  airy_strictAnti_s (effF_pos hF hH hs) hv h

theorem transmit_anti_s {F H sigma s v : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s)
    (h : s ≤ v) : transmit F H sigma v ≤ transmit F H sigma s :=
  airy_anti_s (effF_pos hF hH hs) hv h

theorem transmit_half_iff {F H sigma s : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hv : 0 ≤ s) :
    transmit F H sigma s = 1 / 2 ↔ s = halfS F H sigma := by
  unfold transmit halfS
  have he := effF_pos hF hH hs
  rw [airy_half_iff he hv]
  constructor
  · intro h
    have e : effF F H sigma ≠ 0 := by grind
    grind
  · intro h
    rw [h]
    have e : effF F H sigma ≠ 0 := by grind
    grind

theorem trough_le_half_iff {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    trough F H sigma ≤ 1 / 2 ↔ sigma ≤ critSigma F H := by
  unfold trough transmit
  have he := effF_pos hF hH hs
  rw [airy_le_half_iff he (by grind)]
  have h := effF_ge_one_iff hF hH hs
  constructor <;> intro hle
  · exact h.mp (by grind)
  · have h2 := h.mpr hle; grind

theorem trough_gt_half_iff {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 / 2 < trough F H sigma ↔ critSigma F H < sigma := by
  have h := trough_le_half_iff hF hH hs
  grind

/-! ## Main declarations -/

theorem airy_profile_exact {F H sigma s : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hv : 0 ≤ s) (hv1 : s ≤ 1) :
    0 < transmit F H sigma s
      ∧ transmit F H sigma s ≤ 1
      ∧ transmit F H sigma 0 = 1
      ∧ trough F H sigma = 1 / (1 + effF F H sigma)
      ∧ contrast F H sigma
        = (1 - trough F H sigma) / (1 + trough F H sigma)
      ∧ recSigma F H 1 (trough F H sigma) = sigma
      ∧ transmit F H sigma (halfS F H sigma) = 1 / 2
      ∧ invTrans F H sigma s = 1 / transmit F H sigma s
      ∧ trough F H sigma ≤ transmit F H sigma s := by
  refine ⟨transmit_pos hF hH hs hv,
    transmit_le_one hF hH hs hv, transmit_peak, trough_eq,
    contrast_eq hF hH hs, recSigma_trough hF hH hs,
    transmit_halfS hF hH hs, invTrans_eq hF hH hs hv, ?_⟩
  unfold trough
  exact transmit_anti_s hF hH hs hv hv1

theorem peak_trough_regime_exact {F H sigma : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (∀ s : Rat, 0 ≤ s →
      (transmit F H sigma s = 1 ↔ s = 0))
      ∧ trough F H sigma < 1
      ∧ ((∃ s : Rat, 0 ≤ s ∧ s ≤ 1
          ∧ transmit F H sigma s = 1 / 2)
        ↔ sigma ≤ critSigma F H)
      ∧ (trough F H sigma ≤ 1 / 2
        ↔ sigma ≤ critSigma F H)
      ∧ (1 / 2 < trough F H sigma
        ↔ critSigma F H < sigma)
      ∧ (halfS F H sigma ≤ 1 ↔ sigma ≤ critSigma F H) := by
  refine ⟨fun s hv => transmit_eq_one_iff hF hH hs hv,
    trough_lt_one hF hH hs, ⟨fun h => ?_, fun h => ?_⟩,
    trough_le_half_iff hF hH hs,
    trough_gt_half_iff hF hH hs,
    halfS_le_one_iff hF hH hs⟩
  · obtain ⟨s, hv, hv1, heq⟩ := h
    have hseq : s = halfS F H sigma :=
      (transmit_half_iff hF hH hs hv).mp heq
    have hle : halfS F H sigma ≤ 1 := by grind
    exact (halfS_le_one_iff hF hH hs).mp hle
  · refine ⟨halfS F H sigma,
      by have := halfS_pos hF hH hs; grind,
      (halfS_le_one_iff hF hH hs).mpr h,
      transmit_halfS hF hH hs⟩

theorem width_raises_trough {F H sigma s : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 < sigma)
    (hv : 0 < s) :
    transmit F H sigma 0 = transmit F H 0 0
      ∧ trough F H 0 < trough F H sigma
      ∧ contrast F H sigma < contrast F H 0
      ∧ effF F H sigma < F
      ∧ sharpTrans F s < transmit F H sigma s
      ∧ (critSigma F H < sigma ∨ sigma ≤ critSigma F H) := by
  refine ⟨by rw [transmit_peak, transmit_peak],
    trough_strictMono_sigma hF hH (by grind) hs,
    contrast_strictAnti_sigma hF hH (by grind) hs,
    effF_lt hF hH hs, transmit_gt_sharp hF hH hs hv, ?_⟩
  by_cases h : sigma ≤ critSigma F H
  · exact Or.inr h
  · exact Or.inl (by grind)

theorem cross_readout_consistency
    {F1 H1 F2 H2 sigma s v : Rat}
    (hF1 : 0 < F1) (hH1 : 0 < H1) (hF2 : 0 < F2)
    (hH2 : 0 < H2) (hs : 0 ≤ sigma) (hv : 0 < s)
    (hw : 0 < v) :
    recSigma F1 H1 1 (trough F1 H1 sigma) = sigma
      ∧ recSigma F2 H2 1 (trough F2 H2 sigma) = sigma
      ∧ recSigma F1 H1 s (transmit F1 H1 sigma s)
        = recSigma F1 H1 v (transmit F1 H1 sigma v)
      ∧ coeffOf s (transmit F1 H1 sigma s)
        = coeffOf v (transmit F1 H1 sigma v)
      ∧ coeffOf s (transmit F1 H1 sigma s)
        = effF F1 H1 sigma := by
  refine ⟨recSigma_trough hF1 hH1 hs,
    recSigma_trough hF2 hH2 hs, ?_, ?_,
    coeffOf_transmit hF1 hH1 hs hv⟩
  · rw [recSigma_transmit hF1 hH1 hs hv,
      recSigma_transmit hF1 hH1 hs hw]
  · rw [coeffOf_transmit hF1 hH1 hs hv,
      coeffOf_transmit hF1 hH1 hs hw]

theorem width_identification {F H sigma t s : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hv : 0 < s) (ht0 : 0 < t) (ht1 : t < 1) :
    recSigma F H 1 (trough F H sigma) = sigma
      ∧ trough F H (recSigma F H 1 t) = t
      ∧ transmit F H (recSigma F H s t) s = t
      ∧ (0 ≤ recSigma F H s t ↔ sharpTrans F s ≤ t)
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (transmit F H a s = transmit F H b s ↔ a = b))
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (trough F H a = trough F H b ↔ a = b)) := by
  refine ⟨recSigma_trough hF hH hs,
    trough_recSigma hF hH ht0 ht1,
    transmit_recSigma hF hH hv ht0 ht1,
    recSigma_nonneg_iff hF hH hv ht0 ht1, ?_, ?_⟩
  · intro a b ha hb
    constructor
    · intro h
      unfold transmit at h
      have heq : effF F H a = effF F H b :=
        (airy_eq_iff_a (effF_pos hF hH ha)
          (effF_pos hF hH hb) hv).mp h
      exact effF_inj_sigma hF hH ha hb heq
    · intro h; rw [h]
  · intro a b ha hb
    constructor
    · intro h
      unfold trough at h
      have heq : effF F H a = effF F H b := by
        unfold transmit at h
        exact (airy_eq_iff_a (effF_pos hF hH ha)
          (effF_pos hF hH hb) (by grind)).mp h
      exact effF_inj_sigma hF hH ha hb heq
    · intro h; rw [h]

theorem monotonicity_exact {F H sigma s v t u : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hv : 0 ≤ s) (hw : s < v) (ht0 : 0 < t)
    (ht1 : t < 1) (hu1 : u < 1) (htu : t < u)
    (hsp : 0 < s) :
    transmit F H sigma v < transmit F H sigma s
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          transmit F H a s < transmit F H b s)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          contrast F H b < contrast F H a)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          halfS F H a < halfS F H b)
      ∧ recSigma F H s t < recSigma F H s u
      ∧ effF F H sigma ≤ F := by
  refine ⟨transmit_strictAnti_s hF hH hs hv hw,
    fun a b ha hab =>
      transmit_strictMono_sigma hF hH ha hab hsp,
    fun a b ha hab =>
      contrast_strictAnti_sigma hF hH ha hab,
    fun a b ha hab => halfS_strictMono_sigma hF hH ha hab,
    recSigma_strictMono_t hF hH hsp ht0 ht1 hu1 htu,
    effF_le hF hH hs⟩
