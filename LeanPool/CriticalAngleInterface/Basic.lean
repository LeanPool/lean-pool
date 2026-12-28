/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

import LeanPool.ScaleBridge.Impedance
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Critical angle interface: width moves the feasibility threshold

Known relation, stated plainly: Snell's law at a
boundary between two media, carried here in sine
form. With declared index ratio `r` (incident index
over transmitted index) and declared incident sine
`s`, the sharp transmitted sine is `r * s`, and
transmission is feasible exactly when that does not
exceed one; past the critical sine there is no
transmitted ray and reflection is total. The
refraction record (Snell 1621; Descartes 1637,
La Dioptrique) is cited qualitatively only; no
measured value is used anywhere.
Candidate: the sector density is read through an
interface of width sigma at declared scale `H`, so
the effective index ratio is softened by
`H / (H + sigma)`, the transmitted sine falls below
sharp, the critical sine rises above sharp, and at
width past the exact elimination threshold every
incident sine transmits: total internal reflection
is removed by width alone. Distinct from
BounceInterface (reflection amplitude),
CasimirInterfaceGap (boundary force), and
LocalClockInterface (clock rate): here the readout
is a feasibility threshold, and whether a
transmitted ray exists at all is the discriminator.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Snell
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
sines are carried as declared rational inputs, no
trigonometry, root, or floating point.
-/

namespace LeanPool.CriticalAngleInterface

public section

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

/-! ## Candidate definitions -/

/-- Softening factor at declared scale and width. -/
@[expose] def soft (H sigma : Rat) : Rat := H / (H + sigma)

/-- Hesitance share held back by the width. -/
@[expose] def hes (H sigma : Rat) : Rat := sigma / (H + sigma)

/-- Effective index ratio through the interface. -/
@[expose] def effRatio (r H sigma : Rat) : Rat :=
  r * soft H sigma

/-- Sharp transmitted sine: index ratio times incident
sine, the known Snell relation. -/
@[expose] def sharpSine (r s : Rat) : Rat := r * s

/-- Candidate transmitted sine through the width. -/
@[expose] def transSine (r H sigma s : Rat) : Rat :=
  effRatio r H sigma * s

/-- Feasibility margin: one minus transmitted sine.
Nonnegative exactly when transmission is feasible. -/
@[expose] def margin (r H sigma s : Rat) : Rat :=
  1 - transSine r H sigma s

/-- Sharp feasibility margin. -/
@[expose] def sharpMargin (r s : Rat) : Rat := 1 - r * s

/-- Critical incident sine: transmission feasible at
and below it, total internal reflection above it. -/
@[expose] def critSine (r H sigma : Rat) : Rat :=
  (H + sigma) / (r * H)

/-- Sharp critical sine. -/
@[expose] def sharpCrit (r : Rat) : Rat := 1 / r

/-- Elimination width: at and past it every incident
sine transmits. -/
@[expose] def elimWidth (H r : Rat) : Rat := H * (r - 1)

/-- Width recovered from a transmitted-sine readout. -/
@[expose] def recoveredWidth (r H s t : Rat) : Rat :=
  H * (r * s / t - 1)

/-- Index ratio recovered from a readout. -/
@[expose] def recoveredRatio (H sigma s t : Rat) : Rat :=
  t * (H + sigma) / (H * s)

/-- Incident sine recovered from a readout. -/
@[expose] def recoveredSine (r H sigma t : Rat) : Rat :=
  t * (H + sigma) / (r * H)

/-- Incident-sine ramp: declared start plus one
declared increment per step. -/
@[expose] def ramp (s0 delta : Rat) : Nat → Rat
  | 0 => s0
  | n + 1 => ramp s0 delta n + delta

/-- Accumulated transmitted sine over ramp steps. -/
@[expose] def rampSum (r H sigma s0 delta : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => rampSum r H sigma s0 delta n
      + transSine r H sigma (ramp s0 delta n)

/-! ## Softening and transmitted sine -/

theorem soft_def (H sigma : Rat) :
    soft H sigma = H / (H + sigma) := rfl

theorem hes_def (H sigma : Rat) :
    hes H sigma = sigma / (H + sigma) := rfl

theorem transSine_eq (r H sigma s : Rat) :
    transSine r H sigma s = r * H * s / (H + sigma) := by
  simp only [transSine, effRatio, soft]
  grind

theorem soft_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < soft H sigma := by
  rw [soft_def]
  exact div_pos hH (by grind)

theorem soft_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soft H sigma ≤ 1 := by
  rw [soft_def, div_le_iff₀ (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soft H sigma < 1 := by
  rw [soft_def, Rat.div_lt_iff (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_add_hes {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : soft H sigma + hes H sigma = 1 := by
  simp only [soft, hes]
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem hes_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : 0 < hes H sigma := by
  rw [hes_def]
  exact div_pos hs (by grind)

theorem hes_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : hes H sigma < 1 := by
  rw [hes_def, Rat.div_lt_iff (by grind : (0:Rat) < H + sigma)]
  grind

theorem soft_half {H : Rat} (hH : 0 < H) :
    soft H H = 1 / 2 := by
  simp only [soft]
  have hne : H ≠ 0 := by grind
  grind

theorem soft_zero_width {H : Rat} (hH : 0 < H) :
    soft H 0 = 1 := by
  simp only [soft]
  have hne : H ≠ 0 := by grind
  grind

theorem effRatio_pos {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < effRatio r H sigma :=
  Rat.mul_pos hr (soft_pos hH hs)

theorem effRatio_lt {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) :
    effRatio r H sigma < r := by
  have h := soft_lt_one hH hs
  have h2 := Rat.mul_lt_mul_of_pos_left h hr
  simp only [effRatio]
  grind

theorem effRatio_le {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effRatio r H sigma ≤ r := by
  have h := soft_le_one hH hs
  have h2 := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ r)
  simp only [effRatio]
  grind

theorem transSine_pos {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s) :
    0 < transSine r H sigma s :=
  Rat.mul_pos (effRatio_pos hr hH hs) hsin

theorem transSine_nonneg {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 ≤ s) :
    0 ≤ transSine r H sigma s :=
  Rat.mul_nonneg (by grind [effRatio_pos hr hH hs]) hsin

theorem transSine_lt_sharp {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (hsin : 0 < s) :
    transSine r H sigma s < sharpSine r s := by
  have h := effRatio_lt hr hH hs
  have h2 := Rat.mul_lt_mul_of_pos_right h hsin
  simp only [transSine, sharpSine]
  grind

theorem transSine_le_sharp {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 ≤ s) :
    transSine r H sigma s ≤ sharpSine r s := by
  have h := effRatio_le hr hH hs
  have h2 := Rat.mul_le_mul_of_nonneg_right h hsin
  simp only [transSine, sharpSine]
  grind

theorem transSine_zero_width {r H s : Rat} (hH : 0 < H) :
    transSine r H 0 s = sharpSine r s := by
  simp only [transSine, effRatio, sharpSine, soft_zero_width hH]
  grind

theorem transSine_zero_sine (r H sigma : Rat) :
    transSine r H sigma 0 = 0 := by
  simp only [transSine]
  grind

theorem margin_gt_sharp {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) (hsin : 0 < s) :
    sharpMargin r s < margin r H sigma s := by
  have h := transSine_lt_sharp hr hH hs hsin
  simp only [margin, sharpMargin, sharpSine] at *
  grind

theorem margin_exact {r H sigma s : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    margin r H sigma s
      = sharpMargin r s + r * s * hes H sigma := by
  have hne : H + sigma ≠ 0 := by grind
  simp only [margin, sharpMargin, hes, transSine_eq]
  grind

theorem transSine_mono_ratio {r1 r2 H sigma s : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s)
    (h : r1 < r2) :
    transSine r1 H sigma s < transSine r2 H sigma s := by
  have hsoft := soft_pos hH hs
  simp only [transSine, effRatio]
  have h2 : r1 * soft H sigma < r2 * soft H sigma :=
    Rat.mul_lt_mul_of_pos_right h hsoft
  have h3 := Rat.mul_lt_mul_of_pos_right h2 hsin
  grind

theorem transSine_anti_width {r H s1 s2 s : Rat}
    (hr : 0 < r) (hH : 0 < H) (h1 : 0 ≤ s1)
    (h : s1 < s2) (hsin : 0 < s) :
    transSine r H s2 s < transSine r H s1 s := by
  rw [transSine_eq, transSine_eq,
    div_lt_div_iff₀ (by grind) (by grind)]
  have hnum : 0 < r * H * s := by
    apply Rat.mul_pos (Rat.mul_pos hr hH) hsin
  have h2 := Rat.mul_lt_mul_of_pos_left
    (show H + s1 < H + s2 by grind) hnum
  grind

theorem transSine_eq_width {r H s1 s2 s : Rat}
    (hr : 0 < r) (hH : 0 < H) (h1 : 0 ≤ s1)
    (h2 : 0 ≤ s2) (hsin : 0 < s)
    (h : transSine r H s1 s = transSine r H s2 s) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := transSine_anti_width hr hH h1 hlt hsin
    grind
  · by_cases hgt : s2 < s1
    · have := transSine_anti_width hr hH h2 hgt hsin
      grind
    · grind

theorem transSine_eq_sine {r H sigma s1 s2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : transSine r H sigma s1
      = transSine r H sigma s2) : s1 = s2 := by
  have hpos := effRatio_pos hr hH hs
  simp only [transSine] at h
  have hne : effRatio r H sigma ≠ 0 := by grind
  grind

theorem transSine_eq_ratio {r1 r2 H sigma s : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s)
    (h : transSine r1 H sigma s
      = transSine r2 H sigma s) : r1 = r2 := by
  by_cases hlt : r1 < r2
  · have := transSine_mono_ratio hH hs hsin hlt
    grind
  · by_cases hgt : r2 < r1
    · have := transSine_mono_ratio hH hs hsin hgt
      grind
    · grind

/-! ## Feasibility threshold -/

theorem critSine_pos {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < critSine r H sigma := by
  simp only [critSine]
  exact div_pos (by grind)
    (Rat.mul_pos hr hH)

theorem transSine_at_crit {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma (critSine r H sigma) = 1 := by
  rw [transSine_eq]
  simp only [critSine]
  have h1 : H + sigma ≠ 0 := by grind
  have hpos : 0 < r * H := Rat.mul_pos hr hH
  have h2 : r * H ≠ 0 := by grind
  grind

theorem feasible_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma s ≤ 1 ↔ s ≤ critSine r H sigma := by
  rw [transSine_eq, div_le_iff₀ (by grind : (0:Rat) < H + sigma)]
  simp only [critSine]
  rw [le_div_iff₀ (Rat.mul_pos hr hH)]
  constructor <;> intro h <;> grind

theorem feasible_lt_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma s < 1 ↔ s < critSine r H sigma := by
  rw [transSine_eq, Rat.div_lt_iff (by grind : (0:Rat) < H + sigma)]
  simp only [critSine]
  rw [Rat.lt_div_iff (Rat.mul_pos hr hH)]
  constructor <;> intro h <;> grind

theorem feasible_eq_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma s = 1 ↔ s = critSine r H sigma := by
  rw [← transSine_at_crit hr hH hs]
  exact ⟨transSine_eq_sine hr hH hs, congrArg (transSine r H sigma)⟩

theorem margin_nonneg_iff {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ margin r H sigma s ↔ s ≤ critSine r H sigma := by
  have h := feasible_iff hr hH hs (s := s)
  simp only [margin]
  constructor <;> intro hh <;> grind

theorem critSine_gt_sharp {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) :
    sharpCrit r < critSine r H sigma := by
  simp only [sharpCrit, critSine]
  rw [div_lt_div_iff₀ hr (Rat.mul_pos hr hH)]
  have h2 : 0 < r * sigma := Rat.mul_pos hr hs
  grind

theorem critSine_ge_sharp {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    sharpCrit r ≤ critSine r H sigma := by
  by_cases h : sigma = 0
  · rw [h]
    simp only [sharpCrit, critSine]
    have h1 : r ≠ 0 := by grind
    have h2 : H ≠ 0 := by grind
    grind
  · have := critSine_gt_sharp hr hH (by grind : (0:Rat) < sigma)
    grind

theorem critSine_mono_width {r H s1 s2 : Rat} (hr : 0 < r)
    (hH : 0 < H) (h : s1 < s2) :
    critSine r H s1 < critSine r H s2 := by
  simp only [critSine]
  rw [div_lt_div_iff₀ (Rat.mul_pos hr hH)
    (Rat.mul_pos hr hH)]
  have hpos : 0 < r * H := Rat.mul_pos hr hH
  have h2 := Rat.mul_lt_mul_of_pos_right
    (show H + s1 < H + s2 by grind) hpos
  grind

theorem critSine_anti_ratio {r1 r2 H sigma : Rat}
    (h1 : 0 < r1) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : r1 < r2) :
    critSine r2 H sigma < critSine r1 H sigma := by
  simp only [critSine]
  rw [div_lt_div_iff₀ (Rat.mul_pos (by grind : (0:Rat) < r2) hH)
    (Rat.mul_pos h1 hH)]
  have hnum : 0 < H + sigma := by grind
  have h2 : r1 * H < r2 * H :=
    Rat.mul_lt_mul_of_pos_right h hH
  have h3 := Rat.mul_lt_mul_of_pos_left h2 hnum
  grind

theorem critSine_eq_width {r H s1 s2 : Rat} (hr : 0 < r)
    (hH : 0 < H) (h : critSine r H s1 = critSine r H s2) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := critSine_mono_width hr hH hlt
    grind
  · by_cases hgt : s2 < s1
    · have := critSine_mono_width hr hH hgt
      grind
    · grind

theorem critSine_ratio_sharp {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) :
    critSine r H sigma / sharpCrit r = (H + sigma) / H := by
  simp only [critSine, sharpCrit]
  have h1 : r ≠ 0 := by grind
  have h2 : H ≠ 0 := by grind
  grind

/-! ## Elimination threshold -/

theorem elim_iff {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) :
    1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma := by
  simp only [critSine, elimWidth]
  rw [le_div_iff₀ (Rat.mul_pos hr hH)]
  constructor <;> intro h <;> grind

theorem elim_lt_iff {r H sigma : Rat} (hr : 0 < r)
    (hH : 0 < H) :
    critSine r H sigma < 1 ↔ sigma < elimWidth H r := by
  have h := elim_iff (sigma := sigma) hr hH
  constructor <;> intro hh <;> grind

theorem all_transmit_of_elim {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (helim : elimWidth H r ≤ sigma) (hsin : s ≤ 1) :
    transSine r H sigma s ≤ 1 := by
  have hcrit : (1:Rat) ≤ critSine r H sigma :=
    (elim_iff hr hH).mpr helim
  exact (feasible_iff hr hH hs).mpr (by grind)

theorem exists_reflect_of_below_elim {r H sigma : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hbelow : sigma < elimWidth H r) :
    1 < transSine r H sigma 1 := by
  have hcrit : critSine r H sigma < 1 :=
    (elim_lt_iff hr hH).mpr hbelow
  by_cases hle : transSine r H sigma 1 ≤ 1
  · have h2 := (feasible_iff hr hH hs).mp hle
    grind
  · grind

theorem elimWidth_pos {H r : Rat} (hH : 0 < H)
    (hr : 1 < r) : 0 < elimWidth H r := by
  simp only [elimWidth]
  exact Rat.mul_pos hH (by grind)

theorem elimWidth_nonpos {H r : Rat} (hH : 0 < H)
    (hr : r ≤ 1) : elimWidth H r ≤ 0 := by
  simp only [elimWidth]
  exact mul_nonpos_of_nonneg_of_nonpos (by grind) (by grind)

/-! ## Ratios and closure -/

theorem transSine_ratio {r H sigma s1 s2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < s1) :
    transSine r H sigma s2 / transSine r H sigma s1
      = s2 / s1 := by
  rw [transSine_eq, transSine_eq]
  have h1' : r * H * s1 ≠ 0 := by
    have hpos := Rat.mul_pos (Rat.mul_pos hr hH) h1
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem transSine_closure {r H sigma s1 s2 s3 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) :
    (transSine r H sigma s2 / transSine r H sigma s1)
      * (transSine r H sigma s3 / transSine r H sigma s2)
      * (transSine r H sigma s1 / transSine r H sigma s3)
      = 1 := by
  rw [transSine_ratio hr hH hs h1,
    transSine_ratio hr hH hs h2,
    transSine_ratio hr hH hs h3]
  have e1 : s1 ≠ 0 := by grind
  have e2 : s2 ≠ 0 := by grind
  have e3 : s3 ≠ 0 := by grind
  grind

theorem margin_diff_exact (r H sigma s1 s2 : Rat) :
    margin r H sigma s2 - margin r H sigma s1
      = -(effRatio r H sigma * (s2 - s1)) := by
  simp only [margin, transSine]
  grind

theorem transSine_diff_exact (r H sigma s1 s2 : Rat) :
    transSine r H sigma s2 - transSine r H sigma s1
      = effRatio r H sigma * (s2 - s1) := by
  simp only [transSine]
  grind

/-! ## Identification -/

/-- Express the readout at a larger width using its dimensionless increment over
the effective scale at the reference width. -/
theorem transSine_shifted_load {r H base x s : Rat}
    (hH : 0 < H) (hbase : 0 ≤ base) (hx : base ≤ x) :
    transSine r H x s =
      transSine r H base s / (1 + (x - base) / (H + base)) := by
  have base_ne : H + base ≠ 0 := by grind
  have x_ne : H + x ≠ 0 := by grind
  have denominator : 1 + (x - base) / (H + base) = (H + x) / (H + base) := by
    field_simp [base_ne]
    ring
  rw [denominator, transSine_eq, transSine_eq]
  field_simp [base_ne, x_ne]

theorem recoveredWidth_at {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s) :
    recoveredWidth r H s (transSine r H sigma s) = sigma := by
  have sharp : transSine r H 0 s = r * s := by
    simp [transSine, effRatio, soft_zero_width hH]
  have normalized : transSine r H sigma s = (r * s) / (1 + sigma / H) := by
    simpa only [sharp, sub_zero, add_zero] using
      transSine_shifted_load (r := r) (s := s) hH le_rfl hs
  have denominator : 1 + sigma / H ≠ 0 := by
    have nonnegative := div_nonneg hs hH.le
    grind
  have response : r * s / (1 + sigma / H) ≠ 0 := by
    rw [← normalized]
    exact (transSine_pos hr hH hs hsin).ne'
  have load := ScaleBridge.observedLoad_of_attenuation denominator response
  rw [← normalized] at load
  change H * ScaleBridge.observedLoad (r * s) (transSine r H sigma s) = sigma
  rw [load, mul_comm, div_mul_cancel₀ _ hH.ne']

theorem recoveredRatio_at {r H sigma s : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) (hsin : 0 < s) :
    recoveredRatio H sigma s (transSine r H sigma s) = r := by
  rw [transSine_eq]
  simp only [recoveredRatio]
  have h1 : H * s ≠ 0 := by
    have hpos := Rat.mul_pos hH hsin
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem recoveredSine_at {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    recoveredSine r H sigma (transSine r H sigma s) = s := by
  rw [transSine_eq]
  simp only [recoveredSine]
  have h1 : r * H ≠ 0 := by
    have hpos := Rat.mul_pos hr hH
    grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

/-! ## Readout threshold in width -/

theorem transSine_lt_iff_width {r H sigma s Y : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hY : 0 < Y) :
    transSine r H sigma s < Y ↔ H * (r * s / Y - 1) < sigma := by
  have shared : H * (r * s / Y) = r * H * s / Y := by
    rw [mul_div_assoc]
    ring
  rw [transSine_eq, Rat.div_lt_iff (by grind : (0 : Rat) < H + sigma)]
  constructor
  · intro h
    have bound : r * H * s / Y < H + sigma := by
      rw [Rat.div_lt_iff hY]
      grind
    grind
  · intro h
    have bound : r * H * s / Y < H + sigma := by grind
    rw [Rat.div_lt_iff hY] at bound
    grind

theorem transSine_eq_iff_width {r H sigma s Y : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hY : 0 < Y) :
    transSine r H sigma s = Y
      ↔ sigma = H * (r * s / Y - 1) := by
  constructor
  · intro h
    have h2 := recoveredWidth_at hr hH hs hsin
    rw [h] at h2
    simp only [recoveredWidth] at h2
    grind
  · intro h
    have h2 : transSine r H sigma s
        = transSine r H (H * (r * s / Y - 1)) s := by
      rw [h]
    rw [h2, transSine_eq]
    have hY' : Y ≠ 0 := by grind
    have hH' : H ≠ 0 := by grind
    have h3 : H + H * (r * s / Y - 1) = H * (r * s) / Y := by
      grind
    rw [h3]
    have h4 : H * (r * s) ≠ 0 := by
      have hpos := Rat.mul_pos hH (Rat.mul_pos hr hsin)
      grind
    grind

/-! ## Main declarations -/

theorem softening_exact {r H sigma s : Rat} (hr : 0 < r)
    (hH : 0 < H) (hs : 0 < sigma) (hsin : 0 < s) :
    0 < soft H sigma ∧ soft H sigma < 1
      ∧ 0 < hes H sigma ∧ hes H sigma < 1
      ∧ soft H sigma + hes H sigma = 1
      ∧ soft H H = 1 / 2
      ∧ effRatio r H sigma < r
      ∧ transSine r H sigma s < sharpSine r s
      ∧ sharpMargin r s < margin r H sigma s
      ∧ margin r H sigma s
          = sharpMargin r s + r * s * hes H sigma := by
  refine ⟨soft_pos hH (by grind), soft_lt_one hH hs,
    hes_pos hH hs, hes_lt_one hH (by grind),
    soft_add_hes hH (by grind), soft_half hH,
    effRatio_lt hr hH hs,
    transSine_lt_sharp hr hH hs hsin,
    margin_gt_sharp hr hH hs hsin,
    margin_exact hH (by grind)⟩

theorem feasibility_threshold {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma) :
    transSine r H sigma (critSine r H sigma) = 1
      ∧ (transSine r H sigma s ≤ 1
          ↔ s ≤ critSine r H sigma)
      ∧ (transSine r H sigma s < 1
          ↔ s < critSine r H sigma)
      ∧ (transSine r H sigma s = 1
          ↔ s = critSine r H sigma)
      ∧ (0 ≤ margin r H sigma s
          ↔ s ≤ critSine r H sigma)
      ∧ 0 < critSine r H sigma := by
  refine ⟨transSine_at_crit hr hH hs,
    feasible_iff hr hH hs, feasible_lt_iff hr hH hs,
    feasible_eq_iff hr hH hs, margin_nonneg_iff hr hH hs,
    critSine_pos hr hH hs⟩

theorem critical_sine_ordering {r H sigma s1 s2 r2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (h12 : s1 < s2) (hr2 : r < r2) :
    sharpCrit r < critSine r H sigma
      ∧ critSine r H s1 < critSine r H s2
      ∧ critSine r2 H sigma < critSine r H sigma
      ∧ (∀ a b : Rat, critSine r H a = critSine r H b → a = b)
      ∧ critSine r H sigma / sharpCrit r
          = (H + sigma) / H := by
  refine ⟨critSine_gt_sharp hr hH hs,
    critSine_mono_width hr hH h12,
    critSine_anti_ratio hr hH (by grind) hr2,
    fun _ _ => critSine_eq_width hr hH,
    critSine_ratio_sharp hr hH⟩

theorem elimination_threshold {r H sigma s : Rat}
    (hr : 1 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : s ≤ 1) :
    (1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma)
      ∧ (critSine r H sigma < 1 ↔ sigma < elimWidth H r)
      ∧ 0 < elimWidth H r
      ∧ (elimWidth H r ≤ sigma
          → transSine r H sigma s ≤ 1)
      ∧ (sigma < elimWidth H r
          → 1 < transSine r H sigma 1) := by
  refine ⟨elim_iff (by grind) hH,
    elim_lt_iff (by grind) hH, elimWidth_pos hH hr,
    fun h => all_transmit_of_elim (by grind) hH hs h hsin,
    fun h => exists_reflect_of_below_elim (by grind) hH hs h⟩

theorem ratio_closure_exact {r H sigma s1 s2 s3 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) :
    transSine r H sigma s2 / transSine r H sigma s1
        = s2 / s1
      ∧ (transSine r H sigma s2 / transSine r H sigma s1)
          * (transSine r H sigma s3
              / transSine r H sigma s2)
          * (transSine r H sigma s1
              / transSine r H sigma s3) = 1
      ∧ transSine r H sigma s2 - transSine r H sigma s1
          = effRatio r H sigma * (s2 - s1)
      ∧ margin r H sigma s2 - margin r H sigma s1
          = -(effRatio r H sigma * (s2 - s1)) := by
  refine ⟨transSine_ratio hr hH hs h1,
    transSine_closure hr hH hs h1 h2 h3,
    transSine_diff_exact r H sigma s1 s2,
    margin_diff_exact r H sigma s1 s2⟩

theorem width_identification {r H sigma s : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) :
    recoveredWidth r H s (transSine r H sigma s) = sigma
      ∧ recoveredRatio H sigma s
          (transSine r H sigma s) = r
      ∧ recoveredSine r H sigma
          (transSine r H sigma s) = s
      ∧ (∀ x y : Rat, 0 ≤ x → 0 ≤ y
          → transSine r H x s = transSine r H y s
          → x = y) := by
  refine ⟨recoveredWidth_at hr hH hs hsin,
    recoveredRatio_at hH hs hsin,
    recoveredSine_at hr hH hs,
    fun x y hx hy h =>
      transSine_eq_width hr hH hx hy hsin h⟩

theorem readout_threshold {r H sigma s Y : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hY : 0 < Y) :
    (transSine r H sigma s < Y
        ↔ H * (r * s / Y - 1) < sigma)
      ∧ (transSine r H sigma s = Y
          ↔ sigma = H * (r * s / Y - 1))
      ∧ (transSine r H sigma s ≤ 1
          ↔ s ≤ critSine r H sigma) := by
  refine ⟨transSine_lt_iff_width hH hs hY,
    transSine_eq_iff_width hr hH hs hsin hY,
    feasible_iff hr hH hs⟩

end

end LeanPool.CriticalAngleInterface
