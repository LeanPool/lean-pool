/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# String modes as declared wave-current modes: basic spectrum

Declared model only. This project formalizes the mode arithmetic of
Joe Bolle's string paper (Zenodo DOI 10.5281/zenodo.24525944;
background main paper DOI 10.5281/zenodo.24525538, both CC BY and
distinct from this Apache-2.0 Lean source). It does NOT derive string
theory, does NOT derive the wave-current picture from a substrate
action, and does NOT claim nature uses these modes.

Declared inputs, in scaled units: a circulation loop of length `L`,
a wave speed `c`, an angular factor `w` (the paper's `2 * pi`, kept
symbolic because it is irrational), and an action unit `h` (the
paper's `hbar`). The phononic mode frequency is declared as
`modeFreq w c L n = w * c * n / L` for mode number `n`, following
the paper's `omega_n = c_s * (2 * pi * n / L)`. Every theorem is a
consequence of these declarations and of stated positivity
hypotheses; no measured value is used anywhere.

Distinct from SigmaGeometry (PR #1593, healing-length candidate)
and SectorReadout (PR #1592, density-sector readout): no sigma, no
sector mass, and no stiffness ratio `12 / 361` appears here. Greg
Partin's C19 work is distinct background credit only; nothing here
is Partin's and no C19 result is restated.
-/

namespace LeanPool.StringModes

public section

/-- Declared phononic mode frequency on a loop: `w * c * n / L`,
with `w` the declared angular factor, `c` the wave speed, `L` the
loop length, and `n` the mode number. -/
@[expose] def modeFreq (w c L n : Rat) : Rat := w * c * n / L

/-- Declared fundamental gap: the `n = 1` frequency `w * c / L`.
All phononic spacing statements are multiples of this gap. -/
@[expose] def gap (w c L : Rat) : Rat := w * c / L

/-- Declared mode energy `h * omega_n`, with `h` the declared
action unit. -/
@[expose] def modeEnergy (h w c L n : Rat) : Rat :=
  h * modeFreq w c L n

/-- Declared effective mode mass `E_n / c^2`, as in the paper:
the observer inside the medium reads energy over wave-speed
squared as mass. -/
@[expose] def modeMass (h w c L n : Rat) : Rat :=
  modeEnergy h w c L n / (c * c)

/-- Declared comparison spectrum: the bosonic-string mass-squared
law `s * (N - 1)` with declared slope factor `s` (the paper's
`4 / alpha'` closed, `1 / alpha'` open). This is a comparison
input, not a derived spectrum. -/
@[expose] def stringMassSq (s N : Rat) : Rat := s * (N - 1)

theorem modeFreq_eq_gap_mul (w c L n : Rat) :
    modeFreq w c L n = gap w c L * n := by
  unfold modeFreq gap; ring

theorem modeFreq_one (w c L : Rat) :
    modeFreq w c L 1 = gap w c L := by
  rw [modeFreq_eq_gap_mul]; ring

theorem modeFreq_zero (w c L : Rat) :
    modeFreq w c L 0 = 0 := by
  unfold modeFreq; ring

theorem gap_pos {w c L : Rat} (hw : 0 < w) (hc : 0 < c)
    (hL : 0 < L) : 0 < gap w c L := by
  unfold gap; positivity

theorem gap_ne_zero {w c L : Rat} (hw : 0 < w) (hc : 0 < c)
    (hL : 0 < L) : gap w c L ≠ 0 :=
  ne_of_gt (gap_pos hw hc hL)

theorem modeFreq_pos {w c L n : Rat} (hw : 0 < w) (hc : 0 < c)
    (hL : 0 < L) (hn : 0 < n) : 0 < modeFreq w c L n := by
  rw [modeFreq_eq_gap_mul]
  exact mul_pos (gap_pos hw hc hL) hn

/-- No massless mode on a finite loop: every positive mode number
has strictly positive frequency. A massless mode would need the
gap itself to vanish, which positivity excludes. -/
theorem no_massless_mode {w c L n : Rat} (hw : 0 < w) (hc : 0 < c)
    (hL : 0 < L) (hn : 0 < n) : modeFreq w c L n ≠ 0 :=
  ne_of_gt (modeFreq_pos hw hc hL hn)

theorem modeFreq_strictMono {w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) {m n : Rat} (h : m < n) :
    modeFreq w c L m < modeFreq w c L n := by
  rw [modeFreq_eq_gap_mul, modeFreq_eq_gap_mul]
  exact mul_lt_mul_of_pos_left h (gap_pos hw hc hL)

theorem modeFreq_injective {w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) {m n : Rat}
    (h : modeFreq w c L m = modeFreq w c L n) : m = n := by
  rw [modeFreq_eq_gap_mul, modeFreq_eq_gap_mul] at h
  exact mul_left_cancel₀ (gap_ne_zero hw hc hL) h

/-- Constant phononic spacing: successive modes differ by exactly
the fundamental gap, independent of mode number. -/
theorem modeFreq_spacing (w c L n : Rat) :
    modeFreq w c L (n + 1) - modeFreq w c L n = gap w c L := by
  rw [modeFreq_eq_gap_mul, modeFreq_eq_gap_mul]; ring

theorem modeFreq_spacing_pos {w c L n : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) :
    0 < modeFreq w c L (n + 1) - modeFreq w c L n := by
  rw [modeFreq_spacing]; exact gap_pos hw hc hL

/-- Mode ratio law: `omega_n / omega_1 = n` exactly. This ratio is
the cleanest observable of the declared model: it needs no
knowledge of `w`, `c`, or `L`. -/
theorem modeFreq_ratio {w c L n : Rat} (hw : 0 < w) (hc : 0 < c)
    (hL : 0 < L) :
    modeFreq w c L n / modeFreq w c L 1 = n := by
  rw [modeFreq_eq_gap_mul, modeFreq_one]
  field_simp [gap_ne_zero hw hc hL]

theorem modeFreq_two_ratio {w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) :
    modeFreq w c L 2 / modeFreq w c L 1 = 2 :=
  modeFreq_ratio hw hc hL

theorem modeFreq_three_ratio {w c L : Rat} (hw : 0 < w)
    (hc : 0 < c) (hL : 0 < L) :
    modeFreq w c L 3 / modeFreq w c L 1 = 3 :=
  modeFreq_ratio hw hc hL

theorem modeEnergy_pos {h w c L n : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (hn : 0 < n) :
    0 < modeEnergy h w c L n :=
  mul_pos hh (modeFreq_pos hw hc hL hn)

theorem modeEnergy_spacing (h w c L n : Rat) :
    modeEnergy h w c L (n + 1) - modeEnergy h w c L n
      = h * gap w c L := by
  unfold modeEnergy
  rw [← mul_sub, modeFreq_spacing]

theorem modeMass_eq {h w c L n : Rat} (hc : 0 < c) :
    modeMass h w c L n = h * w * n / (c * L) := by
  unfold modeMass modeEnergy modeFreq
  field_simp

/-- Linear mass law: phononic mode mass is proportional to mode
number, `M_n = (h * w / (c * L)) * n`, the paper's
`M_n = (hbar * 2 * pi / (c_s * L)) * n`. -/
theorem modeMass_linear {h w c L n : Rat} (hc : 0 < c) :
    modeMass h w c L n = (h * w / (c * L)) * n := by
  rw [modeMass_eq hc]; ring

theorem modeMass_pos {h w c L n : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (hn : 0 < n) :
    0 < modeMass h w c L n := by
  unfold modeMass
  exact div_pos (modeEnergy_pos hh hw hc hL hn)
    (mul_pos hc hc)

/-- No tachyon in the declared spectrum: mass-squared of every
positive mode is strictly positive, unlike the declared string
comparison at level zero. -/
theorem modeMassSq_pos {h w c L n : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (hn : 0 < n) :
    0 < modeMass h w c L n * modeMass h w c L n :=
  mul_pos (modeMass_pos hh hw hc hL hn)
    (modeMass_pos hh hw hc hL hn)

theorem modeMassSq_quadratic {h w c L n : Rat} (hc : 0 < c) :
    modeMass h w c L n * modeMass h w c L n
      = (h * w / (c * L)) * (h * w / (c * L)) * (n * n) := by
  rw [modeMass_linear hc]; ring

theorem modeMass_ratio {h w c L n : Rat} (hh : 0 < h)
    (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) :
    modeMass h w c L n / modeMass h w c L 1 = n := by
  rw [modeMass_linear hc, modeMass_linear hc]
  have hne : h * w / (c * L) ≠ 0 := by
    apply div_ne_zero (mul_ne_zero (ne_of_gt hh) (ne_of_gt hw))
    exact mul_ne_zero (ne_of_gt hc) (ne_of_gt hL)
  field_simp

theorem stringMassSq_zero_level {s : Rat} (hs : 0 < s) :
    stringMassSq s 0 < 0 := by
  unfold stringMassSq; linarith [hs]

theorem stringMassSq_one_level (s : Rat) :
    stringMassSq s 1 = 0 := by
  unfold stringMassSq; ring

theorem stringMassSq_spacing (s N : Rat) :
    stringMassSq s (N + 1) - stringMassSq s N = s := by
  unfold stringMassSq; ring

theorem stringMassSq_pos_of_level_gt_one {s N : Rat}
    (hs : 0 < s) (hN : 1 < N) : 0 < stringMassSq s N := by
  unfold stringMassSq
  exact mul_pos hs (by linarith)

theorem gap_antitone_length {w c L₁ L₂ : Rat} (hw : 0 < w)
    (hc : 0 < c) (h₁ : 0 < L₁) (h : L₁ < L₂) :
    gap w c L₂ < gap w c L₁ := by
  unfold gap
  exact div_lt_div_of_pos_left (mul_pos hw hc) h₁ h

theorem gap_mono_speed {w c₁ c₂ L : Rat} (hw : 0 < w)
    (hL : 0 < L) (h : c₁ < c₂) :
    gap w c₁ L < gap w c₂ L := by
  unfold gap
  apply div_lt_div_of_pos_right _ hL
  exact mul_lt_mul_of_pos_left h hw

theorem gap_double_length (w c L : Rat) :
    gap w c (2 * L) = gap w c L / 2 := by
  unfold gap; ring

theorem gap_double_speed (w c L : Rat) :
    gap w (2 * c) L = 2 * gap w c L := by
  unfold gap; ring

/-- Homogeneity: scaling speed and length by the same factor
leaves every mode frequency unchanged. The spectrum sees the
ratio `c / L`, not either quantity alone. -/
theorem modeFreq_scale_cancel {w c L n t : Rat} (ht : t ≠ 0) :
    modeFreq w (t * c) (t * L) n = modeFreq w c L n := by
  unfold modeFreq; field_simp

theorem modeFreq_length_inv {w c L n t : Rat} (ht : t ≠ 0) :
    modeFreq w c (t * L) n = modeFreq w c L n / t := by
  unfold modeFreq; field_simp

theorem modeFreq_speed_mul (w c L n t : Rat) :
    modeFreq w (t * c) L n = t * modeFreq w c L n := by
  unfold modeFreq; ring

/-- Length recovery: a measured gap and declared `w`, `c` recover
the loop length uniquely, `L = w * c / gap`. -/
theorem length_of_gap {w c L : Rat} (hw : 0 < w) (hc : 0 < c)
    (hL : 0 < L) : w * c / gap w c L = L := by
  unfold gap; field_simp

theorem gap_eq_iff_length_eq {w c L₁ L₂ : Rat} (hw : 0 < w)
    (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    gap w c L₁ = gap w c L₂ ↔ L₁ = L₂ := by
  constructor
  · intro h
    have e₁ := length_of_gap hw hc h₁
    have e₂ := length_of_gap hw hc h₂
    rw [h] at e₁; rw [← e₁, e₂]
  · intro h; rw [h]

/-- Non-universality, exact form: two loops of different lengths
at the same declared speed have different gaps. A universal,
length-independent spacing is impossible in this declared model
unless the lengths agree. -/
theorem gap_ne_of_length_ne {w c L₁ L₂ : Rat} (hw : 0 < w)
    (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h : L₁ ≠ L₂) :
    gap w c L₁ ≠ gap w c L₂ := by
  intro hg
  exact h ((gap_eq_iff_length_eq hw hc h₁ h₂).mp hg)

end

end LeanPool.StringModes
