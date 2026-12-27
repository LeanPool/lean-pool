/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StringModes.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Real enclosures for declared mode ratios

Declared model only. Frequency and mass ratios that involve a
square root are stated over the reals with explicit rational
enclosures proved by squaring endpoints; no rational is asserted
to square to `2` or `3`. The string comparison law predicts
mass ratio `sqrt 2` between levels `3` and `2` (mass-squared
ratio `2`), while the declared phononic law predicts mass ratio
exactly `3 / 2`; the enclosure separates them. At the declared
Bogoliubov crossover with unit declared coefficients, the real
frequency is `sqrt 2`, enclosed in `(1414 / 1000, 1415 / 1000)`.
All coefficients are declared; nothing is measured.
-/

namespace LeanPool.StringModes

public section

/-- Real square root of two, the string-comparison mass ratio
between levels 3 and 2 under the declared comparison law. -/
@[expose] noncomputable def sqrtTwo : Real := Real.sqrt 2

theorem sqrtTwo_sq : sqrtTwo * sqrtTwo = 2 := by
  unfold sqrtTwo
  exact Real.mul_self_sqrt (by norm_num)

theorem sqrtTwo_pos : 0 < sqrtTwo := by
  unfold sqrtTwo
  exact Real.sqrt_pos.mpr (by norm_num)

theorem sqrtTwo_enclosure :
    1414 / 1000 < sqrtTwo ∧ sqrtTwo < 1415 / 1000 := by
  unfold sqrtTwo
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0 : Real) ≤ 1414 / 1000)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num : (0 : Real) < 1415 / 1000)]
    norm_num

/-- Separation: the phononic mass ratio `3 / 2` lies strictly
above the string-comparison ratio `sqrt 2`, with exact margin
more than `85 / 1000`. The two declared laws are separated by a
rational band, not merely unequal. -/
theorem phononic_ratio_above_string_ratio :
    sqrtTwo + 85 / 1000 < 3 / 2 := by
  have h := sqrtTwo_enclosure.2
  linarith

theorem sqrtThree_enclosure :
    1732 / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0 : Real) ≤ 1732 / 1000)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num : (0 : Real) < 1733 / 1000)]
    norm_num

/-- String-comparison mass ratio between levels 4 and 2 is
`sqrt 3` (mass-squared ratio `3`); phononic ratio is exactly
`2`. Enclosure separates them by more than `267 / 1000`. -/
theorem phononic_ratio2_above_string_ratio :
    Real.sqrt 3 + 267 / 1000 < 2 := by
  have h := sqrtThree_enclosure.2
  linarith

/-- Real Bogoliubov frequency at declared unit coefficients and
unit wavenumber: `sqrt (bogoliubovSq 1 1 1) = sqrt 2`, with the
same rational enclosure. The rational frequency-squared value
comes from `Spectrum`; the root is real. -/
theorem bogoliubov_unit_freq_enclosure :
    1414 / 1000
      < Real.sqrt ((bogoliubovSq 1 1 1 : Rat) : Real)
    ∧ Real.sqrt ((bogoliubovSq 1 1 1 : Rat) : Real)
      < 1415 / 1000 := by
  have hval : bogoliubovSq 1 1 1 = 2 := by
    unfold bogoliubovSq; norm_num
  rw [hval]
  have hcast : ((2 : Rat) : Real) = 2 := by norm_num
  rw [hcast]
  exact sqrtTwo_enclosure

theorem sqrtTwo_ne_rational_band {q : Real}
    (hq : q ≤ 1414 / 1000 ∨ 1415 / 1000 ≤ q) :
    sqrtTwo ≠ q := by
  intro h
  rcases hq with hq | hq
  · have := sqrtTwo_enclosure.1; linarith
  · have := sqrtTwo_enclosure.2; linarith

end

end LeanPool.StringModes
