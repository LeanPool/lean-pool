/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two-aperture identification for a rational light profile

The cumulative aperture model has total luminosity `l` and squared
half-light radius `s`. The fraction enclosed at squared aperture radius
`a` is `a / (a + s)`. Two calibrated readings at distinct positive
apertures recover both parameters. This models a separate rational family
from the projected brightness cutoff.
-/

namespace LeanPool

namespace AgcDarkGalaxy

public section

/-- Enclosed light for the rational aperture profile. -/
@[expose] def enclosedLight (l s a : Rat) : Rat := l * a / (a + s)

private theorem enclosedLight_mul (l s a : Rat) (ha : a + s ≠ 0) :
    enclosedLight l s a * (a + s) = l * a := by
  unfold enclosedLight
  field_simp

/-- Exact reconstruction of squared radius and total luminosity from two
readings, with a strictly positive inverse denominator for ordered apertures. -/
theorem two_aperture_reconstruction {l s a b : Rat}
    (hl : 0 < l) (hs : 0 < s) (ha : 0 < a) (hab : a < b) :
    let x := enclosedLight l s a
    let y := enclosedLight l s b
    0 < b * x - a * y ∧
      s = a * b * (y - x) / (b * x - a * y) ∧
      l = x * (a + s) / a := by
  dsimp only
  have hb : 0 < b := lt_trans ha hab
  have hsa : 0 < a + s := by positivity
  have hsb : 0 < b + s := by positivity
  have hx := enclosedLight_mul l s a (ne_of_gt hsa)
  have hy := enclosedLight_mul l s b (ne_of_gt hsb)
  have hden : 0 < b * enclosedLight l s a - a * enclosedLight l s b := by
    have hdiff : b * enclosedLight l s a - a * enclosedLight l s b =
        l * a * b * (b - a) / ((a + s) * (b + s)) := by
      unfold enclosedLight
      field_simp [ne_of_gt hsa, ne_of_gt hsb]
      ring
    rw [hdiff]
    positivity
  refine ⟨hden, ?_, ?_⟩
  · apply (eq_div_iff (ne_of_gt hden)).2
    linear_combination b * hx - a * hy
  · exact (eq_div_iff (ne_of_gt ha)).2 hx.symm

/-- At fixed positive mass-to-light ratio, two positive distinct apertures identify
both stellar mass and squared half-light radius within the stated rational profile. -/
theorem two_apertures_identify {m m' q s s' a b : Rat}
    (hm : 0 < m) (hm' : 0 < m') (hq : 0 < q) (hs : 0 < s) (hs' : 0 < s')
    (ha : 0 < a) (hab : a < b)
    (hA : enclosedLight (luminosityOf m q) s a = enclosedLight (luminosityOf m' q) s' a)
    (hB : enclosedLight (luminosityOf m q) s b = enclosedLight (luminosityOf m' q) s' b) :
    m = m' ∧ s = s' := by
  have hx : 0 < luminosityOf m q := div_pos_of hm hq
  have hx' : 0 < luminosityOf m' q := div_pos_of hm' hq
  obtain ⟨_, hr, hl⟩ := two_aperture_reconstruction hx hs ha hab
  obtain ⟨_, hr', hl'⟩ := two_aperture_reconstruction hx' hs' ha hab
  have hrad : s = s' := by rw [hr, hA, hB, ← hr']
  have hlight : luminosityOf m q = luminosityOf m' q := by rw [hl, hA, hrad, ← hl']
  unfold luminosityOf at hlight
  exact ⟨by grind, hrad⟩

end

end AgcDarkGalaxy

end LeanPool
