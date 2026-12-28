/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution

/-! # Eddington limit interface: gain and scaling regimes

Gain regimes are exact: freeze, shrink inside the stable band, unit arrival, negation at two, growth outside. Joint scaling leaves softening, hesitance, and critical opacity invariant; half the sharp limit remains at width equal to scale; hesitance saturates below one.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Eddington
relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.EddingtonLimitInterface

public section
theorem deviation_one_abs (target gain x : Rat) :
    absR (lumIter target gain x 1 - target)
      = absR (1 - gain) * absR (x - target) := by
  have h := deviation_abs target gain x 1
  have e : powR (absR (1 - gain)) 1
      = absR (1 - gain) := by grind [powR]
  rw [e] at h
  exact h

theorem deviation_one_sign {target gain x : Rat}
    (hx : x ≠ target) :
    (0 < gain ∧ gain < 1 →
      (lumIter target gain x 1 - target)
          * (x - target) > 0)
    ∧ (gain = 1 → lumIter target gain x 1 = target)
    ∧ (1 < gain ∧ gain < 2 →
      (lumIter target gain x 1 - target)
          * (x - target) < 0)
    ∧ (gain = 0 → lumIter target gain x 1 = x)
    ∧ (gain = 2 →
      lumIter target gain x 1 - target
        = -(x - target)) := by
  have hdev : lumIter target gain x 1 - target
      = (1 - gain) * (x - target) := by
    have h := lumIter_deviation target gain x 1
    have e : powR (1 - gain) 1 = 1 - gain := by
      grind [powR]
    rw [e] at h
    exact h
  have hsq : 0 < (x - target) * (x - target) := by
    have hd : x - target ≠ 0 := by grind
    have hn := sq_nonneg (x - target)
    have hne : (x - target) * (x - target) ≠ 0 := fun h => hd ((Rat.mul_eq_zero.mp h).elim id id)
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    rw [hdev]
    have hmul := Rat.mul_pos
      (show (0 : Rat) < 1 - gain by grind) hsq
    grind
  · intro hg
    rw [hg]
    exact lumIter_gain_one target x
  · intro hg
    rw [hdev]
    have hmul := Rat.mul_pos
      (show (0 : Rat) < gain - 1 by grind) hsq
    grind
  · intro hg
    rw [hg]
    exact lumIter_gain_zero target x 1
  · intro hg
    rw [hdev, hg]
    grind

theorem deviation_growth_outside {target gain x : Rat}
    (hx : x ≠ target)
    (hg : gain < 0 ∨ 2 < gain) :
    absR (x - target)
      < absR (lumIter target gain x 1 - target) := by
  rw [deviation_one_abs]
  have hfactor : 1 < absR (1 - gain) := by
    cases hg with
    | inl h1 =>
      rw [absR_of_nonneg (by grind)]
      grind
    | inr h1 =>
      rw [absR_of_nonpos (by grind)]
      grind
  have hpos : 0 < absR (x - target) :=
    absR_pos_of_ne (by grind)
  have hmul := Rat.mul_lt_mul_of_pos_right hfactor
    hpos
  grind

theorem deviation_shrink_inside {target gain x : Rat}
    (hx : x ≠ target) (h0 : 0 < gain) (h2 : gain < 2) :
    absR (lumIter target gain x 1 - target)
      < absR (x - target) := by
  rw [deviation_one_abs]
  have hfactor := stable_factor_abs_lt_one h0 h2
  have hpos : 0 < absR (x - target) :=
    absR_pos_of_ne (by grind)
  have hmul := Rat.mul_lt_mul_of_pos_right hfactor
    hpos
  grind




/-- Gain zero freezes, gain one reaches the target, and gain two negates the deviation.
From an off-target start, gain in `(0, 1)` shrinks the one-step deviation and gains below
zero or above two increase it. -/
theorem gain_regimes {target gain x : Rat} :
    lumIter target 0 x 1 = x
    ∧ lumIter target 1 x 1 = target
    ∧ lumIter target 2 x 1 - target = -(x - target)
    ∧ (0 < gain → gain < 1 → x ≠ target →
        absR (lumIter target gain x 1 - target)
          < absR (x - target))
    ∧ (gain < 0 ∨ 2 < gain → x ≠ target →
        absR (x - target)
          < absR (lumIter target gain x 1 - target)) := by
  refine ⟨?_, lumIter_gain_one target x, ?_, ?_, ?_⟩
  · rw [lumIter_one]; grind
  · rw [lumIter_one]; grind
  · intro h0 h1 hx
    exact deviation_shrink_inside hx h0 (by grind)
  · intro hg hx
    exact deviation_growth_outside hx hg

/-- Main: joint scaling invariance, half limit at width equal scale, hesitance saturation bounds. -/
theorem width_scaling_regimes {lum k M op H sigma t : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (ht : 0 < t) :
    soft (t * H) (t * sigma) = soft H sigma
    ∧ hesitance (t * H) (t * sigma) = hesitance H sigma
    ∧ critOpacity lum k M (t * H) (t * sigma)
        = critOpacity lum k M H sigma
    ∧ margin lum k M op H H = k * M / op / 2 - lum
    ∧ hesitance H sigma < 1
    ∧ soft H sigma < H / sigma := by
  refine ⟨soft_scaling hH (by grind) ht,
    hesitance_scaling hH (by grind) ht, ?_, margin_at_scale hH,
    hesitance_lt_one hH (by grind), ?_⟩
  · unfold critOpacity limitTerm effMass
    rw [soft_scaling hH (by grind) ht]
  · unfold soft
    apply (div_lt_div_of_pos (by grind) hs).mpr
    have := Rat.mul_lt_mul_of_pos_left
      (show sigma < H + sigma by grind) hH
    grind

end

end LeanPool.EddingtonLimitInterface
