/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Bounds
public import LeanPool.BounceInterface.Slab

/-!
# Named predictions with proved intervals

Each prediction is a theorem, not a table entry: given a
rational bracket on the impedance ratio, the bounce amplitude
lies in a stated rational interval. Contrasts and temperatures
are inputs from Joe's bounce board; this file proves what
bounce they force under the interface law. It does not prove
the sky has these contrasts, and cold-front bounce remains
predicted, not measured.

Bracket form, deliberately: pressure-balanced impedance ratio
is `s = sqrt(C)` and temperature-corrected ratio is `C * q`
with `q = sqrt(T_dense / T_light)`, but exact hypotheses like
`s^2 = 39/10` have no rational witness, so over `Rat` they
would make every statement vacuous. Instead each theorem
assumes a rational bracket enclosing the square root, checked
by squares straddling the contrast (for example
`(1974/1000)^2 < 39/10 < (1975/1000)^2`). Brackets are
satisfiable over `Rat`, and monotonicity does the rest.
-/

namespace LeanPool.BounceInterface.Rational

public section

/-- Contrast 1.90: bounce between 0.158 and 0.160.
    Bracket encloses `sqrt(19/10)`: endpoint squares straddle it. -/
theorem prediction_contrast_190 (s : Rat)
    (hlo : 1378 / 1000 < s) (hhi : s < 1379 / 1000) :
    158 / 1000 < rFromZRatio s ∧ rFromZRatio s < 160 / 1000 := by
  have hb : rFromZRatio (1378 / 1000) < rFromZRatio s
      ∧ rFromZRatio s < rFromZRatio (1379 / 1000) :=
    ⟨rFromZRatio_mono _ _ (by grind) hlo,
      rFromZRatio_mono _ _ (by grind) hhi⟩
  constructor
  · have he : rFromZRatio (1378 / 1000) = 378 / 2378 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (158 : Rat) / 1000 < 378 / 2378 := by grind
    grind
  · have he : rFromZRatio (1379 / 1000) = 379 / 2379 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (379 : Rat) / 2379 < 160 / 1000 := by grind
    grind

/-- Contrast 3.90: bounce between 0.327 and 0.329.
    Bracket encloses `sqrt(39/10)`: endpoint squares straddle it. -/
theorem prediction_contrast_390 (s : Rat)
    (hlo : 1974 / 1000 < s) (hhi : s < 1975 / 1000) :
    327 / 1000 < rFromZRatio s ∧ rFromZRatio s < 329 / 1000 := by
  have hb : rFromZRatio (1974 / 1000) < rFromZRatio s
      ∧ rFromZRatio s < rFromZRatio (1975 / 1000) :=
    ⟨rFromZRatio_mono _ _ (by grind) hlo,
      rFromZRatio_mono _ _ (by grind) hhi⟩
  constructor
  · have he : rFromZRatio (1974 / 1000) = 974 / 2974 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (327 : Rat) / 1000 < 974 / 2974 := by grind
    grind
  · have he : rFromZRatio (1975 / 1000) = 975 / 2975 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (975 : Rat) / 2975 < 329 / 1000 := by grind
    grind

/-- DESI contrast 4.87: bounce between 0.375 and 0.377.
    Bracket encloses `sqrt(487/100)`: endpoint squares straddle it. -/
theorem prediction_contrast_487 (s : Rat)
    (hlo : 2206 / 1000 < s) (hhi : s < 2207 / 1000) :
    375 / 1000 < rFromZRatio s ∧ rFromZRatio s < 377 / 1000 := by
  have hb : rFromZRatio (2206 / 1000) < rFromZRatio s
      ∧ rFromZRatio s < rFromZRatio (2207 / 1000) :=
    ⟨rFromZRatio_mono _ _ (by grind) hlo,
      rFromZRatio_mono _ _ (by grind) hhi⟩
  constructor
  · have he : rFromZRatio (2206 / 1000) = 1206 / 3206 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (375 : Rat) / 1000 < 1206 / 3206 := by grind
    grind
  · have he : rFromZRatio (2207 / 1000) = 1207 / 3207 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (1207 : Rat) / 3207 < 377 / 1000 := by grind
    grind

/-- DESI contrast 9.86: bounce between 0.516 and 0.518.
    Bracket encloses `sqrt(986/100)`. Separate contrast from
    4.87; one contrast cannot be both. -/
theorem prediction_contrast_986 (s : Rat)
    (hlo : 3140 / 1000 < s) (hhi : s < 3141 / 1000) :
    516 / 1000 < rFromZRatio s ∧ rFromZRatio s < 518 / 1000 := by
  have hb : rFromZRatio (3140 / 1000) < rFromZRatio s
      ∧ rFromZRatio s < rFromZRatio (3141 / 1000) :=
    ⟨rFromZRatio_mono _ _ (by grind) hlo,
      rFromZRatio_mono _ _ (by grind) hhi⟩
  constructor
  · have he : rFromZRatio (3140 / 1000) = 2140 / 4140 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (516 : Rat) / 1000 < 2140 / 4140 := by grind
    grind
  · have he : rFromZRatio (3141 / 1000) = 2141 / 4141 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (2141 : Rat) / 4141 < 518 / 1000 := by grind
    grind

/-- Contrast 12.50: bounce between 0.558 and 0.560.
    Bracket encloses `sqrt(25/2)`: endpoint squares straddle it. -/
theorem prediction_contrast_1250 (s : Rat)
    (hlo : 3535 / 1000 < s) (hhi : s < 3536 / 1000) :
    558 / 1000 < rFromZRatio s ∧ rFromZRatio s < 560 / 1000 := by
  have hb : rFromZRatio (3535 / 1000) < rFromZRatio s
      ∧ rFromZRatio s < rFromZRatio (3536 / 1000) :=
    ⟨rFromZRatio_mono _ _ (by grind) hlo,
      rFromZRatio_mono _ _ (by grind) hhi⟩
  constructor
  · have he : rFromZRatio (3535 / 1000) = 2535 / 4535 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (558 : Rat) / 1000 < 2535 / 4535 := by grind
    grind
  · have he : rFromZRatio (3536 / 1000) = 2536 / 4536 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (2536 : Rat) / 4536 < 560 / 1000 := by grind
    grind

/-- Ordering of the board: bigger contrast, bigger bounce, across
    the named rows. The table cannot be reshuffled. -/
theorem prediction_ordering (s1 s2 : Rat)
    (h1lo : 1378 / 1000 < s1) (h1hi : s1 < 1379 / 1000)
    (h2lo : 1974 / 1000 < s2) (h2hi : s2 < 1975 / 1000) :
    rFromZRatio s1 < rFromZRatio s2 := by
  have ha := prediction_contrast_190 s1 h1lo h1hi
  have hb := prediction_contrast_390 s2 h2lo h2hi
  grind

/-- Reflected energy at contrast 3.90 lies between 0.106 and
    0.109: about a tenth of incident energy bounces. -/
theorem prediction_energy_390 (s : Rat)
    (hlo : 1974 / 1000 < s) (hhi : s < 1975 / 1000) :
    106 / 1000 < rFromZRatio s ^ 2
      ∧ rFromZRatio s ^ 2 < 109 / 1000 := by
  have hb := prediction_contrast_390 s hlo hhi
  constructor
  · have hsq : rFromZRatio s ^ 2 = rFromZRatio s * rFromZRatio s := by
      grind
    rw [hsq]
    have hmul := Rat.mul_lt_mul_of_pos_right hb.1 (by grind :
      (0 : Rat) < rFromZRatio s)
    have hmul2 : (327 : Rat) / 1000 * (327 / 1000)
        < 327 / 1000 * rFromZRatio s :=
      Rat.mul_lt_mul_of_pos_left hb.1 (by grind)
    have hnum : (106 : Rat) / 1000 < 327 / 1000 * (327 / 1000) := by
      grind
    grind
  · have hsq : rFromZRatio s ^ 2 = rFromZRatio s * rFromZRatio s := by
      grind
    rw [hsq]
    have hmul := Rat.mul_lt_mul_of_pos_right hb.2 (by grind :
      (0 : Rat) < rFromZRatio s)
    have hmul2 : (329 : Rat) / 1000 * (329 / 1000)
        > rFromZRatio s * (329 / 1000) := by
      have := Rat.mul_lt_mul_of_pos_right hb.2 (by grind :
        (0 : Rat) < 329 / 1000)
      grind
    have hnum : (329 : Rat) / 1000 * (329 / 1000) < 109 / 1000 := by
      grind
    grind

/-- A3667 cold front, temperature-corrected: contrast 3.9,
    temperature ratio 4.1/7.7, bounce between 0.479 and 0.481.
    Bracket encloses `sqrt(41/77)`. Predicted, not measured. -/
theorem prediction_a3667 (q : Rat)
    (hlo : 729 / 1000 < q) (hhi : q < 731 / 1000) :
    479 / 1000 < rFromZRatio (zRatioTemp (39 / 10) q)
      ∧ rFromZRatio (zRatioTemp (39 / 10) q) < 481 / 1000 := by
  have hb := r_temp_bounds (39/10) q (729/1000) (731/1000) (by grind)
    (by grind) (by grind) hlo hhi
  constructor
  · have he : rFromZRatio (39 / 10 * (729 / 1000))
        = 18431 / 38431 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (479 : Rat) / 1000 < 18431 / 38431 := by grind
    grind
  · have he : rFromZRatio (39 / 10 * (731 / 1000))
        = 18509 / 38509 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (18509 : Rat) / 38509 < 481 / 1000 := by grind
    grind

/-- RXCJ0352 cold front, temperature-corrected: contrast 1.37,
    temperature ratio 2.01/3.45, bounce between 0.021 and 0.023.
    Bracket encloses `sqrt(201/345)`. Near-matched impedances
    bounce weakly. Predicted, not measured. -/
theorem prediction_rxcj0352 (q : Rat)
    (hlo : 763 / 1000 < q) (hhi : q < 764 / 1000) :
    21 / 1000 < rFromZRatio (zRatioTemp (137 / 100) q)
      ∧ rFromZRatio (zRatioTemp (137 / 100) q) < 23 / 1000 := by
  have hb := r_temp_bounds (137/100) q (763/1000) (764/1000) (by grind)
    (by grind) (by grind) hlo hhi
  constructor
  · have he : rFromZRatio (137 / 100 * (763 / 1000))
        = 4531 / 204531 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (21 : Rat) / 1000 < 4531 / 204531 := by grind
    grind
  · have he : rFromZRatio (137 / 100 * (764 / 1000))
        = 4668 / 204668 := by
      unfold rFromZRatio; grind
    rw [he] at hb
    have : (4668 : Rat) / 204668 < 23 / 1000 := by grind
    grind

end

end LeanPool.BounceInterface.Rational
