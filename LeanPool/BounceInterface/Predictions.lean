/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Bounds
public import LeanPool.BounceInterface.Slab

/-!
# Named predictions with proved intervals

Each prediction is a theorem, not a table entry: given the
declared density contrast (and, for cold fronts, the declared
temperature ratio), the bounce amplitude lies in a stated rational
interval. Contrasts and temperatures are inputs from Joe's bounce
board; this file proves what bounce they force under the interface
law. It does not prove the sky has these contrasts, and cold-front
bounce remains predicted, not measured.

Pressure-balanced form: impedance ratio is `s` with `s^2 = C`.
Temperature-corrected form: impedance ratio is `C * q` with
`q^2 = T_dense / T_light`.
-/

namespace LeanPool.BounceInterface

public section

/-- Contrast 1.90: bounce between 0.158 and 0.160. -/
theorem prediction_contrast_190 (s : Rat) (hs : 0 < s)
    (h : s ^ 2 = 19 / 10) :
    158 / 1000 < rFromZRatio s ∧ rFromZRatio s < 160 / 1000 := by
  have hb := r_bounds_of_sq s (19/10) (1378/1000) (1379/1000) hs h (by grind)
    (by grind) (by grind) (by grind)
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

/-- Contrast 3.90: bounce between 0.327 and 0.329. -/
theorem prediction_contrast_390 (s : Rat) (hs : 0 < s)
    (h : s ^ 2 = 39 / 10) :
    327 / 1000 < rFromZRatio s ∧ rFromZRatio s < 329 / 1000 := by
  have hb := r_bounds_of_sq s (39/10) (1974/1000) (1975/1000) hs h (by grind)
    (by grind) (by grind) (by grind)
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

/-- DESI contrast 4.87: bounce between 0.375 and 0.377. -/
theorem prediction_contrast_487 (s : Rat) (hs : 0 < s)
    (h : s ^ 2 = 487 / 100) :
    375 / 1000 < rFromZRatio s ∧ rFromZRatio s < 377 / 1000 := by
  have hb := r_bounds_of_sq s (487/100) (2206/1000) (2207/1000) hs h (by grind)
    (by grind) (by grind) (by grind)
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
    Separate contrast from 4.87; one contrast cannot be both. -/
theorem prediction_contrast_986 (s : Rat) (hs : 0 < s)
    (h : s ^ 2 = 986 / 100) :
    516 / 1000 < rFromZRatio s ∧ rFromZRatio s < 518 / 1000 := by
  have hb := r_bounds_of_sq s (986/100) (3140/1000) (3141/1000) hs h (by grind)
    (by grind) (by grind) (by grind)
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

/-- Contrast 12.50: bounce between 0.558 and 0.560. -/
theorem prediction_contrast_1250 (s : Rat) (hs : 0 < s)
    (h : s ^ 2 = 25 / 2) :
    558 / 1000 < rFromZRatio s ∧ rFromZRatio s < 560 / 1000 := by
  have hb := r_bounds_of_sq s (25/2) (3535/1000) (3536/1000) hs h (by grind)
    (by grind) (by grind) (by grind)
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
    (h1 : 0 < s1) (hc1 : s1 ^ 2 = 19 / 10)
    (h2 : 0 < s2) (hc2 : s2 ^ 2 = 39 / 10) :
    rFromZRatio s1 < rFromZRatio s2 := by
  have ha := prediction_contrast_190 s1 h1 hc1
  have hb := prediction_contrast_390 s2 h2 hc2
  grind

/-- Reflected energy at contrast 3.90 lies between 0.106 and
    0.109: about a tenth of incident energy bounces. -/
theorem prediction_energy_390 (s : Rat) (hs : 0 < s)
    (h : s ^ 2 = 39 / 10) :
    106 / 1000 < rFromZRatio s ^ 2
      ∧ rFromZRatio s ^ 2 < 109 / 1000 := by
  have hb := prediction_contrast_390 s hs h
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
    Predicted, not measured. -/
theorem prediction_a3667 (q : Rat) (hq : 0 < q)
    (h : q ^ 2 = 41 / 77) :
    479 / 1000 < rFromZRatio (zRatioTemp (39 / 10) q)
      ∧ rFromZRatio (zRatioTemp (39 / 10) q) < 481 / 1000 := by
  have h1 : 729 / 1000 < q :=
    lt_of_sq_lt _ _ (by grind) hq (by rw [h]; grind)
  have h2 : q < 731 / 1000 :=
    lt_of_lt_sq _ _ (by grind) (by grind) (by rw [h]; grind)
  have hb := r_temp_bounds (39/10) q (729/1000) (731/1000) (by grind) hq
    (by grind) h1 h2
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
    Near-matched impedances bounce weakly. Predicted, not measured. -/
theorem prediction_rxcj0352 (q : Rat) (hq : 0 < q)
    (h : q ^ 2 = 201 / 345) :
    21 / 1000 < rFromZRatio (zRatioTemp (137 / 100) q)
      ∧ rFromZRatio (zRatioTemp (137 / 100) q) < 23 / 1000 := by
  have h1 : 763 / 1000 < q :=
    lt_of_sq_lt _ _ (by grind) hq (by rw [h]; grind)
  have h2 : q < 764 / 1000 :=
    lt_of_lt_sq _ _ (by grind) (by grind) (by rw [h]; grind)
  have hb := r_temp_bounds (137/100) q (763/1000) (764/1000) (by grind) hq
    (by grind) h1 h2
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

end LeanPool.BounceInterface
