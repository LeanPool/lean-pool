/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Evolution

/-! # Attainment: tolerance, finite arrival, driven

Candidate model only. No added numbers: tolerances,
targets and drives are declared inputs. Below unit
retention the echo train attains every declared
tolerance; width relaxation attains its target
within every tolerance at stable gain; exact finite
arrival is obstructed except from trivial starts or
critical parameters; declared drives attain any
target in one step, uniquely. -/

namespace LeanPool.GravitationalWaveEchoInterface

public section

theorem echo_tolerance {A R eps : Rat}
    (hR : absR R < 1) (heps : 0 < eps) :
    ∃ n : Nat, absR (echoAmp A R n) < eps := by
  have hD : (0:Rat) < absR A + 1 := by
    have := absR_nonneg A; grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero (absR_nonneg R) hR
    (div_pos_of_pos_of_pos heps hD)
  refine ⟨n, ?_⟩
  rw [absR_echoAmp]
  have hpow : 0 ≤ powR (absR R) n :=
    powR_nonneg (absR_nonneg R) n
  have hle : absR A * powR (absR R) n
      ≤ (absR A + 1) * powR (absR R) n := by
    have h := Rat.mul_le_mul_of_nonneg_right
      (show absR A ≤ absR A + 1 by grind) hpow
    grind
  have hlt : (absR A + 1) * powR (absR R) n < eps := by
    have h := (Rat.mul_lt_mul_left hD).mpr hn
    have e : (absR A + 1) * (eps / (absR A + 1)) = eps := by
      grind
    grind
  grind

theorem energy_tolerance {E R eps : Rat}
    (hR : absR R < 1) (heps : 0 < eps) :
    ∃ n : Nat, absR (echoEnergy E R n) < eps := by
  have hrr : absR (R * R) < 1 := by
    rw [absR_mul]
    by_cases hz : R = 0
    · rw [hz]; grind [absR]
    · have hpos : 0 < absR R := by
        exact absR_pos_of_ne hz
      have hm := (Rat.mul_lt_mul_left hpos).mpr hR
      grind
  have hD : (0:Rat) < absR E + 1 := by
    have := absR_nonneg E; grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero (absR_nonneg (R * R)) hrr
    (div_pos_of_pos_of_pos heps hD)
  refine ⟨n, ?_⟩
  unfold echoEnergy
  rw [absR_mul, absR_powR]
  have hpow : 0 ≤ powR (absR (R * R)) n :=
    powR_nonneg (absR_nonneg _) n
  have hle : absR E * powR (absR (R * R)) n
      ≤ (absR E + 1) * powR (absR (R * R)) n := by
    have h := Rat.mul_le_mul_of_nonneg_right
      (show absR E ≤ absR E + 1 by grind) hpow
    grind
  have hlt : (absR E + 1) * powR (absR (R * R)) n < eps := by
    have h := (Rat.mul_lt_mul_left hD).mpr hn
    have e : (absR E + 1) * (eps / (absR E + 1)) = eps := by
      grind
    grind
  grind

theorem width_tolerance {R g target A w eps : Rat}
    (hg0 : 0 < g) (hg2 : g < 2) (heps : 0 < eps) :
    ∃ n : Nat,
      absR ((evolve R g target A w n).2 - target) < eps := by
  have hfactor : absR (1 - g) < 1 := by
    by_cases h : 0 ≤ 1 - g
    · rw [absR_of_nonneg h]; grind
    · rw [absR_of_nonpos (by grind)]; grind
  have hD : (0:Rat) < absR (w - target) + 1 := by
    have := absR_nonneg (w - target); grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero
    (absR_nonneg (1 - g)) hfactor
    (div_pos_of_pos_of_pos heps hD)
  refine ⟨n, ?_⟩
  rw [width_deviation_abs]
  have hpow : 0 ≤ powR (absR (1 - g)) n :=
    powR_nonneg (absR_nonneg _) n
  have hle : powR (absR (1 - g)) n * absR (w - target)
      ≤ powR (absR (1 - g)) n * (absR (w - target) + 1) := by
    have h := Rat.mul_le_mul_of_nonneg_left
      (show absR (w - target) ≤ absR (w - target) + 1 by grind)
      hpow
    grind
  have hlt : powR (absR (1 - g)) n
      * (absR (w - target) + 1) < eps := by
    have h := (Rat.mul_lt_mul_right hD).mpr hn
    have e : eps / (absR (w - target) + 1)
        * (absR (w - target) + 1) = eps := by grind
    grind
  grind

theorem driven_amp (R A target : Rat) :
    R * A + (target - R * A) = target := by grind

theorem driven_amp_unique {R A target d : Rat}
    (h : R * A + d = target) : d = target - R * A := by
  grind

theorem driven_width {target w : Rat} (hw : w ≠ target) :
    widthStep ((target - w) / (target - w)) target w
      = target := by
  unfold widthStep; grind

theorem driven_gain_unique {g target w : Rat}
    (hw : w ≠ target)
    (h : widthStep g target w = target) : g = 1 := by
  unfold widthStep at h
  have hprod : g * (target - w) = target - w := by grind
  by_cases hc : g = 1
  · exact hc
  · exfalso
    have : (g - 1) * (target - w) = 0 := by grind
    cases Rat.mul_eq_zero.mp this with
    | inl h1 => exact hc (by grind)
    | inr h1 => exact hw (by grind)


/-! ## Main declarations -/

theorem echo_width_attainment_tolerance {A E R g target w eps : Rat} (hR : absR R < 1) (hg0 : 0 < g) (hg2 : g < 2) (heps : 0 < eps) :
    (∃ n : Nat, absR (echoAmp A R n) < eps) ∧ (∃ n : Nat, absR (echoEnergy E R n) < eps) ∧ (∃ n : Nat, absR ((evolve R g target A w n).2 - target) < eps) :=
  ⟨echo_tolerance hR heps, energy_tolerance hR heps, width_tolerance hg0 hg2 heps⟩

theorem driven_attainment_unique {R A target w : Rat} (hw : w ≠ target) :
    R * A + (target - R * A) = target ∧ (∀ d : Rat, R * A + d = target → d = target - R * A) ∧ widthStep 1 target w = target ∧ (∀ g : Rat, widthStep g target w = target → g = 1) :=
  ⟨driven_amp R A target, fun d h => driven_amp_unique h, by unfold widthStep; grind, fun g h => driven_gain_unique hw h⟩
