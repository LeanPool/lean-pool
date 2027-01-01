/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance.Finite

/-! # Interior points and nesting of shifted grid cells -/

@[expose] public section

namespace Halving.Covariance

open Finset

/-- The gcell given by `⌊(v - θ) / ℓ⌋`. -/
noncomputable def gcell (θ ℓ v : ℝ) : ℤ := ⌊(v - θ) / ℓ⌋

/-- The interior given by `δ ≤ Int.fract ((v - θ) / ℓ) ∧ Int.fract ((v - θ) / ℓ) + δ < 1`. -/
def Interior (θ ℓ δ v : ℝ) : Prop :=
  δ ≤ Int.fract ((v - θ) / ℓ) ∧ Int.fract ((v - θ) / ℓ) + δ < 1

theorem dleft_le (n : ℕ) (t : ℝ) : dleft n t ≤ t := by
  unfold dleft dcell
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Int.floor_le _

theorem lt_dleft_add (n : ℕ) (t : ℝ) : t < dleft n t + 1 / 2 ^ n := by
  unfold dleft dcell
  rw [← add_div, lt_div_iff₀ (by positivity), mul_comm]
  exact Int.lt_floor_add_one _
theorem dleft_eq_of_dcell_eq {n : ℕ} {t t' : ℝ} (h : dcell n t = dcell n t') :
    dleft n t = dleft n t' := by
  unfold dleft; rw [h]

theorem floor_div_pow_eq {u u' : ℝ} (h : ⌊u⌋ = ⌊u'⌋) (p : ℕ) :
    ⌊u / 2 ^ p⌋ = ⌊u' / 2 ^ p⌋ := by
  have h2 : ((2 : ℝ) ^ p) = ((2 ^ p : ℕ) : ℝ) := by push_cast; ring
  rw [h2, Int.floor_div_natCast, Int.floor_div_natCast, h]

theorem dcell_mono {n m : ℕ} (hnm : n ≤ m) {t t' : ℝ} (h : dcell m t = dcell m t') :
    dcell n t = dcell n t' := by
  unfold dcell at *
  have e : ∀ t : ℝ, (2 : ℝ) ^ n * t = (2 : ℝ) ^ m * t / 2 ^ (m - n) := by
    intro t
    rw [show m = n + (m - n) by omega, pow_add]
    field_simp
    rw [show n + (m - n) - n = m - n by omega]
  rw [e t, e t']
  exact floor_div_pow_eq h _

theorem gcell_mono {θ ℓ v v' : ℝ} (_hℓ : 0 < ℓ) (h : gcell θ ℓ v = gcell θ ℓ v') (p : ℕ) :
    gcell θ (2 ^ p * ℓ) v = gcell θ (2 ^ p * ℓ) v' := by
  unfold gcell at *
  have e : ∀ v : ℝ, (v - θ) / (2 ^ p * ℓ) = (v - θ) / ℓ / 2 ^ p := by
    intro v; rw [div_div, mul_comm]
  rw [e v, e v']
  exact floor_div_pow_eq h _

theorem abs_sub_lt_of_gcell_eq {θ ℓ v v' : ℝ} (hℓ : 0 < ℓ) (h : gcell θ ℓ v = gcell θ ℓ v') :
    |v - v'| < ℓ := by
  unfold gcell at h
  have h1 := Int.floor_le ((v - θ) / ℓ)
  have h2 := Int.lt_floor_add_one ((v - θ) / ℓ)
  have h3 := Int.floor_le ((v' - θ) / ℓ)
  have h4 := Int.lt_floor_add_one ((v' - θ) / ℓ)
  rw [h] at h1 h2
  have h5 : |(v - θ) / ℓ - (v' - θ) / ℓ| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hℓ, div_lt_one hℓ] at h5
  rwa [show v - θ - (v' - θ) = v - v' by ring] at h5

theorem abs_sub_lt_of_dcell_eq {n : ℕ} {t t' : ℝ} (h : dcell n t = dcell n t') :
    |t - t'| < 1 / 2 ^ n := by
  have h1 := dleft_le n t
  have h2 := lt_dleft_add n t
  have h3 := dleft_le n t'
  have h4 := lt_dleft_add n t'
  rw [dleft_eq_of_dcell_eq h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem gcell_eq_of_interior {θ ℓ δ v v' : ℝ} (hℓ : 0 < ℓ) (hI : Interior θ ℓ δ v)
    (h : |v' - v| ≤ δ * ℓ) : gcell θ ℓ v' = gcell θ ℓ v := by
  unfold gcell
  unfold Interior at hI
  set u := (v - θ) / ℓ
  have hu : |(v' - θ) / ℓ - u| ≤ δ := by
    rw [← sub_div, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]
    rwa [show v' - θ - (v - θ) = v' - v by ring]
  rw [Int.floor_eq_iff]
  have hf := Int.floor_add_fract u
  rw [abs_le] at hu
  constructor <;> linarith [hI.1, hI.2]

end Halving.Covariance
