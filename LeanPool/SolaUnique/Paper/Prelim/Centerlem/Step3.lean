/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Construction
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Centerlem: Step3 -/

public section

open MeasureTheory

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem centered_growth {p Λ' M₁ : ℝ} (hp : 2 < p) (hΛ' : 0 ≤ Λ') (hM₁ : 0 ≤ M₁)
    (hTBall : ∀ z : Fin n → ℝ, len z ≤ 3 → cappedPower p z = len z ^ (p - 2) • z)
    (hTCap : ∀ z : Fin n → ℝ, len (cappedPower p z) ≤ (3 : ℝ) ^ (p - 1))
    (a : (Fin n → ℝ) → (Fin n → ℝ))
    (ha : ∀ z, len (a z) ≤ Λ' * (1 + len z ^ (p - 1))) (z : Fin n → ℝ) :
    let b := fun z => cutoff (len z) • (a z - a 0) + M₁ • cappedPower p z
    len (b z) ≤ (3 * Λ' + (3 : ℝ) ^ (p - 1) * M₁) * len z ^ (p - 1) := by
  intro b
  have hp₁ : 0 < p - 1 := by linarith
  have h₃ : 0 ≤ (3 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  have h₃one : 1 ≤ (3 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) hp₁.le
  have hm : M₁ ≤ 3 * Λ' + (3 : ℝ) ^ (p - 1) * M₁ :=
    (le_mul_of_one_le_left hM₁ h₃one).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) hΛ'))
  by_cases hz : len z ≤ 1
  · have hcut : cutoff (len z) = 0 := by
      unfold cutoff
      rw [max_eq_left (sub_nonpos.mpr hz), min_eq_right zero_le_one]
    dsimp only [b]
    rw [hcut, zero_smul, zero_add, len_smul_of_nonneg hM₁, hTBall z (hz.trans (by norm_num)),
      len_smul_of_nonneg (Real.rpow_nonneg (len_nonneg z) _),
      ← Real.rpow_add_one' (len_nonneg z) (by linarith : p - 2 + 1 ≠ 0),
      show p - 2 + 1 = p - 1 by ring]
    exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (len_nonneg z) _)
  · have hcut : cutoff (len z) ≤ 1 := min_le_left _ _
    have hcut₀ : 0 ≤ cutoff (len z) := le_min zero_le_one (le_max_left _ _)
    have h₀ := ha 0
    rw [len_zero, Real.zero_rpow hp₁.ne', add_zero, mul_one] at h₀
    have hz₁ : 1 ≤ len z ^ (p - 1) := Real.one_le_rpow (le_of_not_ge hz) hp₁.le
    have hstar : len (a z - a 0) ≤ Λ' * (2 + len z ^ (p - 1)) := calc
      _ ≤ len (a z) + len (a 0) := by
        simpa only [sub_zero, zero_sub, len_neg] using len_sub_le (a z) 0 (a 0)
      _ ≤ Λ' * (1 + len z ^ (p - 1)) + Λ' := add_le_add (ha z) h₀
      _ = _ := by ring
    change len (cutoff (len z) • (a z - a 0) + M₁ • cappedPower p z) ≤ _
    calc
      _ ≤ len (cutoff (len z) • (a z - a 0)) + len (M₁ • cappedPower p z) := len_add_le _ _
      _ ≤ len (a z - a 0) + M₁ * (3 : ℝ) ^ (p - 1) := by
        rw [len_smul_of_nonneg hcut₀, len_smul_of_nonneg hM₁]
        exact add_le_add (mul_le_of_le_one_left (len_nonneg _) hcut)
          (mul_le_mul_of_nonneg_left (hTCap z) hM₁)
      _ ≤ Λ' * (2 + len z ^ (p - 1)) + M₁ * (3 : ℝ) ^ (p - 1) := add_le_add hstar le_rfl
      _ ≤ Λ' * (3 * len z ^ (p - 1)) + (M₁ * (3 : ℝ) ^ (p - 1)) * len z ^ (p - 1) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hΛ')
          (le_mul_of_one_le_right (mul_nonneg hM₁ h₃) hz₁)
        linarith only [hz₁]
      _ = _ := by ring

/-- `centerlem#step3`: the rescaled centered field has homogeneous
growth with coefficient `3 Λ' + 3^(p-1) M₁`, and the rescaled perturbation is uniformly bounded. -/
theorem step3 (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let M₁ : ℝ := max ((2 : ℝ) ^ p * cStar) 1
    let Λ₁ : ℝ := 3 * Λ' + (3 : ℝ) ^ (p - 1) * M₁
    let C_P : ℝ := max 1 (max (Λ' + (3 : ℝ) ^ (p - 1) * M₁)
      (Λ' * (1 + (2 : ℝ) ^ (p - 1)) + Λ₁ * (2 : ℝ) ^ (p - 1)))
    1 ≤ Λ₁ ∧ 1 ≤ C_P ∧
    ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
      Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
      IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      ∀ (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ)),
        AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))) →
        AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x) →
      let aScaled := fun x z => H x ^ (1 - p) • a x (ξ x + H x • z)
      let bScaled := fun x z =>
        cutoff (len z) • (aScaled x z - aScaled x 0) + M₁ • cappedPower p z
      let PScaled := fun x z => aScaled x z - bScaled x z
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z,
        len (bScaled x z) ≤ Λ₁ * len z ^ (p - 1) ∧ len (PScaled x z) ≤ C_P := by
  intro Λ' cStar M₁ Λ₁ C_P
  have hΛ' : 0 ≤ Λ' := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hν.trans hνΛ).le
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hp₁ : 0 < p - 1 := by linarith
  have hΛ₁ : 1 ≤ Λ₁ :=
    (hM₁.trans (le_mul_of_one_le_left (zero_le_one.trans hM₁)
      (Real.one_le_rpow (by norm_num) hp₁.le))).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) hΛ'))
  refine ⟨hΛ₁, le_max_left _ _, ?_⟩
  intro n hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm hAdmissible aScaled bScaled PScaled
  obtain ⟨_, hGrowth, _, hTBall, hTCap, _⟩ :=
    construction p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm hAdmissible M₁ hM₁
  unfold SatisfiesGrowth at hGrowth
  filter_upwards [hGrowth] with x hx z
  have hb : len (bScaled x z) ≤ Λ₁ * len z ^ (p - 1) :=
    centered_growth hp hΛ' (zero_le_one.trans hM₁) hTBall hTCap (aScaled x) (fun w => (hx w 0
        0).1) z
  refine ⟨hb, ?_⟩
  by_cases hz : 2 ≤ len z
  · have hcut : cutoff (len z) = 1 :=
      min_eq_left ((by linarith only [hz] : 1 ≤ len z - 1).trans (le_max_right _ _))
    have hP : PScaled x z = aScaled x 0 - M₁ • cappedPower p z := by
      dsimp only [PScaled, bScaled]
      rw [hcut, one_smul]
      abel
    have h₀ := (hx 0 0 0).1
    rw [len_zero, Real.zero_rpow hp₁.ne', add_zero, mul_one] at h₀
    rw [hP]
    calc
      _ ≤ len (aScaled x 0) + len (M₁ • cappedPower p z) := by
        simpa only [sub_zero, zero_sub, len_neg] using
          len_sub_le (aScaled x 0) 0 (M₁ • cappedPower p z)
      _ ≤ Λ' + (3 : ℝ) ^ (p - 1) * M₁ := by
        rw [len_smul_of_nonneg (zero_le_one.trans hM₁), mul_comm M₁]
        exact add_le_add h₀ (mul_le_mul_of_nonneg_right (hTCap z) (zero_le_one.trans hM₁))
      _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · have hpz : len z ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (len_nonneg z) (le_of_not_ge hz) hp₁.le
    calc
      _ ≤ len (aScaled x z) + len (bScaled x z) := by
        simpa only [PScaled, sub_zero, zero_sub, len_neg] using
          len_sub_le (aScaled x z) 0 (bScaled x z)
      _ ≤ Λ' * (1 + (2 : ℝ) ^ (p - 1)) + Λ₁ * (2 : ℝ) ^ (p - 1) := by
        exact add_le_add
          ((hx z 0 0).1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpz) hΛ'))
          (hb.trans (mul_le_mul_of_nonneg_left hpz (zero_le_one.trans hΛ₁)))
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

end PLaplace.Paper.centerlem

end
