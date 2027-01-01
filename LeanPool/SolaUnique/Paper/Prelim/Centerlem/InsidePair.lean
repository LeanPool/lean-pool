/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Step1
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Centerlem: Inside Pair -/

public section

open MeasureTheory

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem abs_cutoff_sub_le (r s : ℝ) : |cutoff r - cutoff s| ≤ |r - s| := by
  have h₂ := abs_max_sub_max_le_max (0 : ℝ) (r - 1) 0 (s - 1)
  have h₃ := abs_min_sub_min_le_max (1 : ℝ) (max 0 (r - 1)) 1 (max 0 (s - 1))
  have hs : (r - 1) - (s - 1) = r - s := by ring
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (r - s)), hs] at h₂
  simp only [sub_self, abs_zero, max_eq_right
    (abs_nonneg (max 0 (r - 1) - max 0 (s - 1)))] at h₃
  exact h₃.trans h₂

private theorem abs_len_sub_le (u v : Fin n → ℝ) : |len u - len v| ≤ len (u - v) := by
  have hu : len u ≤ len (u - v) + len v := by
    simpa only [sub_zero] using len_sub_le u v 0
  have hv : len v ≤ len (u - v) + len u := by
    simpa only [sub_zero, len_sub_comm v u] using len_sub_le v u 0
  exact abs_le.mpr ⟨by linarith only [hv], by linarith only [hu]⟩

private theorem dot_smul_left (u v : Fin n → ℝ) (c : ℝ) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem cutoff_bound (p cStar : ℝ) (hp : 2 < p) (hc : 0 ≤ cStar)
    (u v w : Fin n → ℝ) (hw : len w ≤ cStar) :
    -(cStar * (len u + len v) ^ (p - 2) * len (u - v) ^ (2 : ℕ)) ≤
      (cutoff (len u) - cutoff (len v)) * dot w (u - v) := by
  by_cases h : cutoff (len u) = cutoff (len v)
  · rw [h, sub_self, zero_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (add_nonneg (len_nonneg u) (len_nonneg v)) _))
      (sq_nonneg _)
  · have hsum : 1 ≤ len u + len v := by
      by_contra! hsum
      have hu : len u - 1 ≤ 0 := by linarith only [hsum, len_nonneg v]
      have hv : len v - 1 ≤ 0 := by linarith only [hsum, len_nonneg u]
      apply h
      simp only [cutoff, max_eq_left hu, max_eq_left hv]
    have hpow : 1 ≤ (len u + len v) ^ (p - 2) :=
      Real.one_le_rpow hsum (by linarith)
    have htd := (abs_cutoff_sub_le (len u) (len v)).trans (abs_len_sub_le u v)
    have hd := (abs_dot_le w (u - v)).trans (mul_le_mul_of_nonneg_right hw (len_nonneg _))
    apply (neg_le_neg ?_).trans (neg_abs_le _)
    calc
      _ = |cutoff (len u) - cutoff (len v)| * |dot w (u - v)| := abs_mul _ _
      _ ≤ len (u - v) * (cStar * len (u - v)) :=
        mul_le_mul htd hd (abs_nonneg _) (len_nonneg _)
      _ = cStar * len (u - v) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hpow) (sq_nonneg _)

private theorem inside_pointwise {p ν cStar : ℝ} (hp : 2 < p) (hν : 0 < ν)
    (hc : 0 ≤ cStar) (a : (Fin n → ℝ) → (Fin n → ℝ))
    (ha : ∀ u v, ν * len (u - v) ^ p ≤ dot (a u - a v) (u - v))
    (haStar : ∀ z, len z ≤ 3 → len (a z - a 0) ≤ cStar)
    (u v : Fin n → ℝ) (hu : len u ≤ 3) (hv : len v ≤ 3) :
    let M₁ := max ((2 : ℝ) ^ p * cStar) 1
    let b := fun z => cutoff (len z) • (a z - a 0) + M₁ • cappedPower p z
    cStar * (len u + len v) ^ (p - 2) * len (u - v) ^ (2 : ℕ) ≤
      dot (b u - b v) (u - v) := by
  intro M₁ b
  let d := u - v
  let weight := (len u + len v) ^ (p - 2) * len d ^ (2 : ℕ)
  have hweight : 0 ≤ weight := mul_nonneg
    (Real.rpow_nonneg (add_nonneg (len_nonneg u) (len_nonneg v)) _) (sq_nonneg _)
  have hM : 0 ≤ M₁ := zero_le_one.trans (le_max_right _ _)
  have hcut : 0 ≤ cutoff (len u) := le_min zero_le_one (le_max_left _ _)
  have hfirst : 0 ≤ cutoff (len u) * dot (a u - a v) d :=
    mul_nonneg hcut ((mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg d) _)).trans (ha u v))
  have herror : -(cStar * weight) ≤ (cutoff (len u) - cutoff (len v)) * dot (a v - a 0) d := by
    simpa only [weight, d, mul_assoc] using cutoff_bound p cStar hp hc u v (a v - a 0) (haStar v hv)
  have hradial : (2 : ℝ) ^ (1 - p) * weight ≤
      dot (cappedPower p u - cappedPower p v) d := by
    simpa only [weight, d, mul_assoc] using (step1 p hp u v).2.2 hu hv
  have hscale : (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p) = 2 := by
    rw [← Real.rpow_add (by norm_num), show p + (1 - p) = 1 by ring, Real.rpow_one]
  have hstrong : 2 * cStar * weight ≤ M₁ * dot (cappedPower p u - cappedPower p v) d := calc
    _ = ((2 : ℝ) ^ p * cStar) * ((2 : ℝ) ^ (1 - p) * weight) := by
      linear_combination -cStar * weight * hscale
    _ ≤ M₁ * ((2 : ℝ) ^ (1 - p) * weight) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hweight)
    _ ≤ _ := mul_le_mul_of_nonneg_left hradial hM
  have hb : b u - b v =
      (cutoff (len u) • (a u - a v) +
        (cutoff (len u) - cutoff (len v)) • (a v - a 0)) +
      M₁ • (cappedPower p u - cappedPower p v) := by
    ext i
    simp only [b, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hadd (e f : Fin n → ℝ) : dot (e + f) d = dot e d + dot f d := by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  change cStar * (len u + len v) ^ (p - 2) * len d ^ 2 ≤ dot (b u - b v) d
  rw [hb, hadd, hadd, dot_smul_left, dot_smul_left, dot_smul_left]
  rw [mul_assoc cStar]
  change cStar * weight ≤ _
  linarith only [hfirst, herror, hstrong]

/-- `centerlem#inside-pair`: the choice `M₁ = max (2^p cStar) 1`
gives both bounds in (monob1) for the rescaled field on the closed ball of radius three. -/
theorem inside_pair (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let M₁ : ℝ := max ((2 : ℝ) ^ p * cStar) 1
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
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, len u ≤ 3 → len v ≤ 3 →
        cStar * (len u + len v) ^ (p - 2) * len (u - v) ^ (2 : ℕ) ≤
          dot (bScaled x u - bScaled x v) (u - v) ∧
        cStar * len (u - v) ^ p ≤ cStar * (len u + len v) ^ (p - 2) * len (u - v) ^ (2 : ℕ) := by
  intro Λ' cStar M₁ n hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm hAdmissible aScaled bScaled
  obtain ⟨_, hGrowth, _, _, _, _, _, _, _, hConstruction⟩ :=
    construction p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm
      hAdmissible M₁ (le_max_right _ _)
  have hStar := hConstruction.mono fun _ hx z => (hx z).2
  have hc : 0 ≤ cStar := by
    dsimp [cStar, Λ']
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hν.trans hνΛ).le))
      (add_nonneg zero_le_one (Real.rpow_nonneg (by norm_num) _))
  unfold SatisfiesGrowth at hGrowth
  filter_upwards [hGrowth, hStar] with x hx hxStar u v hu hv
  refine ⟨inside_pointwise hp hν hc (aScaled x) (fun r s => (hx 0 r s).2) hxStar u v hu hv, ?_⟩
  have hlen : len (u - v) ≤ len u + len v := by
    simpa only [sub_zero, zero_sub, len_neg] using len_sub_le u 0 v
  have hp₂ : 0 ≤ p - 2 := by linarith
  have hpow : len (u - v) ^ p = len (u - v) ^ (p - 2) * len (u - v) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (len_nonneg _) hp₂
      (by norm_num : (0 : ℝ) ≤ (2 : ℕ))]
    congr 1
    push_cast
    ring
  calc
    _ = cStar * len (u - v) ^ (p - 2) * len (u - v) ^ (2 : ℕ) := by
      rw [hpow]
      exact (mul_assoc cStar _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (len_nonneg _) hlen hp₂) hc) (sq_nonneg _)

end PLaplace.Paper.centerlem

end
