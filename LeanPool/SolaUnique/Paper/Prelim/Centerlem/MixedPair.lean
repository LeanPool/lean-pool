/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.InsidePair
public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.OutsidePair
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.IntermediateValue

/-! # Centerlem: Mixed Pair -/

public section

open MeasureTheory

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem unique_crossing (u v : Fin n → ℝ) (hu : len u < 3) (hv : 3 < len v) :
    ∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧ len ((1 - t) • u + t • v) = 3 := by
  let f := fun t : ℝ => len ((1 - t) • u + t • v)
  have hf : Continuous f :=
    continuous_len.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have h₀ : f 0 = len u := by simp [f]
  have h₁ : f 1 = len v := by simp [f]
  have h₃ : (3 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [h₀, h₁]
    exact ⟨hu.le, hv.le⟩
  obtain ⟨t, ht, ht₃⟩ := intermediate_value_Icc zero_le_one hf.continuousOn h₃
  have ht₀ : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    exact hu.ne (h₀.symm.trans ht₃)
  have ht₁ : t < 1 := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    exact hv.ne (ht₃.symm.trans h₁)
  have hlt {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : f s = 3) : f r < 3 := by
    have hs₀ : 0 < s := hr.trans_lt hrs
    have hq₀ : 0 ≤ r / s := div_nonneg hr hs₀.le
    have hq₁ : r / s < 1 := (div_lt_one hs₀).2 hrs
    have hsplit : (1 - r) • u + r • v =
        (1 - r / s) • u + (r / s) • ((1 - s) • u + s • v) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hs₀.ne']
      ring
    change len ((1 - r) • u + r • v) < 3
    rw [hsplit]
    calc
      _ ≤ len ((1 - r / s) • u) + len ((r / s) • ((1 - s) • u + s • v)) := len_add_le _ _
      _ = (1 - r / s) * len u + (r / s) * 3 := by
        rw [len_smul_of_nonneg (sub_nonneg.mpr hq₁.le), len_smul_of_nonneg hq₀]
        change _ + (r / s) * f s = _
        rw [hs]
      _ < (1 - r / s) * 3 + (r / s) * 3 := by
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu (sub_pos.mpr hq₁)) le_rfl
      _ = _ := by ring
  refine ⟨t, ⟨⟨ht₀, ht₁⟩, ht₃⟩, ?_⟩
  rintro s ⟨hs, hs₃⟩
  rcases lt_trichotomy s t with h | h | h
  · exact ((hlt hs.1.le h ht₃).ne hs₃).elim
  · exact h
  · exact ((hlt ht₀.le h hs₃).ne ht₃).elim

private theorem segment_projection {p c ℓ : ℝ}
    {w₁ w₂ e : Fin n → ℝ} (hℓ : 0 < ℓ) (hd : w₂ - w₁ = ℓ • e)
    (hlen : len (w₂ - w₁) = ℓ) (b : (Fin n → ℝ) → (Fin n → ℝ))
    (h : c * len (w₂ - w₁) ^ p ≤ dot (b w₂ - b w₁) (w₂ - w₁)) :
    c * ℓ ^ (p - 1) ≤ dot (b w₂ - b w₁) e := by
  rw [hlen, hd, dot_smul] at h
  apply (mul_le_mul_iff_right₀ hℓ).mp
  have hpow : ℓ ^ (p - 1) * ℓ = ℓ ^ p := by
    rw [← Real.rpow_add_one hℓ.ne', show p - 1 + 1 = p by ring]
  calc
    ℓ * (c * ℓ ^ (p - 1)) = c * ℓ ^ p := by rw [← hpow]; ring
    _ ≤ _ := h

private theorem sum_power_lower {p l₁ l₂ : ℝ} (hp : 2 < p) (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) :
    (2 : ℝ) ^ (2 - p) * (l₁ + l₂) ^ (p - 1) ≤ l₁ ^ (p - 1) + l₂ ^ (p - 1) := by
  have hj := NNReal.coe_le_coe.mpr
    (NNReal.rpow_add_le_mul_rpow_add_rpow ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ (show 1 ≤ p - 1 by linarith))
  change (l₁ + l₂) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1 - 1) * (l₁ ^ (p - 1) + l₂ ^ (p - 1)) at hj
  have h := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - p))
  rwa [← mul_assoc, ← Real.rpow_add (by norm_num),
    show 2 - p + (p - 1 - 1) = 0 by ring, Real.rpow_zero, one_mul] at h

private theorem splitting_estimates {p ν cStar : ℝ} (hp : 2 < p) (hc : 0 ≤ cStar) (hν : 0 < ν)
    (b : (Fin n → ℝ) → (Fin n → ℝ)) (u v : Fin n → ℝ) (hu : len u < 3) (hv : 3 < len v)
    (hInside : ∀ u v, len u ≤ 3 → len v ≤ 3 →
      cStar * len (u - v) ^ p ≤ dot (b u - b v) (u - v))
    (hOutside : ∀ u v, 3 ≤ len u → 3 ≤ len v →
      ν * len (u - v) ^ p ≤ dot (b u - b v) (u - v))
    (t : ℝ) (ht : t ∈ Set.Ioo 0 1) (ht₃ : len ((1 - t) • u + t • v) = 3) :
    let w := (1 - t) • u + t • v
    let d := len (v - u)
    let e := d⁻¹ • (v - u)
    let l₁ := len (w - u)
    let l₂ := len (v - w)
    w - u = l₁ • e ∧ v - w = l₂ • e ∧ l₁ + l₂ = d ∧
      cStar * l₁ ^ (p - 1) ≤ dot (b w - b u) e ∧ ν * l₂ ^ (p - 1) ≤ dot (b v - b w) e ∧
      ((2 : ℝ) ^ (2 - p) * min ν (min cStar 1)) * len (u - v) ^ p ≤
        dot (b u - b v) (u - v) := by
  intro w d e l₁ l₂
  have ht₀ : 0 < t := ht.1
  have ht₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have hd : 0 < d := by
    refine lt_of_le_of_ne (len_nonneg _) (Ne.symm ?_)
    intro hz
    have hzero : v - u = 0 := norm_eq_zero.mp
      (le_antisymm ((show len (v - u) = 0 from hz) ▸ norm_le_len (v - u)) (norm_nonneg _))
    exact (hu.trans hv).ne (congrArg len (sub_eq_zero.mp hzero).symm)
  have hwu : w - u = t • (v - u) := by
    ext i
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hvw : v - w = (1 - t) • (v - u) := by
    ext i
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h₁ : l₁ = t * d := by
    change len (w - u) = _
    rw [hwu, len_smul_of_nonneg ht₀.le]
  have h₂ : l₂ = (1 - t) * d := by
    change len (v - w) = _
    rw [hvw, len_smul_of_nonneg ht₁.le]
  have h₁e : w - u = l₁ • e := by
    rw [hwu, h₁]
    change _ = (t * d) • (d⁻¹ • (v - u))
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
  have h₂e : v - w = l₂ • e := by
    rw [hvw, h₂]
    change _ = ((1 - t) * d) • (d⁻¹ • (v - u))
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
  have hsum : l₁ + l₂ = d := by rw [h₁, h₂]; ring
  have h₁pos : 0 < l₁ := by rw [h₁]; exact mul_pos ht₀ hd
  have h₂pos : 0 < l₂ := by rw [h₂]; exact mul_pos ht₁ hd
  have hproj₁ := segment_projection h₁pos h₁e rfl b
    (hInside w u ht₃.le hu.le)
  have hproj₂ := segment_projection h₂pos h₂e rfl b
    (hOutside v w hv.le ht₃.ge)
  refine ⟨h₁e, h₂e, hsum, hproj₁, hproj₂, ?_⟩
  let c := min ν (min cStar 1)
  have hc₀ : 0 ≤ c := le_min hν.le (le_min hc zero_le_one)
  have hc₁ : c ≤ cStar := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂ : c ≤ ν := min_le_left _ _
  have hdir : d • e = v - u := by
    change d • (d⁻¹ • (v - u)) = _
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hdir' : u - v = (-d) • e := by rw [neg_smul, hdir, neg_sub]
  have hdot : dot (b u - b v) (u - v) =
      (dot (b w - b u) e + dot (b v - b w) e) * d := by
    rw [hdir', dot_smul, dot_sub_left, dot_sub_left, dot_sub_left]
    ring
  have hpow : d ^ p = d ^ (p - 1) * d := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    exact Real.rpow_add_one hd.ne' _
  rw [len_sub_comm u v]
  change ((2 : ℝ) ^ (2 - p) * c) * d ^ p ≤ _
  calc
    _ = c * ((2 : ℝ) ^ (2 - p) * (l₁ + l₂) ^ (p - 1)) * d := by rw [hsum, hpow]; ring
    _ ≤ c * (l₁ ^ (p - 1) + l₂ ^ (p - 1)) * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_power_lower hp h₁pos.le h₂pos.le) hc₀) hd.le
    _ = (c * l₁ ^ (p - 1) + c * l₂ ^ (p - 1)) * d := by rw [mul_add]
    _ ≤ (dot (b w - b u) e + dot (b v - b w) e) * d := by
      apply mul_le_mul_of_nonneg_right _ hd.le
      exact add_le_add
        ((mul_le_mul_of_nonneg_right hc₁ (Real.rpow_nonneg h₁pos.le _)).trans hproj₁)
        ((mul_le_mul_of_nonneg_right hc₂ (Real.rpow_nonneg h₂pos.le _)).trans hproj₂)
    _ = _ := hdot.symm

/-- `centerlem#mixed-pair`: split a mixed pair at its unique crossing
of the radius-three sphere. The two directional bounds give the stated global coefficient. -/
theorem mixed_pair (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let ν₁ : ℝ := (2 : ℝ) ^ (2 - p) * min ν (min cStar 1)
    ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (bScaled : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, len u ≤ 3 → len v ≤ 3 →
        cStar * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v)) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, 3 ≤ len u → 3 ≤ len v →
        ν * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v)) →
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, len u < 3 → 3 < len v →
        let w := fun t : ℝ => (1 - t) • u + t • v
        let d := len (v - u)
        let e := d⁻¹ • (v - u)
        (∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧ len (w t) = 3) ∧
        ∀ t : ℝ, t ∈ Set.Ioo 0 1 → len (w t) = 3 →
          let l₁ := len (w t - u)
          let l₂ := len (v - w t)
          w t - u = l₁ • e ∧ v - w t = l₂ • e ∧ l₁ + l₂ = d ∧
            cStar * l₁ ^ (p - 1) ≤ dot (bScaled x (w t) - bScaled x u) e ∧
            ν * l₂ ^ (p - 1) ≤ dot (bScaled x v - bScaled x (w t)) e ∧
            ν₁ * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v) := by
  intro Λ' cStar ν₁ n Ω bScaled hInside hOutside
  have hc : 0 ≤ cStar := by
    dsimp [cStar, Λ']
    have hΛ : 0 ≤ Λ := (hν.trans hνΛ).le
    positivity
  filter_upwards [hInside, hOutside] with x hi ho u v hu hv
  exact ⟨unique_crossing u v hu hv,
    fun t ht ht₃ => splitting_estimates hp hc hν (bScaled x) u v hu hv hi ho t ht ht₃⟩

end PLaplace.Paper.centerlem

end
