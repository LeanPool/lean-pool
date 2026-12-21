/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Compare

/-!
# The parabolic shape of a sheet gives the good events

If a profile `h` has modulus `ω + κ |x - z|` at the points `z` of the window and the sheet `S`
satisfies `|S(x, z) + (x - z)²/r| ≤ e₀ + e₁ |x - z|` there, then under explicit inequalities between
the constants the near event holds (`sheetNear_of_shape`); with linear growth of `h` and a crude
bound of `S` so does the far event (`sheetFar_of_shape`). This is the localization of the argmax
in the proof of Proposition 3.9 of Dauvergne–Zhang (arXiv:2412.13032).
-/

public section

open Set

namespace KPZIdentification.DZ.Coupling

variable {h : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {a g W η ω κ e₀ e₁ r : ℝ}

theorem sheetNear_of_shape {n : ℕ} (hr : 0 < r) (hg : 0 < g)
    (hmod : ∀ z, |z| ≤ W → ∀ x, |h x - h z| ≤ ω + κ * |x - z|)
    (hS : ∀ z, |z| ≤ W → ∀ x, |S (x, z) + (x - z) ^ 2 / r| ≤ e₀ + e₁ * |x - z|)
    (he₀ : e₀ ≤ η) (h1 : 2 * r * (κ + e₁) ≤ g) (h2 : ω + e₀ + 2 * η ≤ g ^ 2 / (2 * r)) :
    SheetNear a g n W η h S := by
  refine ⟨fun q hq => ?_, fun m _ q hq hqm x hx => ?_⟩
  · refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
      (le_iSup (fun x : ℚ => ((h x + S ((x : ℝ), (q : ℝ)) : ℝ) : EReal)) q)
    have := (abs_le.mp (hS q hq q)).1
    simp only [sub_self, abs_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at this
    linarith
  · have hm := (abs_le.mp (hmod q hq x)).2
    have hs := (abs_le.mp (hS q hq x)).2
    set d := |(x : ℝ) - q|
    have hd : g ≤ d := by
      have h3 : |(x : ℝ) - (a + m * g)| ≤ |(x : ℝ) - q| + |(q : ℝ) - (a + m * g)| :=
        abs_sub_le _ _ _
      have h4 : |(q : ℝ) - (a + m * g)| ≤ g := by
        rw [abs_le]; constructor <;> linarith [hqm.1, hqm.2]
      linarith
    have e : ((x : ℝ) - q) ^ 2 / r = d ^ 2 / (2 * r) + d ^ 2 / (2 * r) := by
      rw [← sq_abs ((x : ℝ) - q)]; field_simp; ring
    have h5 : g ^ 2 / (2 * r) ≤ d ^ 2 / (2 * r) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hg.le hd 2) (by positivity)
    have h6 : (κ + e₁) * d ≤ d ^ 2 / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (h1.trans hd) (hg.le.trans hd)]
    rw [e] at hs
    linarith

theorem sheetFar_of_shape {Λ A ρ : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hmod : ∀ z, |z| ≤ W → ∀ x, |h x - h z| ≤ ω + κ * |x - z|)
    (hS : ∀ z, |z| ≤ W → ∀ x, |S (x, z) + (x - z) ^ 2 / r| ≤ e₀ + e₁ * |x - z|)
    (hgrow : ∀ x z, h x - h z ≤ Λ + A * (|x| + |z|))
    (hS' : ∀ x z, S (x, z) ≤ -(x - z) ^ 2 + ρ * (136 + 16 * (|x| + |z|)))
    (h3 : ω + e₀ + r * (κ + e₁) ^ 2 ≤ 4 * η) (h4 : 16 * (A + 16 * ρ) ≤ W)
    (h5 : Λ + 136 * ρ + (A + 16 * ρ) ^ 2 ≤ W ^ 2 / 8) : SheetFar (farGain W η) h S := by
  intro q x
  unfold farGain
  split_ifs with hq
  · have hm := (abs_le.mp (hmod q hq x)).2
    have hs := (abs_le.mp (hS q hq x)).2
    set d := |(x : ℝ) - q|
    have e : ((x : ℝ) - q) ^ 2 / r = d ^ 2 / r := by rw [← sq_abs ((x : ℝ) - q)]
    have h6 : (κ + e₁) * d ≤ d ^ 2 / r + r * (κ + e₁) ^ 2 := by
      have h7 : d ^ 2 / r + r * (κ + e₁) ^ 2 - (κ + e₁) * d =
          ((d - r * (κ + e₁) / 2) ^ 2 + 3 / 4 * (r * (κ + e₁)) ^ 2) / r := by
        field_simp; ring
      have h8 : 0 ≤ ((d - r * (κ + e₁) / 2) ^ 2 + 3 / 4 * (r * (κ + e₁)) ^ 2) / r := by positivity
      linarith
    rw [e] at hs
    linarith
  · rw [not_le] at hq
    have hg := hgrow x q
    have hs := hS' x q
    set D := A + 16 * ρ
    have hD : 0 ≤ D := by positivity
    have h6 : |(x : ℝ)| ≤ |(x : ℝ) - q| + |(q : ℝ)| := by
      have := abs_add_le ((x : ℝ) - q) q; rwa [sub_add_cancel] at this
    have h7 : D * |(x : ℝ)| ≤ D * (|(x : ℝ) - q| + |(q : ℝ)|) := mul_le_mul_of_nonneg_left h6 hD
    have h8 : D * |(x : ℝ) - q| ≤ (x - q : ℝ) ^ 2 + D ^ 2 := by
      rw [← sq_abs ((x : ℝ) - q)]; nlinarith [sq_nonneg (|(x : ℝ) - q| - D)]
    have hW : 0 ≤ W := le_trans (by positivity) h4
    have h9 : 16 * D * |(q : ℝ)| ≤ |(q : ℝ)| * |(q : ℝ)| :=
      mul_le_mul_of_nonneg_right (h4.trans hq.le) (abs_nonneg _)
    have h10 : W ^ 2 ≤ |(q : ℝ)| ^ 2 := pow_le_pow_left₀ hW hq.le 2
    have e1 : A * (|(x : ℝ)| + |(q : ℝ)|) + ρ * (136 + 16 * (|(x : ℝ)| + |(q : ℝ)|)) =
        D * |(x : ℝ)| + D * |(q : ℝ)| + 136 * ρ := by simp only [D]; ring
    have e2 : (q : ℝ) ^ 2 = |(q : ℝ)| * |(q : ℝ)| := by rw [← sq, sq_abs]
    have e3 : |(q : ℝ)| ^ 2 = |(q : ℝ)| * |(q : ℝ)| := sq _
    nlinarith

/-- A modulus at the grid points gives a modulus at every point of the cells. -/
theorem modulus_of_grid {H : C(ℝ, ℝ)} {p z ω₀ κ₀ : ℝ} (hκ : 0 ≤ κ₀) (hκg : κ₀ * g ≤ ω₀)
    (hz : z ∈ Icc p (p + g)) (hH : ∀ x, |H x - H p| ≤ ω₀ + κ₀ * |x - p|) (x : ℝ) :
    |H x - H z| ≤ 4 * ω₀ + κ₀ * |x - z| := by
  have h1 := hH x
  have h2 := hH z
  have h3 : |z - p| ≤ g := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have h4 : |x - p| ≤ |x - z| + |z - p| := abs_sub_le _ _ _
  have h5 : |H x - H z| ≤ |H x - H p| + |H p - H z| := abs_sub_le _ _ _
  rw [abs_sub_comm (H p)] at h5
  nlinarith [mul_le_mul_of_nonneg_left h4 hκ, mul_le_mul_of_nonneg_left h3 hκ]

end KPZIdentification.DZ.Coupling

end
