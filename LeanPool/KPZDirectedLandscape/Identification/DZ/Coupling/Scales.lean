/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.CellAgree
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.ShapeGood
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepErr

/-!
# The scales of the coupling and the good profiles

With `r = t - s`, `c = r^{1/3}` and `ℓ = -log r`, Dauvergne–Zhang (arXiv:2412.13032, §3.3) use the
spatial scale `log¹⁰(r) r^{2/3} = ℓ¹⁰ c²` and the height scale `log¹⁰(r) r^{1/3} = ℓ¹⁰ c`. Here the
grid step is `ℓ¹⁰ c² / 8`, the height slack `η = ℓ¹⁰ c / 8` and the window `[-ℓ², ℓ²]`.

`ProfileGood` collects the bounds on the profiles `H_i = R_i ◇ L_{0,s}` and `V_i = M_{t,1}(·, y_i)`,
`SheetShape` the shape bound of a middle slab. Together they give the good events of
`SheetGood.lean` for each `H_i` and for the patched function `profileF`.
-/

public section

open Set

namespace KPZIdentification.DZ.Coupling

/-- The grid step. -/
@[expose] noncomputable def gridG (ℓ c : ℝ) : ℝ := ℓ ^ 10 * c ^ 2 / 8

/-- The height slack. -/
@[expose] noncomputable def slackEta (ℓ c : ℝ) : ℝ := ℓ ^ 10 * c / 8

/-- The left end of the grid. -/
@[expose] noncomputable def gridA (ℓ : ℝ) : ℝ := -(ℓ ^ 2 + 1)

/-- The number of cells. -/
@[expose] noncomputable def gridN (ℓ c : ℝ) : ℕ := ⌈2 * (ℓ ^ 2 + 1) / gridG ℓ c⌉₊

/-- The scales are small enough for the constants `A` (slope), `θ` (time margin), `y`. -/
structure ScaleOK {k : ℕ} (ℓ c A θ : ℝ) (y : Fin k → ℝ) : Prop where
  hℓ : 300 ≤ ℓ
  hc : 0 < c
  hcℓ : ℓ ^ 10 * c ≤ 1
  hA0 : 0 ≤ A
  hA : A ≤ ℓ
  hy : ∀ i, |y i| ≤ ℓ
  hθ : 1 ≤ ℓ * θ

/-- The good event for the profiles `H_i`, `V_i`, with `τ = 1 - t`. -/
structure ProfileGood {k : ℕ} (ℓ c A τ : ℝ) (y : Fin k → ℝ) (H V : Fin k → C(ℝ, ℝ)) : Prop where
  grid : ∀ i, ∀ m < gridN ℓ c, ∀ x, |H i x - H i (gridA ℓ + m * gridG ℓ c)| ≤
    ℓ ^ 6 * c + 8 / (ℓ ^ 4 * c) * |x - (gridA ℓ + m * gridG ℓ c)|
  growth : ∀ i x, |H i x - H i 0| ≤ ℓ ^ 2 + A * |x|
  col : ∀ i z, |V i z + (z - y i) ^ 2 / τ| ≤ ℓ * (136 + 16 * (|z| + |y i|))
  agree : ∀ i j, CellAgree (gridA ℓ) (gridG ℓ c) (8 * slackEta ℓ c) (gridN ℓ c) H V i j

/-- The shape bound of a slab of duration `c ^ 3` with constant `ℓ`. -/
@[expose] def SheetShape (ℓ c : ℝ) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ x z : ℝ, |S (x, z) + (x - z) ^ 2 / c ^ 3| ≤ ℓ * tailStepErr (c ^ 3) (|x| + |z|)

/-- The patched function of the profiles. -/
@[expose] noncomputable def profileF {k : ℕ} (ℓ c : ℝ) (H V : Fin k → C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  patch (gridA ℓ) (gridG ℓ c) (gridN ℓ c) (CellSel (gridA ℓ) (gridG ℓ c) (8 * slackEta ℓ c) H V) H

/-- All good events of a sheet, for every profile and the patched function. -/
@[expose] def SheetAll {k : ℕ} (ℓ c : ℝ) (H V : Fin k → C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ i, SheetNear (gridA ℓ) (gridG ℓ c) (gridN ℓ c) (ℓ ^ 2) (slackEta ℓ c) (H i) S ∧
    SheetFar (farGain (ℓ ^ 2) (slackEta ℓ c)) (H i) S) ∧
  SheetNear (gridA ℓ) (gridG ℓ c) (gridN ℓ c) (ℓ ^ 2) (slackEta ℓ c) (profileF ℓ c H V) S

variable {k : ℕ} {ℓ c A θ τ : ℝ} {y : Fin k → ℝ} {H V : Fin k → C(ℝ, ℝ)}

namespace ScaleOK

variable (hs : ScaleOK ℓ c A θ y)
include hs

theorem hℓ0 : 0 < ℓ := by linarith [hs.hℓ]

theorem hc1 : c ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ℓ ^ 10 := one_le_pow₀ (by linarith [hs.hℓ])
  nlinarith [hs.hcℓ, hs.hc]

theorem hg : 0 < gridG ℓ c := by
  have := hs.hℓ0; have := hs.hc; unfold gridG; positivity

theorem hη : 0 < slackEta ℓ c := by
  have := hs.hℓ0; have := hs.hc; unfold slackEta; positivity

theorem three_g_le : 3 * gridG ℓ c ≤ 1 := by
  have h1 := hs.hcℓ
  have h2 := hs.hc1
  have h3 := hs.hc
  have : ℓ ^ 10 * c ^ 2 ≤ 1 := by
    calc ℓ ^ 10 * c ^ 2 = (ℓ ^ 10 * c) * c := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h3.le zero_le_one
      _ = 1 := one_mul 1
  unfold gridG; linarith

theorem pow_ten_ge : 300 ^ 4 * ℓ ^ 6 ≤ ℓ ^ 10 := by
  have h := pow_le_pow_left₀ (by norm_num) hs.hℓ 4
  calc 300 ^ 4 * ℓ ^ 6 ≤ ℓ ^ 4 * ℓ ^ 6 :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hs.hℓ0.le 6)
    _ = ℓ ^ 10 := by ring

theorem window_le : ℓ ^ 2 + 1 ≤ gridA ℓ + gridN ℓ c * gridG ℓ c := by
  have h1 : 2 * (ℓ ^ 2 + 1) / gridG ℓ c ≤ gridN ℓ c := Nat.le_ceil _
  rw [div_le_iff₀ hs.hg] at h1
  unfold gridA
  linarith

theorem cover {z : ℝ} (hz : |z| ≤ ℓ ^ 2) : ∃ m < gridN ℓ c,
    z ∈ Icc (gridA ℓ + m * gridG ℓ c) (gridA ℓ + (m + 1) * gridG ℓ c) := by
  have hg := hs.hg
  have hw := hs.window_le
  have hz' := abs_le.mp hz
  have h0 : 0 ≤ (z - gridA ℓ) / gridG ℓ c := by
    refine div_nonneg ?_ hg.le; unfold gridA; linarith
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((z - gridA ℓ) / gridG ℓ c)
  rw [le_div_iff₀ hg] at h1
  rw [div_lt_iff₀ hg] at h2
  refine ⟨⌊(z - gridA ℓ) / gridG ℓ c⌋₊, ?_, by linarith, by linarith⟩
  have h3 : ((⌊(z - gridA ℓ) / gridG ℓ c⌋₊ : ℕ) : ℝ) * gridG ℓ c < gridN ℓ c * gridG ℓ c := by
    linarith
  exact_mod_cast lt_of_mul_lt_mul_right h3 hg.le

theorem slope_mul_grid : 8 / (ℓ ^ 4 * c) * gridG ℓ c = ℓ ^ 6 * c := by
  have := hs.hℓ0.ne'; have := hs.hc.ne'
  unfold gridG; field_simp

/-- The modulus of the profiles in the window. -/
theorem mod_H (hp : ProfileGood ℓ c A τ y H V) (i : Fin k) {z : ℝ} (hz : |z| ≤ ℓ ^ 2) (x : ℝ) :
    |H i x - H i z| ≤ 8 * (ℓ ^ 6 * c) + 4 * (8 / (ℓ ^ 4 * c)) * |x - z| := by
  obtain ⟨m, hm, hzm⟩ := hs.cover hz
  have hκ : 0 ≤ 8 / (ℓ ^ 4 * c) := by have := hs.hℓ0; have := hs.hc; positivity
  have hω : 0 ≤ ℓ ^ 6 * c := by have := hs.hℓ0; have := hs.hc; positivity
  have h := modulus_of_grid hκ hs.slope_mul_grid.le
    (p := gridA ℓ + m * gridG ℓ c) ⟨hzm.1, by linarith [hzm.2]⟩ (hp.grid i m hm) x
  have := mul_nonneg hκ (abs_nonneg (x - z))
  linarith

/-- The modulus of the patched function. -/
theorem mod_F (hp : ProfileGood ℓ c A τ y H V) (x z : ℝ) :
    |profileF ℓ c H V x - profileF ℓ c H V z| ≤
      8 * (ℓ ^ 6 * c) + 4 * (8 / (ℓ ^ 4 * c)) * |x - z| := by
  have hg := hs.hg
  have hκ : 0 ≤ 8 / (ℓ ^ 4 * c) := by have := hs.hℓ0; have := hs.hc; positivity
  have hω : 0 ≤ ℓ ^ 6 * c := by have := hs.hℓ0; have := hs.hc; positivity
  have hsg := hs.slope_mul_grid
  refine (abs_patch_sub_le hg _ (B := 4 * (ℓ ^ 6 * c)) (by positivity) ?_ x z).trans (le_of_eq ?_)
  · intro i m hm u hu v hv
    have h1 : ∀ w ∈ Icc (gridA ℓ + m * gridG ℓ c) (gridA ℓ + (m + 1) * gridG ℓ c),
        |H i w - H i (gridA ℓ + m * gridG ℓ c)| ≤ 2 * (ℓ ^ 6 * c) := by
      intro w hw
      refine (hp.grid i m hm w).trans ?_
      have h2 : |w - (gridA ℓ + m * gridG ℓ c)| ≤ gridG ℓ c := by
        rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
      have := mul_le_mul_of_nonneg_left h2 hκ
      linarith
    have h3 := h1 u hu
    have h4 := h1 v hv
    rw [abs_sub_comm] at h4
    linarith [abs_sub_le (H i u) (H i (gridA ℓ + m * gridG ℓ c)) (H i v)]
  · rw [← hsg]; field_simp; ring

/-- `4 κ₀ c ≤ 1` for the slope `κ₀ = 8 / (ℓ⁴ c)`. -/
theorem slope_mul_c : 4 * (8 / (ℓ ^ 4 * c)) * c ≤ 1 := by
  have h0 := hs.hℓ0
  have h1 := pow_le_pow_left₀ (by norm_num) hs.hℓ 4
  have e : 4 * (8 / (ℓ ^ 4 * c)) * c = 32 / ℓ ^ 4 := by
    have := h0.ne'; have := hs.hc.ne'; field_simp; norm_num
  rw [e, div_le_one (by positivity)]
  linarith

theorem num1 : 2 * c ^ 3 * (4 * (8 / (ℓ ^ 4 * c)) + 16 * ℓ * c) ≤ gridG ℓ c := by
  have hp := hs.slope_mul_c
  have h0 := hs.hℓ0; have hc := hs.hc; have hc1 := hs.hc1; have hℓ := hs.hℓ
  set p := 4 * (8 / (ℓ ^ 4 * c))
  have h1 : c ^ 2 * (p * c) ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
  have h2 : c ^ 2 * (ℓ * c ^ 2) ≤ c ^ 2 * (ℓ * 1) := by
    gcongr; exact pow_le_one₀ hc.le hc1
  have h3 : 2 + 32 * ℓ ≤ ℓ ^ 10 / 8 := by
    have h4 := hs.pow_ten_ge
    have h5 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  unfold gridG
  calc _ = 2 * (c ^ 2 * (p * c)) + 32 * (c ^ 2 * (ℓ * c ^ 2)) := by ring
    _ ≤ c ^ 2 * (2 + 32 * ℓ) := by linarith
    _ ≤ _ := by linarith

theorem pow_four_le : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ (by linarith [hs.hℓ]) (by norm_num)

theorem num2 : 8 * (ℓ ^ 6 * c) + c * ℓ ^ 4 + 2 * slackEta ℓ c ≤
    gridG ℓ c ^ 2 / (2 * c ^ 3) := by
  have hc := hs.hc
  have h1 := hs.pow_ten_ge
  have h2 := hs.pow_four_le
  have h6 : 0 ≤ ℓ ^ 6 := pow_nonneg hs.hℓ0.le 6
  have h6' : 1 ≤ ℓ ^ 6 := one_le_pow₀ (by linarith [hs.hℓ])
  have e : gridG ℓ c ^ 2 / (2 * c ^ 3) = c * (ℓ ^ 10 * ℓ ^ 10 / 128) := by
    unfold gridG; field_simp; ring
  have h3 : 8 * ℓ ^ 6 + ℓ ^ 4 + ℓ ^ 10 / 4 ≤ ℓ ^ 10 * ℓ ^ 10 / 128 := by nlinarith
  rw [e]
  unfold slackEta
  nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]

theorem num3 : 8 * (ℓ ^ 6 * c) + c * ℓ ^ 4 +
    c ^ 3 * (4 * (8 / (ℓ ^ 4 * c)) + 16 * ℓ * c) ^ 2 ≤ 4 * slackEta ℓ c := by
  have hp := hs.slope_mul_c
  have h0 := hs.hℓ0; have hc := hs.hc; have hc1 := hs.hc1; have hℓ := hs.hℓ
  have hp0 : 0 ≤ 4 * (8 / (ℓ ^ 4 * c)) * c := by positivity
  set p := 4 * (8 / (ℓ ^ 4 * c))
  have h1 : (p * c + 16 * ℓ * c ^ 2) ^ 2 ≤ (17 * ℓ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : ℓ * c ^ 2 ≤ ℓ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) h0.le
    linarith
  have h2 := hs.pow_ten_ge
  have h3 := hs.pow_four_le
  have h4 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 8 * ℓ ^ 6 + ℓ ^ 4 + (17 * ℓ) ^ 2 ≤ ℓ ^ 10 / 2 := by nlinarith
  have e : c ^ 3 * (p + 16 * ℓ * c) ^ 2 = c * (p * c + 16 * ℓ * c ^ 2) ^ 2 := by ring
  rw [e]
  unfold slackEta
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h5 hc.le]

theorem slack_le : slackEta ℓ c ≤ 1 / 8 := by unfold slackEta; linarith [hs.hcℓ]

theorem num0 : c * ℓ ^ 4 ≤ slackEta ℓ c := by
  have h1 := hs.pow_ten_ge
  have h2 := hs.pow_four_le
  have h6 : 0 ≤ ℓ ^ 6 := pow_nonneg hs.hℓ0.le 6
  have h3 : ℓ ^ 4 ≤ ℓ ^ 10 / 8 := by linarith
  unfold slackEta
  linarith [mul_le_mul_of_nonneg_left h3 hs.hc.le]

end ScaleOK

end KPZIdentification.DZ.Coupling

end
