/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Scales

/-!
# The good event forces `M_s = M_t`

* `sheetAll_of_shape`: good profiles and the shape bound of a slab give all sheet events;
* `midSup_eq_of_profileGood`: on good profiles, two slabs with the sheet events and with
  `F ◇ S₁ = F ◇ S₂` for the patched function `F` give the same value of `midSup H_i V_i`
  (Dauvergne–Zhang arXiv:2412.13032, end of the proof of Proposition 3.9).
-/

public section

open Set

namespace KPZIdentification.DZ.Coupling

variable {k : ℕ} {ℓ c A θ τ : ℝ} {y : Fin k → ℝ} {H V : Fin k → C(ℝ, ℝ)} {S S₁ S₂ : C(ℝ × ℝ, ℝ)}

/-- The shape error in the window. -/
theorem SheetShape.window (hs : ScaleOK ℓ c A θ y) (hlog : Real.log (c ^ 3) = -ℓ)
    (hS : SheetShape ℓ c S) {z : ℝ} (hz : |z| ≤ ℓ ^ 2) (x : ℝ) :
    |S (x, z) + (x - z) ^ 2 / c ^ 3| ≤ c * ℓ ^ 4 + 16 * ℓ * c * |x - z| := by
  have h0 := hs.hℓ0; have hc := hs.hc; have hℓ := hs.hℓ
  set u := |x| + |z|
  have hu : 0 ≤ u := by positivity
  have hux : u ≤ 2 * ℓ ^ 2 + |x - z| := by
    have := abs_add_le (x - z) z
    rw [sub_add_cancel] at this
    linarith
  have hlog2 := tailStep_log_sq_le (by linarith : (1 : ℝ) ≤ 8 + 2 * u)
  have hroot : (c ^ 3) ^ ((1 : ℝ) / 3) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have h1 : tailStepErr (c ^ 3) u ≤ c * (64 + 16 * u + 2 * ℓ ^ 2) := by
    unfold tailStepErr
    rw [hroot, hlog, sub_neg_eq_add]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    nlinarith [sq_nonneg (Real.log (8 + 2 * u) - ℓ)]
  have h2 : 64 + 16 * u + 2 * ℓ ^ 2 ≤ ℓ ^ 3 + 16 * |x - z| := by
    have : 300 * ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith [sq_nonneg ℓ]
    nlinarith
  calc _ ≤ ℓ * tailStepErr (c ^ 3) u := hS x z
    _ ≤ ℓ * (c * (ℓ ^ 3 + 16 * |x - z|)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)) h0.le
    _ = _ := by ring

/-- The crude upper bound of the slab. -/
theorem SheetShape.crude (hs : ScaleOK ℓ c A θ y) (hS : SheetShape ℓ c S) (x z : ℝ) :
    S (x, z) ≤ -(x - z) ^ 2 + ℓ * (136 + 16 * (|x| + |z|)) := by
  have hc3 : 0 < c ^ 3 := pow_pos hs.hc 3
  have hc1 : c ^ 3 ≤ 1 := pow_le_one₀ hs.hc.le hs.hc1
  have h1 := (abs_le.mp (hS x z)).2
  have h2 := mul_le_mul_of_nonneg_left
    (tailStepErr_le_lin hc3 hc1 (by positivity : 0 ≤ |x| + |z|)) hs.hℓ0.le
  have h3 : (x - z) ^ 2 ≤ (x - z) ^ 2 / c ^ 3 := le_div_self (sq_nonneg _) hc3 hc1
  linarith

/-- **Good profiles and the shape bound give every sheet event.** -/
theorem sheetAll_of_shape (hs : ScaleOK ℓ c A θ y) (hp : ProfileGood ℓ c A τ y H V)
    (hlog : Real.log (c ^ 3) = -ℓ) (hS : SheetShape ℓ c S) : SheetAll ℓ c H V S := by
  have hc3 : 0 < c ^ 3 := pow_pos hs.hc 3
  have h0 := hs.hℓ0; have hℓ := hs.hℓ; have hA := hs.hA; have hA0 := hs.hA0
  have hwin : ∀ z, |z| ≤ ℓ ^ 2 → ∀ x, |S (x, z) + (x - z) ^ 2 / c ^ 3| ≤
      c * ℓ ^ 4 + 16 * ℓ * c * |x - z| := fun z hz x => hS.window hs hlog hz x
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · exact sheetNear_of_shape hc3 hs.hg (fun z hz x => hs.mod_H hp i hz x) hwin hs.num0 hs.num1
      hs.num2
  · refine sheetFar_of_shape (Λ := 2 * ℓ ^ 2) hc3 hA0 h0.le (fun z hz x => hs.mod_H hp i hz x)
      hwin (fun x z => ?_) (fun x z => hS.crude hs x z) hs.num3 ?_ ?_
    · have h1 := (abs_le.mp (hp.growth i x)).2
      have h2 := (abs_le.mp (hp.growth i z)).1
      linarith
    · nlinarith
    · have h1 : (A + 16 * ℓ) ^ 2 ≤ (17 * ℓ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : 90000 * ℓ ^ 2 ≤ (ℓ ^ 2) ^ 2 := by
        have h3 : 90000 ≤ ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ℓ)]
      nlinarith
  · exact sheetNear_of_shape hc3 hs.hg (fun z _ x => hs.mod_F hp x z) hwin hs.num0 hs.num1 hs.num2

/-- Outside the window `H_i + V_i` is far below its value at `0`. -/
theorem ProfileGood.far (hp : ProfileGood ℓ c A τ y H V) (hs : ScaleOK ℓ c A θ y) (hθ : 0 < θ)
    (hθτ : θ ≤ τ) (hτ1 : τ ≤ 1) (i : Fin k) {z : ℝ} (hz : ℓ ^ 2 < |z|) :
    H i z + V i z + z ^ 2 / 4 ≤ H i 0 + V i 0 - 4 * slackEta ℓ c := by
  have hτ : 0 < τ := hθ.trans_le hθτ
  have h0 := hs.hℓ0; have hℓ := hs.hℓ; have hA := hs.hA; have hy := hs.hy i
  have h1 := (abs_le.mp (hp.growth i z)).2
  have h2 := (abs_le.mp (hp.col i z)).2
  have h3 := (abs_le.mp (hp.col i 0)).1
  rw [abs_zero, zero_add, zero_sub, neg_sq] at h3
  have h4 : (z - y i) ^ 2 ≤ (z - y i) ^ 2 / τ := le_div_self (sq_nonneg _) hτ hτ1
  have hy2 : y i ^ 2 ≤ ℓ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h5 : y i ^ 2 / τ ≤ ℓ ^ 3 := by
    rw [div_le_iff₀ hτ]
    have : 1 ≤ ℓ * τ := hs.hθ.trans (mul_le_mul_of_nonneg_left hθτ h0.le)
    nlinarith [sq_nonneg ℓ]
  have h6 : z ^ 2 / 2 - y i ^ 2 ≤ (z - y i) ^ 2 := by nlinarith [sq_nonneg (z - 2 * y i)]
  have hη := hs.slack_le
  have h7 : A * |z| ≤ ℓ * |z| := mul_le_mul_of_nonneg_right hA (abs_nonneg z)
  have h8 : ℓ * |y i| ≤ ℓ ^ 2 := by nlinarith
  have ez : z ^ 2 = |z| * |z| := by rw [← sq, sq_abs]
  have h9 : ℓ ^ 2 * |z| ≤ |z| * |z| := mul_le_mul_of_nonneg_right hz.le (abs_nonneg z)
  have h10 : 300 * (ℓ * |z|) ≤ ℓ ^ 2 * |z| := by
    have : 300 * ℓ ≤ ℓ ^ 2 := by nlinarith
    nlinarith [abs_nonneg z]
  have h11 : ℓ ^ 4 ≤ |z| * |z| := by nlinarith [abs_nonneg z, sq_nonneg ℓ]
  have h12 : 300 * ℓ ^ 3 ≤ ℓ ^ 4 := by nlinarith [pow_pos h0 3]
  have h13 : 300 * ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith [sq_nonneg ℓ]
  have h14 : 300 * ℓ ≤ ℓ ^ 2 := by nlinarith
  rw [ez] at h6 ⊢
  linarith

/-- `H_i + V_i` is bounded above. -/
theorem ProfileGood.isLUB (hp : ProfileGood ℓ c A τ y H V) (hs : ScaleOK ℓ c A θ y) (hθ : 0 < θ)
    (hθτ : θ ≤ τ) (hτ1 : τ ≤ 1) (i : Fin k) :
    IsLUB (range fun z => H i z + V i z) (⨆ z, H i z + V i z) := by
  have hcont : Continuous fun z => H i z + V i z := (H i).continuous.add (V i).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -ℓ ^ 2) (b := ℓ ^ 2)).bddAbove_image hcont.continuousOn
  refine isLUB_ciSup ⟨max B (H i 0 + V i 0), ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases le_or_gt |z| (ℓ ^ 2) with h | h
  · exact (hB ⟨z, abs_le.mp h, rfl⟩).trans (le_max_left _ _)
  · have h1 := hp.far hs hθ hθτ hτ1 i h
    have := hs.hη
    have := sq_nonneg z
    exact le_trans (by linarith) (le_max_right _ _)

/-- Near a good endpoint the patched function and `H_i` differ by a constant. -/
theorem profileF_sub_eq (hs : ScaleOK ℓ c A θ y) (hp : ProfileGood ℓ c A τ y H V) {i : Fin k}
    {z : ℚ} (hz : |(z : ℝ)| ≤ ℓ ^ 2)
    (hmax : (⨆ z, H i z + V i z) - 8 * slackEta ℓ c < H i z + V i z) {x : ℝ}
    (hx : |x - z| < 3 * gridG ℓ c) :
    profileF ℓ c H V x - profileF ℓ c H V z = H i x - H i z := by
  have hg := hs.hg
  have h3 := hs.three_g_le
  have hw := hs.window_le
  have hz' := abs_le.mp hz
  have hx' := abs_lt.mp hx
  have ha : gridA ℓ = -(ℓ ^ 2 + 1) := rfl
  refine patch_sub_eq hg.le ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    fun m hm hne => ?_
  have hmeet : |(z : ℝ) - (gridA ℓ + m * gridG ℓ c)| < 4 * gridG ℓ c := by
    rw [abs_lt]
    rcases le_total (z : ℝ) x with h | h
    · have := cellClip_ne h hne
      constructor <;> linarith [this.1, this.2]
    · have := cellClip_ne h hne.symm
      constructor <;> linarith [this.1, this.2]
  have hsel : CellSel (gridA ℓ) (gridG ℓ c) (8 * slackEta ℓ c) H V i m := by
    refine ⟨z, hmeet, ?_⟩
    rw [iSup_rat_eq (φ := fun z => H i z + V i z) ((H i).continuous.add (V i).continuous)]
    exact hmax
  exact ⟨hsel, fun j hj => (hp.agree i j).real hg hm hsel hj⟩

/-- **`M_s = M_t` on the good event.** -/
theorem midSup_eq_of_profileGood (hs : ScaleOK ℓ c A θ y) (hp : ProfileGood ℓ c A τ y H V)
    (hθ : 0 < θ) (hθτ : θ ≤ τ) (hτ1 : τ ≤ 1) (h1 : SheetAll ℓ c H V S₁) (h2 : SheetAll ℓ c H V S₂)
    (heq : ∀ q : ℚ, supE (profileF ℓ c H V) S₁ q = supE (profileF ℓ c H V) S₂ q) (i : Fin k) :
    midSup (H i) (V i) S₁ = midSup (H i) (V i) S₂ := by
  have hY := hp.isLUB hs hθ hθτ hτ1 i
  refine midSup_eq_of_good (F := profileF ℓ c H V) hs.hg hs.hη (sq_nonneg ℓ) ?_ hY
    (fun z hz => ?_) (fun z hz => hs.cover hz)
    (fun z hz hmax x hx => profileF_sub_eq hs hp hz hmax hx)
    (h1.1 i).1 (h1.1 i).2 (h2.1 i).1 (h2.1 i).2 h1.2 h2.2 heq
  · have := hs.slack_le
    have hℓ := hs.hℓ
    have : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  · have := hp.far hs hθ hθτ hτ1 i hz
    have := hY.1 ⟨0, rfl⟩
    simp only at this
    linarith

end KPZIdentification.DZ.Coupling

end
