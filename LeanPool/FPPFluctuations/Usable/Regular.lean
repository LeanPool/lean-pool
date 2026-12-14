/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Many.LowerMain
import LeanPool.FPPFluctuations.Usable.Regular.Error
import LeanPool.FPPFluctuations.Usable.Regular.Passage

/-!
# Regularity from annular tests

The short-step tests in (ann) imply (regular) by applying the annular path estimate
to free passage times, summing the errors in (annsum), and using the interior margin
to transfer to the strip metric. See paper/growth.tex, lines 710–721.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Metric
open FPPFluctuations.BoundJ FPPFluctuations.Exp FPPFluctuations.Gate
open FPPFluctuations.Record FPPFluctuations.Shift FPPFluctuations.Slab FPPFluctuations.Strip
open scoped BigOperators

namespace FPPFluctuations.Usable

universe u

private theorem regular_unitsK_bounds {A h : ℝ} (hA : 1 ≤ A)
    (he : Real.exp 1 ≤ h) (hh : (2 * A + 1) ^ 2 ≤ h) :
    (1 : ℝ) ≤ unitsK A h ∧ (unitsK A h : ℝ) ≤ h := by
  have hh₁ : 1 < h := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le he
  have hh₀ : 0 ≤ h := zero_le_one.trans hh₁.le
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hlog : 0 < A * Real.log h := mul_pos hA₀ (Real.log_pos hh₁)
  have hroot : 2 * A + 1 ≤ Real.sqrt h := Real.le_sqrt_of_sq_le hh
  have hroot₁ : 1 ≤ Real.sqrt h := (by linarith only [hA] : 1 ≤ 2 * A + 1).trans hroot
  have hlogle : Real.log h ≤ 2 * Real.sqrt h := by
    have h := Real.log_le_rpow_div hh₀ (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith only [h]
  refine ⟨by exact_mod_cast (show 1 ≤ unitsK A h from Nat.ceil_pos.mpr hlog), ?_⟩
  calc
    (unitsK A h : ℝ) ≤ A * Real.log h + 1 := (Nat.ceil_lt_add_one hlog.le).le
    _ ≤ (2 * A + 1) * Real.sqrt h := by
      linarith only [mul_le_mul_of_nonneg_left hlogle hA₀.le, hroot₁]
    _ ≤ h := by
      exact (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg h)).trans_eq
        (Real.mul_self_sqrt hh₀)

private theorem annular_outer_radius_bounds {m M Λ D ℓ : ℝ} (hm : 0 < m)
    (hℓ : 1 ≤ ℓ) (hD : 2 * Λ + (4 * M * Λ + 1) / m ≤ D) :
    2 * Λ * ℓ + (M * (2 * (2 * Λ * ℓ)) + 1) / m ≤ D * ℓ := by
  calc
    _ ≤ 2 * Λ * ℓ + (M * (2 * (2 * Λ * ℓ)) + ℓ) / m :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hℓ) hm.le)
    _ = (2 * Λ + (4 * M * Λ + 1) / m) * ℓ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hℓ)

private theorem annular_radius_le_interior_scale {D k s h : ℝ} (hD : 1 ≤ D)
    (hk : k ≤ h) (hs : 0 ≤ s) (hshi : s ≤ h ^ (4000 : ℝ))
    (hh : 4 ≤ h) (hhD : 2 * D ≤ h) :
    D * (k * s) + 2 ≤ h ^ (6000 : ℝ) := by
  have hh₁ : 1 ≤ h := by linarith only [hh]
  have hh₀ : 0 < h := zero_lt_one.trans_le hh₁
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hbig : 4 ≤ h ^ (6000 : ℝ) := hh.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num : (1 : ℝ) ≤ 6000))
  have hbound : D * (k * s) ≤ h ^ (6000 : ℝ) / 2 := by
    calc
      _ ≤ D * (h * h ^ (4000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hk hshi hs hh₀.le) hD₀
      _ = D * h ^ (4001 : ℝ) := by
        congr 1
        calc
          h * h ^ (4000 : ℝ) = h ^ (1 : ℝ) * h ^ (4000 : ℝ) := by rw [Real.rpow_one]
          _ = h ^ (4001 : ℝ) := by rw [← Real.rpow_add hh₀]; norm_num
      _ ≤ (h / 2) * h ^ (5999 : ℝ) :=
        mul_le_mul (by linarith only [hhD]) (Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num))
          (Real.rpow_nonneg hh₀.le _) (by positivity)
      _ = _ := by
        calc
          _ = (h * h ^ (5999 : ℝ)) / 2 := by ring
          _ = _ := by
            congr 1
            calc
              h * h ^ (5999 : ℝ) = h ^ (1 : ℝ) * h ^ (5999 : ℝ) := by rw [Real.rpow_one]
              _ = h ^ (6000 : ℝ) := by rw [← Real.rpow_add hh₀]; norm_num
  linarith only [hbound, hbig]

private theorem regular_strip_eq (X : Setting.{u} 1) {m M n h P R : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω) {p : ℤ × ℤ}
    (hp : IsInterior n h p) (hR : R + 2 ≤ h ^ (6000 : ℝ))
    (hP : P + (M * (2 * P) + 1) / m ≤ R)
    {x y : Pt 1} (hx : x ∈ closedBall (label p) P) (hy : y ∈ closedBall (label p) P) :
    stripDist M (X.ρ ω) n x y = X.passTime ω x y := by
  have hM : 0 ≤ M := hm.le.trans ((hX ω x).1.trans (hX ω x).2)
  have hP₀ : 0 ≤ P := dist_nonneg.trans (mem_closedBall.mp hx)
  have hPR : P ≤ R := (le_add_of_nonneg_right (by positivity)).trans hP
  have hdeep {v : Pt 1} (hv : v ∈ closedBall (label p) R) :
      2 ≤ Pt.lon v ∧ Pt.lon v ≤ n - 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp ((Infra.Slab.abs_lon_sub_le v (label p)).trans (mem_closedBall.mp
      hv))
    exact ⟨by linarith only [hp.1, hR, hl], by linarith only [hp.2, hR, hu]⟩
  have hstrip {v : Pt 1} (hv : v ∈ closedBall (label p) P) : v ∈ strip n := by
    obtain ⟨hl, hu⟩ := hdeep (closedBall_subset_closedBall hPR hv)
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  apply annular_stripDist_eq_passTime X hm hX ω (hstrip hx) (hstrip hy)
  intro v hv
  apply hdeep
  have hxy : dist x y ≤ 2 * P := by
    linarith only [dist_triangle_right x y (label p), mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hrad : (M * dist x y + 1) / m ≤ (M * (2 * P) + 1) / m :=
    div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hxy hM) le_rfl) hm.le
  exact mem_closedBall.mpr <| (dist_triangle v x (label p)).trans <|
    by linarith only [mem_closedBall.mp hv, mem_closedBall.mp hx, hrad, hP]

private theorem regular_annular_error_nonneg (X : Setting.{u} 1) {ν k r R : ℝ}
    (hν : 0 ≤ ν) (hk : 0 < k) (hr : k ≤ r) (hR : 0 ≤ R) :
    0 ≤ ν * (R / r) ^ (rhoExp / 2) * (k * envelope X (r / k)) := by
  have hr₀ : 0 < r := hk.trans_le hr
  have henv : 0 ≤ envelope X (r / k) := by
    unfold envelope
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (zero_le_one.trans (le_max_left _ _))
  positivity

/-- **USABLE-b** (eqs. ann, annsum, l.710–721). The annular tests imply
regularity on the interior strip window. -/
theorem regular_of_annTests_of_growth (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∀ c₁ : ℝ, 0 < c₁ → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₅ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ν : ℝ, 0 < ν ∧
    ∀ A : ℝ, 1 ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p → ∀ ω : X.Ω,
      (∀ j : ℕ, h ≤ 2 ^ j → (2 : ℝ) ^ j ≤ 2 ^ C₅ * (unitsK A h * s) →
        AnnTest X (label p) (2 ^ j) c₁
          (ν * (2 ^ C₅ * (unitsK A h * s) / 2 ^ j) ^ (rhoExp / 2) *
            (unitsK A h * envelope X (2 ^ j / unitsK A h))) ω) →
      Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
        (unitsK A h * envelope X s) := by
  intro c₁ hc₁ Λ hΛ
  obtain ⟨C, hC, hGrowth⟩ := hgrowth
  let T := 4 * max M 1 + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hunit : 0 < min m 1 * c₁ := mul_pos (lt_min hm one_pos) hc₁
  obtain ⟨N, hN⟩ := exists_nat_gt (T / (min m 1 * c₁))
  have hN' : T ≤ (N : ℝ) * (min m 1 * c₁) := ((div_lt_iff₀ hunit).mp hN).le
  let G := 2 * Λ + (4 * M * Λ + 1) / m
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near (le_max_left (1 : ℝ) G) (by norm_num : (1 : ℝ) < 2)
  let D : ℝ := 2 ^ (j + 1)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hG : G ≤ D := (le_max_right (1 : ℝ) G).trans hj.le
  obtain ⟨B, hB, hsum⟩ := exists_annular_error_constant X hC hGrowth hD
  let F := 2 * ((N + 1 : ℕ) : ℝ) * B
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨j + 1, ?_⟩
  intro δ hδ
  let ν := (δ / 2) / F
  have hν : 0 < ν := div_pos (half_pos hδ) hF
  have hνF : F * ν = δ / 2 := by
    dsimp [ν]
    rw [mul_comm, div_mul_cancel₀ _ hF.ne']
  refine ⟨ν, hν, ?_⟩
  intro A hA
  obtain ⟨hR, hlarge⟩ := Many.le_envelope_of_condS m M X hnorm hm hX hS (T / (δ / 2))
  refine ⟨max (max (max 4 (2 * D)) (max (Real.exp 1) ((2 * A + 1) ^ 2))) hR, ?_⟩
  intro h hh s hslo hshi n a b hn hab p hp ω htest
  let k : ℝ := unitsK A h
  let ℓ := k * s
  let H := k * envelope X s
  let R := D * ℓ
  let P := 2 * Λ * ℓ
  let e (i : ℕ) := ν * (R / 2 ^ i) ^ (rhoExp / 2) * (k * envelope X (2 ^ i / k))
  have hhl := (le_max_left _ _).trans hh
  have hhg := (le_max_left _ _).trans hhl
  have hhk := (le_max_right _ _).trans hhl
  have hh₄ : 4 ≤ h := (le_max_left _ _).trans hhg
  have hh₁ : 1 ≤ h := by linarith only [hh₄]
  obtain ⟨hk₁, hkh⟩ := regular_unitsK_bounds hA ((le_max_left _ _).trans hhk)
    ((le_max_right _ _).trans hhk)
  have hk : 0 < k := zero_lt_one.trans_le hk₁
  have hs₁ : 1 ≤ s := (Real.one_le_rpow hh₁ (by norm_num)).trans hslo
  have hℓ : 1 ≤ ℓ := one_le_mul_of_one_le_of_one_le hk₁ hs₁
  have hR₁ : 1 ≤ R := one_le_mul_of_one_le_of_one_le hD hℓ
  have houter : P + (M * (2 * P) + 1) / m ≤ R := annular_outer_radius_bounds hm hℓ hG
  have hmargin : R + 2 ≤ h ^ (6000 : ℝ) :=
    annular_radius_le_interior_scale hD hkh (zero_le_one.trans hs₁) hshi hh₄
      ((le_max_right _ _).trans hhg)
  obtain ⟨J₀, hJ₀, hJ₀'⟩ := exists_nat_pow_near hh₁ (by norm_num : (1 : ℝ) < 2)
  let J := J₀ + 1
  have hJmin : h ≤ (2 : ℝ) ^ J := hJ₀'.le
  have hJmax : (2 : ℝ) ^ J ≤ 2 * h := by
    dsimp only [J]
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hJ₀ (by norm_num)
  obtain ⟨L, hL, hL'⟩ := exists_nat_pow_near hR₁ (by norm_num : (1 : ℝ) < 2)
  have htest' : ∀ i ∈ Finset.Icc J L, AnnTest X (label p) (2 ^ i) c₁ (e i) ω := by
    intro i hi
    obtain ⟨hJi, hiL⟩ := Finset.mem_Icc.mp hi
    exact htest i (hJmin.trans (pow_le_pow_right₀ (by norm_num) hJi))
      ((pow_le_pow_right₀ (by norm_num) hiL).trans hL)
  have hnonneg : ∀ i ∈ Finset.Icc J L, 0 ≤ e i := by
    intro i hi
    exact regular_annular_error_nonneg X hν.le hk
      (hkh.trans (hJmin.trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hi).1)))
      (zero_le_one.trans hR₁)
  have hSerr : ∑ i ∈ Finset.Icc J L, e i ≤ B * ν * H :=
    hsum hk hs₁ hν.le (hkh.trans hJmin) hL
  have hcenter : T * h ≤ δ / 2 * H := by
    have hlow := hlarge h ((le_max_right _ _).trans hh) s hslo
    have h' : T * h ≤ envelope X s * (δ / 2) := by
      apply (div_le_iff₀ (half_pos hδ)).mp
      calc
        (T * h) / (δ / 2) = T / (δ / 2) * h := by ring
        _ ≤ _ := hlow
    have henv : 0 ≤ envelope X s := (mul_nonneg (div_nonneg hT.le (half_pos hδ).le)
      (zero_le_one.trans hh₁)).trans hlow
    exact h'.trans (by
      rw [mul_comm (envelope X s)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left henv hk₁) (half_pos hδ).le)
  have herr : 2 * ((N + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Icc J L, e i) ≤ δ / 2 * H := by
    calc
      _ ≤ 2 * ((N + 1 : ℕ) : ℝ) * (B * ν * H) :=
        mul_le_mul_of_nonneg_left hSerr (by positivity)
      _ = (F * ν) * H := by dsimp [F]; ring
      _ = _ := by rw [hνF]
  intro x hx y hy
  change |stripDist M (X.ρ ω) n x y - dist x y| ≤ δ * H
  rw [regular_strip_eq X hm hX ω hp hmargin houter hx hy]
  have hpass := abs_passTime_sub_dist_le_of_annTests X hm hX ω hc₁ hh₁ (label p)
    hN' hJmax hL' houter e hnonneg htest' hx hy
  change _ ≤ T * h + 2 * ((N + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Icc J L, e i) at hpass
  linarith only [hpass, hcenter, herr]

end FPPFluctuations.Usable
