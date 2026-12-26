/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeHeightCosh
public import LeanPool.C179Clock.C179Analytic.NativeFin13SignedHalfFactorRoots
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Analytic.ChangeOrigin
import LeanPool.C179Clock.C179Analytic.ComplexLogAnalyticCore
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # Native Fin13 Private Root Signs

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Metric UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane Topology

namespace C179Analytic

private theorem square_cpow_half (a : ℂ) : (a ^ (1/2 : ℂ)) ^ (2 : ℕ) = a := by
  simpa only [one_div] using Complex.cpow_ofNat_inv_pow a 2

private theorem two_factors (c a : ℝ) (z : ℂ) :
    (z - (⟨c, |a|⟩ : ℂ)) * (z - (⟨c, -|a|⟩ : ℂ)) =
      (z - (c : ℂ))^2 + (a : ℂ)^2 := by
  have h₁ : (⟨c, |a|⟩ : ℂ) = (c : ℂ) + (|a| : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have h₂ : (⟨c, -|a|⟩ : ℂ) = (c : ℂ) - (|a| : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have h₃ : ((|a| : ℝ) : ℂ)^2 = (a : ℂ)^2 := by
    rw [← ofReal_pow, ← ofReal_pow, sq_abs]
  rw [h₁, h₂]
  calc
    _ = (z - (c : ℂ))^2 - ((|a| : ℝ) : ℂ)^2 * Complex.I^2 := by ring
    _ = _ := by rw [I_sq, h₃]; ring

/-- Actual local sign action on the exact height discriminants around one
private upper root of the plus half-factor. Circle-based, not physical-basepoint
transport. The chosen branch changes sign and all twelve other branches return. -/
public theorem native_B1_fin13_private_root_circle_signs
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ)
    (i : Fin 13) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    (∀ j, v.re ≠ (p j).re) →
    (∀ j l, v.re ≠ ((p j).re + (p l).re) / 2) →
    Function.Injective p →
    let w : ℂ := ⟨-(p i).im, |v.re - (p i).re|⟩
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      ∃ W : Fin 13 → ℝ → ℂ, (∀ j, Continuous (W j)) ∧
        (∀ j θ, W j θ ≠ 0 ∧ W j θ ^ 2 =
          (b1NativeHeightCosh v.re (p j) (circleMap w r θ)) ^ 2 - 1) ∧
        ∀ j, W j (2 * Real.pi) = if j = i then -W j 0 else W j 0 := by
  intro p ha hm hp w
  let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
  let center : Fin 13 ⊕ Fin 13 → ℝ :=
    Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
  let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
  let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
  have hroots := native_B1_fin13_half_factor_private_roots Γ u v k ha hm hp
  have hnhi : ∀ j, hi j ≠ 0 := hroots.2.1
  have hinj : Function.Injective hi := hroots.2.2.1
  have hnlo : ∀ a b, hi a ≠ lo b := hroots.2.2.2
  have hw : w = hi (.inl i) := rfl
  have hnw : w ≠ 0 := hw ▸ hnhi (.inl i)
  let U (j : Fin 13) (z : ℂ) : ℂ :=
    (if j = i then 1 else z - hi (.inl j)) * (z - lo (.inl j)) *
      (z - hi (.inr j)) * (z - lo (.inr j)) / (2 * z * ((p j).im : ℂ)) ^ 2
  have him (j : Fin 13) : ((p j).im : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (p j).im_ne_zero
  have hden (j : Fin 13) {z : ℂ} (hn : z ≠ 0) :
      (2 * z * ((p j).im : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hn) (him j))
  have hu0 (j : Fin 13) : U j w ≠ 0 := by
    unfold U
    have h₁ : (if j = i then 1 else w - hi (.inl j)) ≠ 0 := by
      split
      · exact one_ne_zero
      · rename_i hj
        exact sub_ne_zero.mpr (fun h => hj (Sum.inl.inj (hinj (h.symm.trans hw))))
    have h₂ : w - lo (.inl j) ≠ 0 := sub_ne_zero.mpr (hw ▸ hnlo (.inl i) (.inl j))
    have h₃ : w - hi (.inr j) ≠ 0 := sub_ne_zero.mpr (fun h =>
      Sum.inl_ne_inr (hinj (hw.symm.trans h)))
    have h₄ : w - lo (.inr j) ≠ 0 := sub_ne_zero.mpr (hw ▸ hnlo (.inl i) (.inr j))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄) (hden j hnw)
  have hUa (j : Fin 13) : AnalyticAt ℂ (U j) w := by
    have hz : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
    have hf (a : ℂ) : AnalyticAt ℂ (fun z => z - a) w := hz.sub analyticAt_const
    have hfirst : AnalyticAt ℂ (fun z : ℂ => if j = i then 1 else z - hi (.inl j)) w := by
      by_cases hj : j = i
      · simp only [ite_eq_left hj]; exact analyticAt_const
      · simp only [ite_eq_right hj]; exact hf _
    have hd : AnalyticAt ℂ (fun z : ℂ => (2 * z * ((p j).im : ℂ)) ^ 2) w :=
      ((analyticAt_const.mul hz).mul analyticAt_const).pow 2
    exact (((hfirst.mul (hf _)).mul (hf _)).mul (hf _)).div hd (hden j hnw)
  have hR (j : Fin 13) (z : ℂ) (hn : z ≠ 0) :
      (b1NativeHeightCosh v.re (p j) z) ^ 2 - 1 =
        (if j = i then z - w else 1) * U j z := by
    have heq :
        (b1NativeHeightCosh v.re (p j) z) ^ 2 - 1 =
        ((z - hi (.inl j)) * (z - lo (.inl j))) *
          ((z - hi (.inr j)) * (z - lo (.inr j))) / (2 * z * ((p j).im : ℂ)) ^ 2 := by
      rw [two_factors (center (.inl j)) (v.re - (site (.inl j)).re),
        two_factors (center (.inr j)) (v.re - (site (.inr j)).re)]
      change _ = ((z - ((-(p j).im : ℝ) : ℂ))^2 + ((v.re - (p j).re : ℝ) : ℂ)^2) *
        ((z - ((p j).im : ℂ))^2 + ((v.re - (p j).re : ℝ) : ℂ)^2) / _
      rw [ofReal_neg, sub_neg_eq_add]
      unfold b1NativeHeightCosh
      field_simp [hn, him j]
      ring
    rw [heq]
    by_cases hj : j = i
    · subst j
      simp only [U, hw, ite_true, one_mul]
      ring
    · simp only [ite_eq_right hj, U, one_mul]; ring
  let T (j : Fin 13) (z : ℂ) : ℂ := U j z / U j w
  have hTa (j : Fin 13) : AnalyticAt ℂ (T j) w :=
    (hUa j).div analyticAt_const (hu0 j)
  have hnear (j : Fin 13) : ∀ᶠ z in 𝓝 w, AnalyticAt ℂ (T j) z ∧ T j z ∈ slitPlane := by
    have htw : T j w ∈ slitPlane := by simp [T, hu0 j]
    filter_upwards [(hTa j).eventually_analyticAt,
      (hTa j).continuousAt.eventually (isOpen_slitPlane.mem_nhds htw)]
    intro z hz hz'
    exact ⟨hz, hz'⟩
  have hb : {z | z ≠ 0 ∧ ∀ j, AnalyticAt ℂ (T j) z ∧ T j z ∈ slitPlane} ∈ 𝓝 w := by
    filter_upwards [continuousAt_id.eventually_ne hnw, Filter.eventually_all.mpr hnear]
    intro z hz ht
    exact ⟨hz, ht⟩
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  let z := circleMap w r
  have hzBall (θ : ℝ) : z θ ∈ ball w ρ := by
    rw [mem_ball, dist_eq_norm, show z θ = circleMap w r θ from rfl,
      circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    exact hrρ
  have hzEnd : z (2 * Real.pi) = z 0 := by
    simpa only [z, zero_add] using periodic_circleMap w r 0
  have hRot : Continuous (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
    continuous_ofReal.mul continuous_const
  have hzCont : Continuous z := by
    change Continuous (fun θ : ℝ => w + (r : ℂ) * exp ((θ : ℂ) * Complex.I))
    exact continuous_const.add (continuous_const.mul (continuous_exp.comp hRot))
  let B (j : Fin 13) (q : ℂ) : ℂ := U j w ^ (1/2 : ℂ) * T j q ^ (1/2 : ℂ)
  have hBsq (j : Fin 13) (q : ℂ) : B j q ^ 2 = U j q := by
    unfold B
    rw [mul_pow, square_cpow_half, square_cpow_half]
    dsimp [T]
    field_simp [hu0 j]
  have hBN (j : Fin 13) (q : ℂ) (hq : q ∈ ball w ρ) : B j q ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro he
      apply hu0 j
      rw [← square_cpow_half (U j w), he]
      norm_num
    · intro he
      apply slitPlane_ne_zero ((hBall hq).2 j).2
      rw [← square_cpow_half (T j q), he]
      norm_num
  have hBC (j : Fin 13) : Continuous (fun θ => B j (z θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    obtain ⟨ha, ht⟩ := (hBall (hzBall θ)).2 j
    have hA : AnalyticAt ℂ (B j) (z θ) :=
      analyticAt_const.mul (ha.cpow analyticAt_const ht)
    exact hA.continuousAt.comp hzCont.continuousAt
  let H (θ : ℝ) : ℂ := (Real.sqrt r : ℂ) * exp (((θ : ℂ)/2) * Complex.I)
  have hHsq (θ : ℝ) : H θ ^ 2 = z θ - w := by
    rw [show z θ = circleMap w r θ from rfl, circleMap_sub_center, circleMap_zero]
    unfold H
    rw [mul_pow, ← ofReal_pow, Real.sq_sqrt hr.le, ← Complex.exp_natCast_mul]
    have he : ((2 : ℕ) : ℂ) * (((θ : ℂ) / 2) * Complex.I) = (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he]
  have hHN (θ : ℝ) : H θ ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne') (exp_ne_zero _)
  have hHC : Continuous H := by
    have hHalf : Continuous (fun θ : ℝ => ((θ : ℂ)/2) * Complex.I) :=
      (continuous_ofReal.div_const _).mul continuous_const
    exact continuous_const.mul (continuous_exp.comp hHalf)
  have hHEnd : H (2 * Real.pi) = -H 0 := by
    dsimp [H]
    rw [ofReal_mul, ofReal_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      exp_pi_mul_I]
    simp
  let W (j : Fin 13) (θ : ℝ) : ℂ := if j = i then H θ * B j (z θ) else B j (z θ)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simp only [W, ite_eq_left hj]
      exact hHC.mul (hBC j)
    · simpa only [W, ite_eq_right hj] using hBC j
  · intro j θ
    rw [hR j _ ((hBall (hzBall θ)).1)]
    by_cases hj : j = i
    · simp only [W, ite_eq_left hj, mul_pow, hBsq, hHsq]
      exact ⟨mul_ne_zero (hHN θ) (hBN j _ (hzBall θ)), trivial⟩
    · simp only [W, ite_eq_right hj, hBsq, one_mul]
      exact ⟨hBN j _ (hzBall θ), trivial⟩
  · intro j
    by_cases hj : j = i
    · simp only [W, ite_eq_left hj, hzEnd, hHEnd, neg_mul]
    · simp only [W, ite_eq_right hj, hzEnd]

end C179Analytic
