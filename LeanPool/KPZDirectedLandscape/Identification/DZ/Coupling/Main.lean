/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Steps

import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.LargeScale
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.StepBound
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.StepCoupling

/-!
# Dauvergne–Zhang Proposition 3.9: the exchange coupling

`couplingStepStatement_holds`: for the directed landscape `L` and any pre-landscape `M`, with `R`
the stationary horizon, the interpolations `M_s = R ◇ L_{0,s} ◇ M_{s,1}` and `M_t` can be
coupled, jointly with `R`, so that `P[M_s ≠ M_t] ≤ C (t - s)^{2/3 + δ}` (arXiv:2412.13032,
Proposition 3.9). The inputs are the invariance of the stationary horizon (DZ Theorem 2.9) and
the branching estimate (DZ Proposition 3.11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL.Draft

/-- **Dauvergne–Zhang Proposition 3.9** (U9). -/
theorem couplingStepStatement_holds : CouplingStepStatement := by
  intro P hP hM hSH hBr μ hμ k a ha y θ hθ hθ4
  obtain ⟨δ, hδ, r₀, hr₀, hbranch⟩ := hBr μ hμ k a ha y θ hθ hθ4
  have hbr₀ : ∀ r, 0 < r → r < r₀ → ∀ s, θ ≤ s → ∀ t, t ≤ 1 - θ → t = s + r →
      ∀ (h0 : 0 < s) (ht1 : t < 1) (i j : Fin k), i ≠ j →
        1 - r ^ ((2 : ℝ) / 3 + δ) < (tripleLaw a P μ).real {ω |
          branchA (compFromZero (ω.1 i) ω.2.1 h0) ω.2.2 ht1 (y i) r ∩
            branchA (compFromZero (ω.1 j) ω.2.1 h0) ω.2.2 ht1 (y j) r ∩
            branchD (compFromZero (ω.1 i) ω.2.1 h0) (compFromZero (ω.1 j) ω.2.1 h0) r = ∅} := by
    rintro r hr hrr s hs _ ht rfl h0 ht1 i j hij
    exact hbranch r hr hrr s hs ht i j hij
  obtain ⟨C₀, δ₀, hC₀, hδ₀, htail⟩ := fieldShape_tail hP
  set A := ∑ i, |a i| + 1
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_large_scale ((k + 1) * (48 + 20 * C₀)) (A + ∑ i, |y i| + 1 / θ)
    (by positivity) hδ₀
  set δ' := min δ (1 / 3)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  set e := (2 : ℝ) / 3 + δ'
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    have := min_le_right δ (1 / 3 : ℝ)
    change 2 / 3 + min δ (1 / 3) ≤ 1
    linarith
  set r₁ := min r₀ (Real.exp (-ℓ₀))
  have hr₁ : 0 < r₁ := lt_min hr₀ (Real.exp_pos _)
  refine ⟨δ', hδ', (r₁ ^ e)⁻¹ + (1 + 3 * k ^ 2), fun s t hs hst ht => ?_⟩
  have h0 : 0 < s := hθ.trans_le hs
  have ht1 : t < 1 := by linarith
  have hr : 0 < t - s := sub_pos.mpr hst
  have hre : 0 < (t - s) ^ e := Real.rpow_pos_of_pos hr e
  have hinv : 0 < (r₁ ^ e)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hr₁ e)
  rcases le_or_gt r₁ (t - s) with hbig | hsmall
  · refine ⟨tripleLaw a P μ, inferInstance, tripleLaw_map_fst, tripleLaw_map_snd_fst,
      tripleLaw_map_snd_snd, rfl, rfl, measureReal_le_one.trans ?_⟩
    have h1 : 1 ≤ (r₁ ^ e)⁻¹ * (t - s) ^ e := by
      rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hr₁ e)]
      exact Real.rpow_le_rpow hr₁.le hbig he0.le
    have h2 : 0 ≤ (1 + 3 * (k : ℝ) ^ 2) * (t - s) ^ e := by positivity
    change 1 ≤ ((r₁ ^ e)⁻¹ + (1 + 3 * k ^ 2)) * (t - s) ^ e
    rw [add_mul]
    linarith
  · set ℓ := -Real.log (t - s) with hℓdef
    have hexp : Real.exp (-ℓ) = t - s := by rw [hℓdef, neg_neg, Real.exp_log hr]
    have hℓ : ℓ₀ ≤ ℓ := by
      have h1 : Real.exp (-ℓ) ≤ Real.exp (-ℓ₀) := by
        rw [hexp]; exact hsmall.le.trans (min_le_right _ _)
      linarith [Real.exp_le_exp.mp h1]
    obtain ⟨h300, hAℓ, hten, hlarge⟩ := hℓ₀ ℓ hℓ
    set c := Real.exp (-(ℓ / 3))
    have hc3 : c ^ 3 = Real.exp (-ℓ) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hcr : t - s = c ^ 3 := by rw [hc3, hexp]
    have hsum : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hθinv : 0 < 1 / θ := by positivity
    have hok : ScaleOK ℓ c A θ y := by
      refine ⟨h300, Real.exp_pos _, hten, hA0, by linarith, fun i => ?_, ?_⟩
      · have := Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg (y i))
          (Finset.mem_univ i)
        linarith
      · have : 1 / θ ≤ ℓ := by linarith
        rwa [div_le_iff₀ hθ] at this
    have hAa : ∀ i, |a i| + 1 ≤ A := fun i => by
      have := Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg (a i))
        (Finset.mem_univ i)
      exact add_le_add this le_rfl
    set q := (t - s) ^ ((2 : ℝ) / 3 + δ) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg hr.le _
    have hbr : ∀ i j, i ≠ j → 1 - q < (tripleLaw a P μ).real {ω |
        branchA (compFromZero (ω.1 i) ω.2.1 h0) ω.2.2 ht1 (y i) (c ^ 3) ∩
          branchA (compFromZero (ω.1 j) ω.2.1 h0) ω.2.2 ht1 (y j) (c ^ 3) ∩
          branchD (compFromZero (ω.1 i) ω.2.1 h0) (compFromZero (ω.1 j) ω.2.1 h0) (c ^ 3) =
            ∅} := by
      intro i j hij
      have hsm : c ^ 3 < r₀ := by rw [← hcr]; exact hsmall.trans_le (min_le_left _ _)
      have hc0 : 0 < c ^ 3 := by rw [← hcr]; exact hr
      have hq' : q = (c ^ 3) ^ ((2 : ℝ) / 3 + δ) := by rw [hq, hcr]
      rw [hq']
      exact hbr₀ (c ^ 3) hc0 hsm s hs t ht (by linarith) h0 ht1 i j hij
    obtain ⟨γ, hγ, e1, e2, e3, e4, e5, hle⟩ := exists_step_coupling hP hM hSH hμ ha hok hAa hθ h0
      hst ht1 (by linarith) hcr (by rw [hc3, Real.log_exp]) hbr
    refine ⟨γ, hγ, e1, e2, e3, e4, e5, ?_⟩
    have hfin := hle.trans (step_bound_le hok hc3 hC₀ hq0 (htail ℓ hok.hℓ0) hlarge)
    have hreal : γ.real {ω | interpVec y s ω ≠ interpVec y t ω} ≤ (t - s) + 3 * k ^ 2 * q := by
      rw [← hexp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfin
    have hr1 : t - s ≤ 1 := by linarith
    have g1 : t - s ≤ (t - s) ^ e := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 he1
    have g2 : q ≤ (t - s) ^ e :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (add_le_add le_rfl (min_le_left _ _))
    have g3 : 3 * (k : ℝ) ^ 2 * q ≤ 3 * k ^ 2 * (t - s) ^ e :=
      mul_le_mul_of_nonneg_left g2 (by positivity)
    have g4 : 0 < (r₁ ^ e)⁻¹ * (t - s) ^ e := mul_pos hinv hre
    change _ ≤ ((r₁ ^ e)⁻¹ + (1 + 3 * k ^ 2)) * (t - s) ^ e
    linarith

end KPZIdentification.DZ.Coupling

end
