/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A positive reference profile controls all crossings outside a small exceptional event. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace FPPCurvature

private theorem posLem_integrable_envelope_sq {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → ℝ} {ρ B : ℝ} (hρ : 0 < ρ) (hV : Measurable V) (hn : ∀ ω, 0 ≤ V ω)
    (hI : Integrable (fun ω => Real.exp (ρ * V ω)) P)
    (hB : (∫ ω, Real.exp (ρ * V ω) ∂P) ≤ B) :
    Integrable (fun ω => V ω ^ 2) P ∧ ∫ ω, V ω ^ 2 ∂P ≤ (2 / ρ ^ 2) * B := by
  let D := 2 / ρ ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl ω : V ω ^ 2 ≤ D * Real.exp (ρ * V ω) := by
    have hu := Real.pow_div_factorial_le_exp (ρ * V ω) (mul_nonneg hρ.le (hn ω)) 2
    norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, mul_one, mul_pow] at hu
    dsimp [D]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < ρ ^ 2 by positivity)).2
    simpa only [mul_comm] using (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hu
  have hi : Integrable (fun ω => V ω ^ 2) P := by
    refine (hI.const_mul D).mono' (hV.pow_const _).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      change ‖V ω ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (V ω))]
      exact hl ω
  refine ⟨hi, (integral_mono hi (hI.const_mul D) hl).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB hD

/-- A small exception to comparison with the positive-mean profile still gives a uniform
exponential bound on the supremum of the crossing rewards. -/
theorem posLem_exp_of_comparison {ρ B M m : ℝ} (hρ : 0 < ρ) (hB : 0 < B) (hM : 0 < M) (hm : 0 < m) :
    ∃ K p lam b : ℝ, 0 < K ∧ 0 < p ∧ 0 < lam ∧ 0 < b ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {X V : Ω → ℝ} (E : Set Ω) {ι : Type} (f : ι → Ω → ℝ),
      Measurable X → Measurable V → MeasurableSet E → (∀ ω, 0 ≤ V ω) →
      Integrable (fun ω => X ω ^ 2) P → (∫ ω, X ω ^ 2 ∂P) ≤ M →
      Integrable X P → m ≤ (∫ ω, X ω ∂P) →
      Integrable (fun ω => Real.exp (ρ * V ω)) P → (∫ ω, Real.exp (ρ * V ω) ∂P) ≤ B →
      P Eᶜ ≤ ENNReal.ofReal p →
      (∀ᵐ ω ∂P, ∀ i, -V ω ≤ f i ω) →
      (∀ᵐ ω ∂P, ω ∈ E → |X ω| ≤ K → V ω ≤ K → ∀ i, X ω - m / 4 ≤ f i ω) →
      (∫⁻ ω, ⨆ i, ENNReal.ofReal (Real.exp (-(lam * f i ω))) ∂P) ≤ ENNReal.ofReal (Real.exp (-b)) :=
      by
  classical
  let A := M + (2 / ρ ^ 2) * B
  have hA : 0 < A := by dsimp [A]; positivity
  let J := 8 * A / m + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  have hAJ : A / J ≤ m / 8 := by
    apply (div_le_iff₀ hJ).2
    dsimp [J]
    have h := div_mul_cancel₀ (8 * A) hm.ne'
    nlinarith only [h, hm]
  let p := m / (32 * J)
  have hp : 0 < p := by dsimp [p]; positivity
  let K := A / p + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := by dsimp [K]; linarith only [div_nonneg hA.le hp.le]
  have hKp : A / K ≤ p := by
    apply (div_le_iff₀ hK).2
    dsimp [K]
    have h := div_mul_cancel₀ A hp.ne'
    nlinarith only [h, hp]
  obtain ⟨lam, b, hlam, hb, hLaplace⟩ := posLem_uniform_exp_of_mean hρ hB hK.le (half_pos hm)
  refine ⟨K, p, lam, b, hK, hp, hlam, hb, ?_⟩
  intro Ω _ P _ X V E ι f hX hV hE hn hX₂ hX₂M hXi hmean hVi hViB hEp hglobal hlocal
  obtain ⟨hV₂, hV₂B⟩ := posLem_integrable_envelope_sq hρ hV hn hVi hViB
  let S (ω : Ω) := X ω ^ 2 + V ω ^ 2
  have hS₀ ω : 0 ≤ S ω := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSi : Integrable S P := hX₂.add hV₂
  have hSA : (∫ ω, S ω ∂P) ≤ A := by
    rw [show (∫ ω, S ω ∂P) = _ from integral_add hX₂ hV₂]
    exact add_le_add hX₂M hV₂B
  let G := {ω | ω ∈ E ∧ |X ω| ≤ K ∧ V ω ≤ K}
  have hG : MeasurableSet G := hE.inter
    ((measurableSet_le (continuous_abs.measurable.comp hX) measurable_const).inter
      (measurableSet_le hV measurable_const))
  have hcut : P {ω | K ≤ S ω} ≤ ENNReal.ofReal p := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ hS₀) hSi K
    have hreal : P.real {ω | K ≤ S ω} ≤ p := by
      exact ((le_div_iff₀ hK).2 (by rw [mul_comm]; exact hmarkov.trans hSA)).trans hKp
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | K ≤ S ω})]
    exact ENNReal.ofReal_le_ofReal hreal
  have hbad : P Gᶜ ≤ ENNReal.ofReal (2 * p) := by
    have hsub : Gᶜ ⊆ Eᶜ ∪ {ω | K ≤ S ω} := by
      intro ω hω
      by_cases hωE : ω ∈ E
      · right
        change ¬ (ω ∈ E ∧ |X ω| ≤ K ∧ V ω ≤ K) at hω
        have hsq (r : ℝ) (hr : K < r) : K ≤ r ^ 2 :=
          hr.le.trans (le_self_pow₀ (hK₁.trans hr.le) (by decide : 2 ≠ 0))
        by_cases hx : |X ω| ≤ K
        · exact (hsq _ (lt_of_not_ge fun hv => hω ⟨hωE, hx, hv⟩)).trans
            (le_add_of_nonneg_left (sq_nonneg (X ω)))
        · exact (by simpa only [sq_abs] using hsq _ (lt_of_not_ge hx) : K ≤ X ω ^ 2).trans
            (le_add_of_nonneg_right (sq_nonneg (V ω)))
      · exact Or.inl hωE
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [two_mul, ENNReal.ofReal_add hp.le hp.le]
    exact add_le_add hEp hcut
  let Z₀ := G.piecewise (fun ω => X ω - m / 4) (fun ω => -V ω)
  let Z (ω : Ω) := max (-V ω) (Z₀ ω)
  have hZ₀ : Measurable Z₀ := (hX.sub_const _).piecewise hG hV.neg
  have hZ : Measurable Z := hV.neg.max hZ₀
  have hZV ω : -V ω ≤ Z ω ∧ Z ω ≤ K := by
    constructor
    · exact le_max_left _ _
    · refine max_le (by linarith only [hn ω, hK]) ?_
      by_cases hω : ω ∈ G
      · rw [show Z₀ ω = X ω - m / 4 from piecewise_eq_of_mem G (fun ω => X ω - m / 4) (-V) hω]
        have hx := (abs_le.mp hω.2.1).2
        linarith only [hx, hm]
      · rw [show Z₀ ω = -V ω from piecewise_eq_of_notMem G (fun ω => X ω - m / 4) (-V) hω]
        linarith only [hn ω, hK]
  have hVI : Integrable V P :=
    (hV₂.add (integrable_const 1)).mono' hV.aestronglyMeasurable (ae_of_all _ fun ω => by
      change ‖V ω‖ ≤ V ω ^ 2 + 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
      nlinarith only [sq_nonneg (V ω - 1)])
  have hZint : Integrable Z P := by
    refine ((integrable_const K).add hVI).mono' hZ.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖Z ω‖ ≤ K + V ω
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith only [(hZV ω).1, hK],
      by linarith only [(hZV ω).2, hn ω]⟩
  let L : Ω → ℝ := Gᶜ.indicator (fun _ => 2 * J)
  have hLi : Integrable L P := (integrable_const _).indicator hG.compl
  have hL : ∫ ω, L ω ∂P ≤ (2 * p) * (2 * J) := by
    rw [show (∫ ω, L ω ∂P) = _ from integral_indicator_const _ hG.compl, smul_eq_mul]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  have hcompare ω : X ω - m / 4 - (S ω / J + L ω) ≤ Z ω := by
    by_cases hω : ω ∈ G
    · have hL₀ : L ω = 0 := indicator_of_notMem (show ω ∉ Gᶜ from not_not_intro hω) _
      rw [hL₀, add_zero]
      have h := sub_le_self (X ω - m / 4) (div_nonneg (hS₀ ω) hJ.le)
      exact h.trans ((piecewise_eq_of_mem G (fun ω => X ω - m / 4) (-V) hω).symm.le.trans
        (le_max_right _ _))
    · have hL' : L ω = 2 * J := indicator_of_mem hω _
      rw [hL']
      have htr (r : ℝ) : r ≤ r ^ 2 / J + J := by
        have hh : (r - J) * J ≤ r ^ 2 := by nlinarith only [sq_nonneg (r - J / 2), sq_nonneg J]
        have h := (le_div_iff₀ hJ).2 hh
        linarith only [h]
      have h := add_le_add (htr (X ω)) (htr (V ω))
      dsimp [S]
      rw [add_div]
      exact (by linarith only [h, hm] : _ ≤ -V ω).trans (le_max_left _ _)
  have hZm : m / 2 ≤ ∫ ω, Z ω ∂P := by
    have h := integral_mono ((hXi.sub (integrable_const _)).sub ((hSi.div_const J).add hLi))
      hZint hcompare
    change (∫ ω, X ω - m / 4 - (S ω / J + L ω) ∂P) ≤ ∫ ω, Z ω ∂P at h
    have hEq₁ : (∫ ω, X ω - m / 4 ∂P) = (∫ ω, X ω ∂P) - m / 4 := by
      calc
        _ = (∫ ω, X ω ∂P) - ∫ _ : Ω, m / 4 ∂P := integral_sub hXi (integrable_const _)
        _ = _ := by rw [integral_const, probReal_univ, one_smul]
    have hEq₂ : (∫ ω, S ω / J + L ω ∂P) = (∫ ω, S ω ∂P) / J + ∫ ω, L ω ∂P := by
      calc
        _ = (∫ ω, S ω / J ∂P) + ∫ ω, L ω ∂P := integral_add (hSi.div_const J) hLi
        _ = _ := by rw [integral_div]
    have hEq : (∫ ω, X ω - m / 4 - (S ω / J + L ω) ∂P) =
        (∫ ω, X ω ∂P) - m / 4 - ((∫ ω, S ω ∂P) / J + ∫ ω, L ω ∂P) := by
      calc
        _ = (∫ ω, X ω - m / 4 ∂P) - (∫ ω, S ω / J + L ω ∂P) :=
          integral_sub (hXi.sub (integrable_const _)) ((hSi.div_const J).add hLi)
        _ = _ := by rw [hEq₁, hEq₂]
    rw [hEq] at h
    have hSbound := (div_le_div_of_nonneg_right hSA hJ.le).trans hAJ
    have hpJ : 2 * p * (2 * J) = m / 8 := by dsimp [p]; field_simp [hJ.ne']; ring
    rw [hpJ] at hL
    linarith only [h, hmean, hSbound, hL]
  refine (lintegral_mono_ae ?_).trans (hLaplace P hZ hn hZV hVi hViB hZm)
  filter_upwards [hglobal, hlocal] with ω hg hl
  refine iSup_le fun i => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hz : Z ω ≤ f i ω := by
    apply max_le (hg i)
    by_cases hω : ω ∈ G
    · rw [show Z₀ ω = X ω - m / 4 from piecewise_eq_of_mem G (fun ω => X ω - m / 4) (-V) hω]
      exact hl hω.1 hω.2.1 hω.2.2 i
    · rw [show Z₀ ω = -V ω from piecewise_eq_of_notMem G (fun ω => X ω - m / 4) (-V) hω]
      exact hg i
  exact neg_le_neg (mul_le_mul_of_nonneg_left hz hlam.le)

end FPPCurvature
