/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedSelector
public import LeanPool.BeurlingHelson.FourierDiagonalCovariance
public import LeanPool.BeurlingHelson.FourierActualHierarchy

/-! # Standardized and diagonal covariance bounds -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedDiagonal
open scoped BigOperators
open MeasureTheory WeakVarianceCore WeakMeasureCore StrongEntropySelector FourierActualHierarchy
open FourierStandardizedSelector FourierDiagonalCovariance
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem normalized_homogeneous_iff (p : τ → ℝ) (a : τ → X → ℂ) (M lam ε : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hp1 : ∑ t, p t = 1) :
    standardized μ p a M lam ε ↔ homogeneousTest μ p (normalizedFamily p a ε) M lam := by
  have hmean:=normalizedFamily_mean_zero p a ε hp1
  have heq : standardized μ p a M lam ε ↔ cappedTest μ p (normalizedFamily p a ε) M lam := by
    unfold standardized strongWeak cappedTest
    simp only [hmean,sub_zero]
  rw [heq]
  exact ⟨capped_to_homogeneous μ _ _ _ _ hM,homogeneous_to_capped μ _ _ _ _ hM hlam⟩

theorem standardized_diagBound_iff (p : τ → ℝ) (a : τ → X → ℂ) (M lam ε : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (he : 0 < ε)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    standardized μ p a M lam ε ↔
      diagBound μ p a (fun x=>lam/M*(pointVariance p a x+ε)) := by
  rw [normalized_homogeneous_iff μ p a M lam ε hM hlam hp1]
  let d : X→ℝ:=fun x=>Real.sqrt (pointVariance p a x+ε)
  have hdM : Measurable d:=Real.continuous_sqrt.measurable.comp
      ((pointVariance_measurable p a ham).add measurable_const)
  have hd (x : X):0<d x:=Real.sqrt_pos.2 (by linarith [pointVariance_nonneg p a hp x])
  have hd2 (x : X):d x^2=pointVariance p a x+ε:=Real.sq_sqrt
      (by linarith [pointVariance_nonneg p a hp x])
  have hdlo (x : X):Real.sqrt ε≤d x:=Real.sqrt_le_sqrt (by linarith [pointVariance_nonneg p a hp x])
  have hdhi (x : X):d x≤Real.sqrt (1+ε):=Real.sqrt_le_sqrt
      (by linarith [pointVariance_le_one p a hp hp1 ha x])
  have heq (h : X→ℂ) (hm : Measurable h) (C : ℝ) (hC : 0≤C) (hb : ∀ x,‖h x‖≤C) :
    variance p (fun t=>mlin μ h (a t))=
      ∑ t,p t*‖mlin μ h (fun x=>a t x-vecMean p a x)‖^2 := by
    unfold variance
    simp only [Complex.normSq_eq_norm_sq,←strong_mlin_centered μ h p a hm C hC hb ham ha hp hp1]
  constructor
  · intro H h hm hb
    obtain ⟨C,hC,hb⟩:=hb
    let g : X→ℂ:=fun x=>h x*(d x:ℂ)
    have hgM : Measurable g:=hm.mul (Complex.measurable_ofReal.comp hdM)
    have hgb (x : X):‖g x‖≤C*Real.sqrt (1+ε):=by
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hd x).le]
      exact mul_le_mul (hb x) (hdhi x) (hd x).le hC
    have htest:=H g hgM ⟨C*Real.sqrt (1+ε),by positivity,hgb⟩
    have hlin (t : τ):mlin μ g (normalizedFamily p a ε t)=
        mlin μ h (fun x=>a t x-vecMean p a x) := by
      unfold mlin
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change (h x*(d x:ℂ))*((a t x-vecMean p a x)/(d x:ℂ))=h x*(a t x-vecMean p a x)
      have hdC : (d x:ℂ)≠0:=by exact_mod_cast (hd x).ne'
      field_simp
    have hEn : (fun x=>‖g x‖^2)=fun x=>‖h x‖^2*(pointVariance p a x+ε) := by
      funext x
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hd x).le,mul_pow,hd2]
    rw [heq h hm C hC hb]
    simpa only [hlin,hEn,←integral_const_mul,mul_assoc,mul_left_comm (lam/M)] using htest
  · intro H h hm hb
    obtain ⟨C,hC,hb⟩:=hb
    let g : X→ℂ:=fun x=>h x/(d x:ℂ)
    have hgM : Measurable g:=hm.div (Complex.measurable_ofReal.comp hdM)
    have hgb (x : X):‖g x‖≤C/Real.sqrt ε:=by
      unfold g
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hd x).le]
      exact (div_le_div_of_nonneg_right (hb x) (hd x).le).trans
        (div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 he) (hdlo x))
    have htest:=H g hgM ⟨C/Real.sqrt ε,by positivity,hgb⟩
    rw [heq g hgM _ (by positivity) hgb] at htest
    have hlin (t : τ):mlin μ g (fun x=>a t x-vecMean p a x)=
        mlin μ h (normalizedFamily p a ε t) := by
      unfold mlin
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change (h x/(d x:ℂ))*(a t x-vecMean p a x)=h x*((a t x-vecMean p a x)/(d x:ℂ))
      ring
    have hEn : (fun x=>‖g x‖^2*(lam/M*(pointVariance p a x+ε)))=fun x=>lam/M*‖h x‖^2 := by
      funext x
      unfold g
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hd x).le,div_pow,←hd2]
      field_simp [(hd x).ne']
    rw [hEn,integral_const_mul] at htest
    simpa only [hlin] using htest

theorem standardized_to_strong_old (p : τ → ℝ) (a : τ → X → ℂ) (M lam ε : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (he : 0 < ε)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (H : standardized μ p a M lam ε) :
    strongWeak μ p a M ((1+ε)*lam) := by
  have hD := (standardized_diagBound_iff μ p a M lam ε hM hlam he hp hp1 ham ha).mp H
  apply (strong_weak_iff_variance μ p a M _ ham ha hp hp1).2
  intro h hm hb hE
  obtain ⟨C,hC,hb⟩:=hb
  have H' := hD h hm ⟨C,hC,hb⟩
  have hI : Integrable (fun x=>‖h x‖^2*(lam/M*(pointVariance p a x+ε))) μ :=
    diagonal_integrable μ h _ C (lam/M*(1+ε)) hC hb
      (fun x=>by
        rw [abs_of_nonneg
            (mul_nonneg (div_nonneg hlam hM.le) (by linarith [pointVariance_nonneg p a hp x]))]
        exact mul_le_mul_of_nonneg_left (by linarith [pointVariance_le_one p a hp hp1 ha x])
            (div_nonneg hlam hM.le))
      hm (measurable_const.mul ((pointVariance_measurable p a ham).add measurable_const))
  calc
    _ ≤ _ := H'
    _ ≤ ∫ x,(lam/M*(1+ε))*‖h x‖^2 ∂μ := integral_mono hI
      ((norm_square_integrable μ h C hC hm hb).const_mul _) (fun x=>by
        rw [mul_comm (lam/M*(1+ε))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith [pointVariance_le_one p a hp hp1 ha x]) (div_nonneg hlam hM.le))
              (sq_nonneg _))
    _ = (lam/M*(1+ε))*(∫ x,‖h x‖^2 ∂μ) := integral_const_mul _ _
    _ ≤ (lam/M*(1+ε))*M := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp

end FourierStandardizedDiagonal


end
end FourierBank
