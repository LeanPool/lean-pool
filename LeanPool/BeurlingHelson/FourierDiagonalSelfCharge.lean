/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalRoot
public import LeanPool.BeurlingHelson.FourierSmoothSelfCharge

/-! # Self-charge estimates for diagonal witnesses -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalSelfCharge
open MeasureTheory WeakVarianceCore WeakMeasureCore FourierMeasureTransfer
open FourierRootCovariance FourierRootMixture FourierDiagonalRoot
open FourierSmoothSelfCharge FourierMeasureSelfCharge
open scoped BigOperators

theorem low_high_self_charge (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℝ) (δ M E : ℝ)
    (hν : ν.real Set.univ ≤ M) (hM : 0 ≤ M) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hwm : Continuous w) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hErr : rootErrorEnergy (ν.restrict {x | δ≤w x}) w ≤ E ^ 2) :
    rootNovelty ν (fun xy=>smoothResidual δ (w xy.1) (w xy.2) (w (xy.1-xy.2)))
      (fun x=>Real.sqrt (w x))≤3*M^2*Real.sqrt δ+2*M*E := by
  let S : Set ℝ := {x | δ≤w x}
  let Q : Set (ℝ×ℝ) := S ×ˢ S
  let R : ℝ×ℝ→ℝ := fun xy=>smoothResidual δ (w xy.1) (w xy.2) (w (xy.1-xy.2))
  let f : ℝ×ℝ→ℝ := fun xy=>R xy*Real.sqrt (w xy.1)*Real.sqrt (w xy.2)
  have hS : MeasurableSet S := measurableSet_le measurable_const hwm.measurable
  have hQ : MeasurableSet Q := hS.prod hS
  have hR (xy:ℝ×ℝ) : 0≤R xy ∧ R xy≤1 :=
    smoothResidual_bounds δ _ _ _ hδ (hw _) (hw1 _) (hw _) (hw1 _) (hw _) (hw1 _)
  have hsq (x:ℝ) : 0≤Real.sqrt (w x) ∧ Real.sqrt (w x)≤1 :=
    ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt (hw1 x)).trans (by rw [Real.sqrt_one])⟩
  have hf (xy:ℝ×ℝ) : 0≤f xy ∧ f xy≤1 := by
    unfold f
    exact ⟨mul_nonneg (mul_nonneg (hR xy).1 (hsq xy.1).1) (hsq xy.2).1,
      (mul_le_mul (mul_le_mul (hR xy).2 (hsq xy.1).2 (hsq xy.1).1 (by norm_num : (0:ℝ)≤1))
        (hsq xy.2).2 (hsq xy.2).1 (by norm_num : (0:ℝ)≤1*1)).trans (by norm_num)⟩
  have hRm : Continuous R :=
    smoothResidual_continuous δ _ _ _ hδ (hwm.comp continuous_fst) (hwm.comp continuous_snd)
      (hwm.comp (continuous_fst.sub continuous_snd)) (fun _=>hw _) (fun _=>hw _) (fun _=>hw _)
  have hfm : Measurable f :=
    (hRm.measurable.mul
        ((Real.continuous_sqrt.measurable.comp hwm.measurable).comp measurable_fst)).mul
      ((Real.continuous_sqrt.measurable.comp hwm.measurable).comp measurable_snd)
  have hfi : Integrable f (ν.prod ν) :=
    (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun xy=>by rw [Real.norm_of_nonneg (hf xy).1]; exact (hf xy).2))
  have hhigh := actual_smooth_root_charge (ν.restrict S) w δ M E (restrict_mass ν S M hν)
    hM hE hwm hw hw1 hδ hErr
  change (∫ xy, f xy ∂(ν.restrict S).prod (ν.restrict S))≤_ at hhigh
  rw [Measure.prod_restrict] at hhigh
  have hlow_point (xy:ℝ×ℝ) (hxy:xy∈Qᶜ) : f xy≤Real.sqrt δ := by
    have hnot : ¬ (δ≤w xy.1 ∧ δ≤w xy.2) := hxy
    rw [not_and_or] at hnot
    rcases hnot with hx|hy
    · have hsmall := Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hx))
      calc
        f xy ≤ (1*Real.sqrt (w xy.1))*1 := by
          unfold f
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hR xy).2 (hsq xy.1).1)
            (hsq xy.2).2 (hsq xy.2).1 (by positivity)
        _ ≤ _ := by simpa using hsmall
    · have hsmall := Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hy))
      calc
        f xy ≤ (1*1)*Real.sqrt (w xy.2) := by
          unfold f
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hR xy).2 (hsq xy.1).2 (hsq xy.1).1 (by norm_num)) (hsq xy.2).1
        _ ≤ _ := by simpa using hsmall
  have hlo : (∫ xy in Qᶜ, f xy ∂ν.prod ν) ≤ M^2*Real.sqrt δ := by
    have hp : (∫ xy in Qᶜ, f xy ∂ν.prod ν)≤∫ _ in Qᶜ, Real.sqrt δ ∂ν.prod ν := by
      apply setIntegral_mono_on hfi.integrableOn (integrable_const _).integrableOn hQ.compl
      exact hlow_point
    rw [integral_const,smul_eq_mul] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (restrict_mass (ν.prod ν) Qᶜ (M^2) (pairMass_bound ν M hν)) (Real.sqrt_nonneg _))
  change (∫ xy,f xy ∂ν.prod ν)≤_
  rw [←integral_add_compl hQ hfi]
  exact (add_le_add hhigh hlo).trans (by ring_nf; exact le_refl _)

/-- Actual primitive laws and mixing weights determine the complete smooth
self-charge under the clipped standardized hypotheses. -/
theorem actual_diagonal_self_charge {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (δ e ep lam M : ℝ)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hδ : 0 < δ) (hep : ep ≤ δ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hlam : 0 ≤ lam) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hprim : ∀ t, FourierDiagonalCovariance.diagBound ν (q t) (fun i => χ (s t i))
      (FourierDiagonalCovariance.diagWeight (q t) (fun i => χ (s t i)) (lam / M) e))
    (hCov : FourierDiagonalCovariance.diagBound ν p
      (fun t x => ((‖witnessMean (q t) (s t) x‖ ^ 2 : ℝ) : ℂ))
      (fun x => lam / M *
          (primitiveVariance p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) x + ep))) :
    let w := meanMask p (fun t x=>‖witnessMean (q t) (s t) x‖^2)
    rootNovelty ν (fun xy=>smoothResidual δ (w xy.1) (w xy.2) (w (xy.1-xy.2)))
      (fun x=>Real.sqrt (w x))≤3*M^2*Real.sqrt δ+4*M*Real.sqrt (2*lam) := by
  let u : τ→ℝ→ℝ := fun t x=>‖witnessMean (q t) (s t) x‖^2
  let w := meanMask p u
  have hu (t : τ) : Continuous (u t) := by
    apply Continuous.pow _ 2
    apply Continuous.norm
    unfold witnessMean vecMean cmean
    exact continuous_finsetSum _ (fun i _=>continuous_const.mul (by unfold χ; fun_prop))
  have hwm : Continuous w := continuous_finsetSum _ (fun t _=>continuous_const.mul (hu t))
  have hU0 (t : τ) (x : ℝ) : 0≤u t x := sq_nonneg _
  have hU1 (t : τ) (x : ℝ) : u t x≤1 := by
    have h:=vecMean_bound (q t) (fun i=>χ (s t i)) (hq t) (hq1 t) (fun _ _=>(χ_norm _ _).le) x
    change ‖witnessMean (q t) (s t) x‖≤1 at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hw (x : ℝ) := (mean_bounds p u (fun t=>(hp t).le) hp1 hU0 hU1 x).1
  have hw1 (x : ℝ) := (mean_bounds p u (fun t=>(hp t).le) hp1 hU0 hU1 x).2
  have hroot := actual_diagonal_high_root ν p q s δ e ep lam M hp hp1 hδ hep he0 he1 hlam hM hν hq
      hq1 hprim hCov
  have hErr : rootErrorEnergy (ν.restrict {x | δ≤w x}) w≤(2*Real.sqrt (2*lam))^2 := by
    have heq : (2*Real.sqrt (2*lam))^2=8*lam := by
        nlinarith [Real.sq_sqrt (show 0≤2*lam by positivity)]
    rw [heq]
    exact hroot
  have hcharge := low_high_self_charge ν w δ M (2*Real.sqrt (2*lam)) hν hM.le (by positivity) hδ
      hwm hw hw1 hErr
  exact hcharge.trans (by ring_nf; exact le_refl _)

/-- Reader's explicit scale budget. The estimate is slightly sharper than the
required 1/10000 strict self-charge threshold. -/
theorem explicit_self_charge_margin (M c : ℝ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 6) :
    3*M^2*Real.sqrt (1/(10^12*M^4))+4*M*Real.sqrt (2*(c^2/M^2)) < 1/10000 := by
  have hM0 : 0<M := by linarith
  have hδ : Real.sqrt (1/(10^12*M^4)) = 1/(10^6*M^2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp
  have hlambda : Real.sqrt (2*(c^2/M^2)) = Real.sqrt 2*c/M := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_div (sq_nonneg _),Real.sqrt_sq
        hc,Real.sqrt_sq hM0.le]
    ring
  rw [hδ,hlambda]
  have h2 : Real.sqrt (2:ℝ)≤3/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hscale : 3*M^2*(1/(10^6*M^2))+4*M*(Real.sqrt 2*c/M)=3/10^6+4*Real.sqrt 2*c := by
    field_simp
  rw [hscale]
  nlinarith only [mul_le_mul_of_nonneg_right h2 hc,hc1]

end FourierDiagonalSelfCharge

end
end FourierBank
