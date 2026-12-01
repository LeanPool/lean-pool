/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralMovingProfileUpper
public import LeanPool.C149.C149CommutingRateBenchmark

/-! Source fixed-spectrum upper reduction, for an arbitrary finite faithful
helper and general source noise. Every subsequential actual output limit is a
member of the literal compatible-rate feasible value set. Its real supremum
therefore bounds every supported finite-budget moving physical sequence.
No scalar dual, concavification, optimizing tuple or output limit is assumed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.CommutingPhysicalUpper
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.ClippedReference
open C149.GeneralRateProfile
open C149.DRE44.RawRateAdmissibility

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Every original pinched helper block is required to commute. Full label
coherences remain allowed in the physical input matrices. -/
def HelperCommuting (tau : Matrix H H ℂ) (R S : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) : Prop :=
  (∀ b : Fin 2, Commute (physicalLabelBlock R b) tau) ∧
  (∀ b : Fin 2, Commute (physicalLabelBlock S b) tau)

omit [DecidableEq H] [Nonempty H] in
lemma commute_of_tendsto {A : ℕ → Matrix H H ℂ} {G tau : Matrix H H ℂ}
    (h : Tendsto A atTop (𝓝 G)) (hc : ∀ k, Commute (A k) tau) : Commute G tau := by
  change G * tau = tau * G
  exact tendsto_nhds_unique
    ((h.mul tendsto_const_nhds).congr' (Eventually.of_forall (fun k => (hc k).eq)))
    (tendsto_const_nhds.mul h)

omit [Nonempty H] in
lemma rawGenerator_commute (A tau : Matrix H H ℂ) (b T : ℝ)
    (hc : Commute A tau) : Commute (rawGenerator A b T) tau := by
  have he : Commute (C149.ClippedInputCost.additiveFloor A b T) tau := by
    exact hc.add_left ((Commute.one_left tau).smul_left (Real.exp (-b*T)))
  exact (he.cfc_real Real.log).smul_left (-T⁻¹)

/-- Every full coherent supported physical moving pair has eventual normalized
output upper bound H_tau(xi), for the literal compatible-rate supremum. The
noise exponents may coincide. Singular reference inputs are retained whenever
ordinary finite Umegaki divergence has the required kernel support. -/
theorem physical_moving_profile_upper
    (R S : ℕ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (tau : Matrix H H ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRtau : ∀ k, helperMarginal (R k) = tau)
    (hStau : ∀ k, helperMarginal (S k) = tau)
    (hcomm : ∀ k, HelperCommuting tau (R k) (S k))
    (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (time budget : ℕ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 xi))
    (hinput : ∀ᶠ k : ℕ in atTop,
      C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k) ∧
      quantumRelEntropy (R k) (S k) ≤ budget k)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (sigma0 k).PosSemidef ∧ (sigma1 k).PosSemidef ∧
      trace (sigma0 k) = 1 ∧ trace (sigma1 k) = 1 ∧
      (kappa * Real.exp (-time k * alpha)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0 k ∧
      (kappa * Real.exp (-time k * beta)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1 k ∧
      ‖sigma0 k - purePreparation (canonicalQubitFrame c) 0‖ ≤ K * Real.exp (-time k * alpha) ∧
      ‖sigma1 k - purePreparation (canonicalQubitFrame c) 1‖ ≤ K * Real.exp (-time k * beta)) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ k : ℕ in atTop,
      quantumRelEntropy
        (preparedOutput (sigma0 k) (sigma1 k)
          (physicalLabelBlock (R k) 0) (physicalLabelBlock (R k) 1))
        (preparedOutput (sigma0 k) (sigma1 k)
          (physicalLabelBlock (S k) 0) (physicalLabelBlock (S k) 1))/time k ≤
        (1-c^2)*min xi beta+eps := by
  obtain ⟨m,M,hm,hM,hfloor,hceil⟩ := C149.GeneralMovingProfileUpper.faithful_helper_bounds tau htau
  apply C149.GeneralMovingProfileUpper.eventual_upper_of_subsequence_limits
  intro psi hpsi
  obtain ⟨phi,C0,G0,G1,F0,F1,gamma0,gamma1,hphi,hC,hCnonneg,hCcap,hG0,hG1,
    hG0nonneg,hG0cap,hG1nonneg,hG1cap,hcompat,hspec0,hspec1,hgamma0,hgamma1,
    hX,hfaith,hout⟩ :=
    C149.DRE44.MovingInputOutputBudget.physical_moving_input_budget_output_native_Y
      (R ∘ psi) (S ∘ psi) tau (fun k => hR (psi k)) (fun k => hS (psi k))
      (fun k => hRtau (psi k)) (fun k => hStau (psi k)) htauTrace
      (time ∘ psi) (budget ∘ psi) xi (htime.comp hpsi.tendsto_atTop)
      (fun k => htime1 (psi k)) (hbudgetlim.comp hpsi.tendsto_atTop)
      (hpsi.tendsto_atTop.eventually hinput) alpha beta ha hab c hc hc1
      kappa K m M hkappa hK hm hM hfloor hceil
      (sigma0 ∘ psi) (sigma1 ∘ psi) (hpsi.tendsto_atTop.eventually hnoise)
  have hr0 : rateMatrix F0 gamma0=G0 := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec0.symm
  have hr1 : rateMatrix F1 gamma1=G1 := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec1.symm
  have hf : Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1 := by
    refine ⟨Matrix.nonneg_iff_posSemidef.mp hCnonneg,
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hCcap),
      (fun i => (hgamma0 i).1),(fun i => (hgamma1 i).1),
      (fun i => (hgamma0 i).2),(fun i => (hgamma1 i).2),?_,?_⟩
    · simpa only [hr0,hr1] using hcompat
    · simpa only [hr0,hr1,C003B.BlockGap.rTr,C003B.PositiveTrace.rTr] using hX
  refine ⟨phi,physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1,hphi,?_,?_⟩
  · have hc0 : Commute C0 tau := commute_of_tendsto hC
      (fun k => (hcomm (psi (phi k))).1 0)
    have hg0 : Commute (rateMatrix F0 gamma0) tau := by
      rw [hr0]
      exact commute_of_tendsto hG0
        (fun k => rawGenerator_commute _ _ _ _ ((hcomm (psi (phi k))).2 0))
    have hg1 : Commute (rateMatrix F1 gamma1) tau := by
      rw [hr1]
      exact commute_of_tendsto hG1
        (fun k => rawGenerator_commute _ _ _ _ ((hcomm (psi (phi k))).2 1))
    have hm : physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 ∈
        C149.CommutingRateBenchmark.rateValues tau c alpha beta xi :=
      ⟨C0,F0,F1,gamma0,gamma1,hf,hc0,hg0,hg1,rfl⟩
    have hu := le_csSup (C149.CommutingRateBenchmark.rateValues_bddAbove
      tau c alpha beta xi hc.le hc1 (ha.le.trans hab)) hm
    rw [←C149.CommutingRateBenchmark.profile_eq_product tau htau htauTrace
      c alpha beta xi hc.le hc1 ha.le hab hxi]
    exact hu
  · simpa only [Function.comp_apply] using hout

end C149.CommutingPhysicalUpper
