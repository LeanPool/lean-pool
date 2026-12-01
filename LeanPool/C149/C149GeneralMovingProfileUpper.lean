/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingInputOutputBudget
public import LeanPool.C149.C149GeneralRateProfile

/-! Source fixed-spectrum upper reduction, for an arbitrary finite faithful
helper and general source noise. Every subsequential actual output limit is a
member of the literal compatible-rate feasible value set. Its real supremum
therefore bounds every supported finite-budget moving physical sequence.
No scalar dual, concavification, optimizing tuple or output limit is assumed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralMovingProfileUpper
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.ClippedReference
open C149.GeneralRateProfile

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Fintype H] in
/-- Fixed positive lower and upper scalar bounds follow from the faithful
helper itself; they are not extra restrictions on its spectrum. -/
lemma faithful_helper_bounds [Finite H] (tau : Matrix H H ℂ) (htau : tau.PosDef) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      m • (1 : Matrix H H ℂ) ≤ tau ∧ tau ≤ M • (1 : Matrix H H ℂ) := by
  let _ := Fintype.ofFinite H
  obtain ⟨m,hm,hfloor⟩ := (CFC.exists_pos_algebraMap_le_iff tau
    htau.isHermitian.isSelfAdjoint).mpr
      (fun x hx => htau.isStrictlyPositive.spectrum_pos hx)
  refine ⟨m,‖tau‖+1,hm,by positivity,?_,?_⟩
  · simpa only [Algebra.algebraMap_eq_smul_one] using hfloor
  · have h := htau.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact h.trans (real_scalar_mono Matrix.PosSemidef.one (by linarith))

/-- A compact subsequence upper argument requires neither boundedness nor a
limit for the original real sequence. -/
lemma eventual_upper_of_subsequence_limits (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ psi : ℕ → ℕ, StrictMono psi →
      ∃ (phi : ℕ → ℕ) (y : ℝ), StrictMono phi ∧ y ≤ B ∧
        Tendsto (fun k => f (psi (phi k))) atTop (𝓝 y)) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ k : ℕ in atTop, f k ≤ B+eps := by
  intro eps heps
  by_contra hn
  have hf : ∃ᶠ k : ℕ in atTop, B+eps < f k := by
    simpa only [Filter.not_eventually,not_le] using hn
  obtain ⟨psi,hpsi,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨phi,y,hphi,hy,hlim⟩ := h psi hpsi
  have hlo : B+eps ≤ y :=
    ge_of_tendsto hlim (Eventually.of_forall (fun k => (hbad (phi k)).le))
  linarith

/-- Every full coherent supported physical moving pair has eventual normalized
output upper bound H_tau(xi), for the literal compatible-rate supremum. The
noise exponents may coincide. Singular reference inputs are retained whenever
ordinary finite Umegaki divergence has the required kernel support. -/
theorem physical_moving_profile_upper
    (R S : ℕ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (tau : Matrix H H ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRtau : ∀ k, helperMarginal (R k) = tau)
    (hStau : ∀ k, helperMarginal (S k) = tau)
    (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (time budget : ℕ → ℝ) (xi : ℝ)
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
        profile tau c alpha beta xi+eps := by
  obtain ⟨m,M,hm,hM,hfloor,hceil⟩ := faithful_helper_bounds tau htau
  apply eventual_upper_of_subsequence_limits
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
  · exact output_le_profile tau C0 c alpha beta xi hc.le hc1 (ha.le.trans hab)
      F0 F1 gamma0 gamma1 hf
  · simpa only [Function.comp_apply] using hout

end C149.GeneralMovingProfileUpper
