/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43RateSupport

/-! Feasibility, mass bounds, and the literal general-helper rate profile. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralRateProfile
open C003B.BlockGap C149.DRE43ThresholdSupport

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Literal feasibility in the source finite-rate optimization. Full unitary
frames allow arbitrary complex eigenbases independently for the two labels.
The crossed caps are beta for label zero and alpha for label one. -/
structure Feasible (tau : Matrix k k ℂ) (alpha beta xi : ℝ)
    (C0 : Matrix k k ℂ) (F0 F1 : Matrix.unitaryGroup k ℂ)
    (gamma0 gamma1 : k → ℝ) : Prop where
  c0_pos : C0.PosSemidef
  c1_pos : (tau-C0).PosSemidef
  gamma0_nonneg : ∀ i, 0 ≤ gamma0 i
  gamma1_nonneg : ∀ i, 0 ≤ gamma1 i
  gamma0_cap : ∀ i, gamma0 i ≤ beta
  gamma1_cap : ∀ i, gamma1 i ≤ alpha
  compatible : rateMatrix F0 gamma0*tau*rateMatrix F1 gamma1=0
  budget : rTr (C0*rateMatrix F0 gamma0)+rTr ((tau-C0)*rateMatrix F1 gamma1) ≤ xi

/-- The set of literal achievable physical spectral-integral outputs, before
any scalar dual or concavification. No attainment is built into this set. -/
def rateValues (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) : Set ℝ :=
  {y | ∃ (C0 : Matrix k k ℂ) (F0 F1 : Matrix.unitaryGroup k ℂ)
      (gamma0 gamma1 : k → ℝ),
    Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1 ∧
      y=physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1}

/-- Source rate profile as a supremum of the actual rate-value set. Subsequent
theorems establish nonemptiness and boundedness on the stated physical domain;
this definition makes no unsupported claim that a maximum exists. -/
def profile (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) : ℝ :=
  sSup (rateValues tau c alpha beta xi)


omit [DecidableEq k] in
/-- Every spectral-integral integrand is nonnegative and at most the total
comparison mass. The range projection and its complementary projection are
proved PSD from the actual invertible dual Gram. -/
theorem physical_mass_bounds
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C0 C1 : Matrix k k ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    0 ≤ comparisonMass C0 C1 c U V ∧
      comparisonMass C0 C1 c U V ≤ rTr C0+rTr C1 := by
  classical
  let Z := C149.PhysicalHS.cqVectors (k:=k) c
  let R := Z*C149.PhysicalHS.reference C0 C1*Zᴴ
  let W := C149.DualGram.dualColumns Z U V
  let P := C149.ThresholdMass.rangeProjection W
  have hR : R.PosSemidef :=
    (C149.PhysicalHS.reference_posSemidef hC0 hC1).mul_mul_conjTranspose_same Z
  obtain ⟨hO0,hO1⟩ := overlap_contractions U V hU hV
  have hd : 0 < 1-c^2*(1:ℝ)^2 := by nlinarith
  have hG : IsUnit (Wᴴ*W) := C149.ThresholdMass.physical_dual_gram_isUnit
    c 1 hc hc1 U V hU hV hd (by simpa using hO0)
  have hP : P.IsHermitian := C149.ThresholdMass.rangeProjection_hermitian W
  have hP2 : P*P=P := C149.ThresholdMass.rangeProjection_idempotent W hG
  have hpos := rTr_mul_nonneg hR (projection_posSemidef hP hP2)
  have hupper := rTr_mul_nonneg hR (complement_projection_posSemidef hP hP2)
  have hmass : rTr (R*P)=comparisonMass C0 C1 c U V :=
    physical_mass_eq C0 C1 c hc hc1 U V hU hV
  have htrace : rTr R=rTr C0+rTr C1 := by
    unfold rTr
    rw [C149.PhysicalHS.cq_pinched_trace C0 C1 hc hc1]
    simp [C149.PhysicalHS.reference, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [hmass] at hpos
  simp only [Matrix.mul_sub,Matrix.mul_one,rTr_sub,hmass,htrace] at hupper
  exact ⟨hpos,by linarith⟩

/-- Physical Y is a genuine finite step integral. -/
theorem physicalRateOutput_eq_comparison_integral
    (C0 C1 : Matrix k k ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ) :
    physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 =
      ∫ t in 0..beta, comparisonMass C0 C1 c
        (cutFrame F0 (rateCut gamma0 t)) (cutFrame F1 (rateCut gamma1 t)) := by
  unfold physicalRateOutput
  apply intervalIntegral.integral_congr
  intro t _
  exact physical_mass_eq C0 C1 c hc hc1 _ _
    (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)

/-- Uniform finite bounds from the actual projection integral, independent of
any spectral compactness or maximizer claim. -/
theorem physicalRateOutput_bounds
    (C0 C1 : Matrix k k ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hbeta : 0 ≤ beta) (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ) :
    0 ≤ physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 ∧
      physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 ≤ beta*(rTr C0+rTr C1) := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  have hi := finite_cut_integrable gamma0 gamma1
    (fun S => comparisonMass C0 C1 c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta
  constructor
  · apply intervalIntegral.integral_nonneg hbeta
    intro t _
    exact (physical_mass_bounds C0 C1 c hc hc1 hC0 hC1 _ _
      (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)).1
  · calc
      _ ≤ ∫ t in (0:ℝ)..beta, (rTr C0+rTr C1) := by
        apply intervalIntegral.integral_mono_on hbeta hi intervalIntegrable_const
        intro t _
        exact (physical_mass_bounds C0 C1 c hc hc1 hC0 hC1 _ _
          (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)).2
      _ = beta*(rTr C0+rTr C1) := by simp [mul_add]

theorem rateValues_bddAbove
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hbeta : 0 ≤ beta) :
    BddAbove (rateValues tau c alpha beta xi) := by
  refine ⟨beta*rTr tau,?_⟩
  rintro y ⟨C0,F0,F1,gamma0,gamma1,hF,rfl⟩
  have hh := (physicalRateOutput_bounds C0 (tau-C0) c beta hc hc1 hbeta
    hF.c0_pos hF.c1_pos F0 F1 gamma0 gamma1).2
  simpa only [rTr_sub,add_sub_cancel] using hh

/-- Literal rate outputs lie below the supremum on the physical domain. -/
theorem output_le_profile
    (tau C0 : Matrix k k ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hbeta : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ)
    (hF : Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1) :
    physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 ≤
      profile tau c alpha beta xi := by
  exact le_csSup (rateValues_bddAbove tau c alpha beta xi hc hc1 hbeta)
    ⟨C0,F0,F1,gamma0,gamma1,hF,rfl⟩

/-- Zero rates give exactly zero output; no empty-supremum convention is used. -/
theorem physicalRateOutput_zero_rates
    (C0 C1 : Matrix k k ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hbeta : 0 ≤ beta) (F0 F1 : Matrix.unitaryGroup k ℂ) :
    physicalRateOutput C0 C1 c beta F0 F1 (fun _ => 0) (fun _ => 0)=0 := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  calc
    _ = ∫ t in (0:ℝ)..beta, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := by
        have hmem : t∈Icc (0:ℝ) beta := by simpa [uIcc_of_le hbeta] using ht
        exact hmem.1
      have he : rateCut (fun _ : k => (0:ℝ)) t=∅ :=
        rateCut_eq_empty (fun _ => 0) 0 t (fun _ => le_rfl) ht0
      have : IsEmpty ↥(rateCut (fun _ : k => (0:ℝ)) t) := by rw [he]; infer_instance
      simp [comparisonMass,comparisonWeight,rTr,Matrix.trace]
    _ = 0 := by simp

theorem zero_mem_rateValues
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hxi : 0 ≤ xi) :
    0∈rateValues tau c alpha beta xi := by
  refine ⟨0,1,1,(fun _ => 0),(fun _ => 0),?_,?_⟩
  · constructor
    · exact Matrix.PosSemidef.zero
    · simpa using htau
    · intro i; exact le_rfl
    · intro i; exact le_rfl
    · intro i; exact hbeta
    · intro i; exact halpha
    · simp [rateMatrix]
    · simpa [rateMatrix,rTr] using hxi
  · exact (physicalRateOutput_zero_rates 0 (tau-0) c beta hc hc1 hbeta 1 1).symm

theorem rateValues_nonempty
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hxi : 0 ≤ xi) :
    (rateValues tau c alpha beta xi).Nonempty :=
  ⟨0,zero_mem_rateValues tau c alpha beta xi htau hc hc1 halpha hbeta hxi⟩

theorem profile_nonneg
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hxi : 0 ≤ xi) :
    0 ≤ profile tau c alpha beta xi :=
  le_csSup (rateValues_bddAbove tau c alpha beta xi hc hc1 hbeta)
    (zero_mem_rateValues tau c alpha beta xi htau hc hc1 halpha hbeta hxi)

theorem profile_le_mass_cap
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hxi : 0 ≤ xi) :
    profile tau c alpha beta xi ≤ beta*rTr tau := by
  apply csSup_le (rateValues_nonempty tau c alpha beta xi htau hc hc1 halpha hbeta hxi)
  rintro y ⟨C0,F0,F1,gamma0,gamma1,hF,rfl⟩
  have hh := (physicalRateOutput_bounds C0 (tau-C0) c beta hc hc1 hbeta
    hF.c0_pos hF.c1_pos F0 F1 gamma0 gamma1).2
  simpa only [rTr_sub,add_sub_cancel] using hh

theorem rateValues_mono_budget
    (tau : Matrix k k ℂ) (c alpha beta xi eta : ℝ) (h : xi ≤ eta) :
    rateValues tau c alpha beta xi ⊆ rateValues tau c alpha beta eta := by
  rintro y ⟨C0,F0,F1,gamma0,gamma1,hF,hy⟩
  exact ⟨C0,F0,F1,gamma0,gamma1,{ hF with budget := hF.budget.trans h },hy⟩

theorem profile_mono_budget
    (tau : Matrix k k ℂ) (c alpha beta xi eta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hxi : 0 ≤ xi) (h : xi ≤ eta) :
    profile tau c alpha beta xi ≤ profile tau c alpha beta eta := by
  exact csSup_le_csSup (rateValues_bddAbove tau c alpha beta eta hc hc1 hbeta)
    (rateValues_nonempty tau c alpha beta xi htau hc hc1 halpha hbeta hxi)
    (rateValues_mono_budget tau c alpha beta xi eta h)


omit [DecidableEq k] in
/-- The source inverse-dual comparison mass is at most its input mass. This
uses the actual physical overlap inequality at q=1, rather than an assumed
contraction of the desired optimization profile. -/
theorem comparisonMass_le_input_mass
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C0 C1 : Matrix k k ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    comparisonMass C0 C1 c U V ≤ C149.DRE43Completion.mass C0 U+
      C149.DRE43Completion.mass C1 V := by
  classical
  obtain ⟨hO0,hO1⟩ := overlap_contractions U V hU hV
  have ha : 0 < 1-c^2 := by nlinarith
  have h := C149.ThresholdMass.physical_low_mass_bound c 1 hc hc1 U V hU hV
    C0 C1 hC0 hC1 (by simpa using ha)
    (by simpa using hO0) (by simpa using hO1)
  rw [physical_mass_eq C0 C1 c hc hc1 U V hU hV,
    C149.ThresholdMass.input_mass_compression] at h
  simpa only [one_pow,mul_one,div_self ha.ne',one_mul,rTr_fromBlocks,
    C149.DRE43Completion.mass_eq_compressed_trace] using h

/-- Integrating the genuine input-mass bound gives Y≤X for arbitrary
nonnegative spectral rates beneath the common upper integration cap. -/
theorem physicalRateOutput_le_input
    (C0 C1 : Matrix k k ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hbeta : 0 ≤ beta) (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ)
    (hg0 : ∀ i, 0 ≤ gamma0 i) (hg1 : ∀ i, 0 ≤ gamma1 i)
    (hcap0 : ∀ i, gamma0 i ≤ beta) (hcap1 : ∀ i, gamma1 i ≤ beta) :
    physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 ≤
      rTr (C0*rateMatrix F0 gamma0)+rTr (C1*rateMatrix F1 gamma1) := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  have hi := finite_cut_integrable gamma0 gamma1
    (fun S => comparisonMass C0 C1 c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta
  have h0 := finite_cut_integrable gamma0 gamma1
    (fun S => C149.DRE43Completion.mass C0 (cutFrame F0 S.1)) 0 beta
  have h1 := finite_cut_integrable gamma0 gamma1
    (fun S => C149.DRE43Completion.mass C1 (cutFrame F1 S.2)) 0 beta
  calc
    _ ≤ ∫ t in (0:ℝ)..beta,
        C149.DRE43Completion.mass C0 (cutFrame F0 (rateCut gamma0 t))+
        C149.DRE43Completion.mass C1 (cutFrame F1 (rateCut gamma1 t)) := by
      apply intervalIntegral.integral_mono_on hbeta hi (h0.add h1)
      intro t _
      exact comparisonMass_le_input_mass C0 C1 c hc hc1 hC0 hC1 _ _
        (cutFrame_isometry F0 _) (cutFrame_isometry F1 _)
    _ = rTr (C0*rateMatrix F0 gamma0)+rTr (C1*rateMatrix F1 gamma1) := by
      rw [intervalIntegral.integral_add h0 h1,
        rate_input_integral gamma0 F0 C0 beta hg0 hcap0,
        rate_input_integral gamma1 F1 C1 beta hg1 hcap1]
      rfl

theorem rateValues_le_budget
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hbeta : 0 ≤ beta) (hab : alpha ≤ beta)
    {y : ℝ} (hy : y ∈ rateValues tau c alpha beta xi) : y ≤ xi := by
  obtain ⟨C0,F0,F1,gamma0,gamma1,hF,rfl⟩ := hy
  exact (physicalRateOutput_le_input C0 (tau-C0) c beta hc hc1 hbeta
    hF.c0_pos hF.c1_pos F0 F1 gamma0 gamma1 hF.gamma0_nonneg hF.gamma1_nonneg
    hF.gamma0_cap (fun i => (hF.gamma1_cap i).trans hab)).trans hF.budget

theorem profile_le_budget
    (tau : Matrix k k ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile tau c alpha beta xi ≤ xi :=
  csSup_le (rateValues_nonempty tau c alpha beta xi htau hc hc1 halpha hbeta hxi)
    (fun _ hy => rateValues_le_budget tau c alpha beta xi hc hc1 hbeta hab hy)

theorem profile_zero
    (tau : Matrix k k ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hab : alpha ≤ beta) :
    profile tau c alpha beta 0=0 :=
  le_antisymm (profile_le_budget tau c alpha beta 0 htau hc hc1 halpha hbeta hab le_rfl)
    (profile_nonneg tau c alpha beta 0 htau hc hc1 halpha hbeta le_rfl)



/-- Conversely, the full-frame scalar bounds imply the source PSD and matrix
upper-cap conditions. Thus the finite-rate parameterization introduces no
additional spectral generators. -/
theorem rateMatrix_bounds
    (F : Matrix.unitaryGroup k ℂ) (gamma : k → ℝ) (b : ℝ)
    (hlo : ∀ i, 0 ≤ gamma i) (hhi : ∀ i, gamma i ≤ b) :
    (rateMatrix F gamma).PosSemidef ∧ rateMatrix F gamma ≤ b • (1 : Matrix k k ℂ) := by
  have hd : (diagonal (fun i => (gamma i:ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hlo i,by simp⟩)
  constructor
  · exact hd.mul_mul_conjTranspose_same (F : Matrix k k ℂ)
  · apply Matrix.le_iff.mpr
    have hr : (diagonal (fun i => ((b-gamma i:ℝ):ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i =>
        Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hhi i),by simp⟩)
    have he : diagonal (fun i => ((b-gamma i:ℝ):ℂ)) =
        b • (1 : Matrix k k ℂ)-diagonal (fun i => (gamma i:ℂ)) := by
      ext i j
      by_cases hij : i=j <;> simp [hij]
    have heq : (F : Matrix k k ℂ)*diagonal (fun i => ((b-gamma i:ℝ):ℂ))*
        (F : Matrix k k ℂ)ᴴ = b • (1 : Matrix k k ℂ)-rateMatrix F gamma := by
      rw [he]
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,rateMatrix]
      rw [show (F : Matrix k k ℂ)*(F : Matrix k k ℂ)ᴴ=1 from Unitary.coe_mul_star_self F]
    rw [← heq]
    exact hr.mul_mul_conjTranspose_same (F : Matrix k k ℂ)

/-- Every source PSD generator beneath its matrix cap has a full unitary
spectral representation with nonnegative scalar rates beneath that same cap.
This includes zero modes and repeated eigenvalues. -/
theorem exists_capped_rate_representation
    (G : Matrix k k ℂ) (b : ℝ) (hG : G.PosSemidef)
    (hcap : G ≤ b • (1 : Matrix k k ℂ)) :
    ∃ (F : Matrix.unitaryGroup k ℂ) (gamma : k → ℝ),
      rateMatrix F gamma=G ∧ (∀ i, 0 ≤ gamma i) ∧ (∀ i, gamma i ≤ b) := by
  let hH := hG.isHermitian
  let F := hH.eigenvectorUnitary
  let gamma := hH.eigenvalues
  refine ⟨F,gamma,?_,hG.eigenvalues_nonneg,?_⟩
  · simpa only [rateMatrix,Unitary.conjStarAlgAut_apply,Function.comp_def,
      star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem.symm
  · intro i
    have hd : (F : Matrix k k ℂ)ᴴ*G*F=diagonal (fun j => (gamma j:ℂ)) := by
      simpa only [Unitary.conjStarAlgAut_star_apply,Function.comp_def,
        star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal] using
        hH.conjStarAlgAut_star_eigenvectorUnitary
    have hp := (Matrix.le_iff.mp hcap).conjTranspose_mul_mul_same (F : Matrix k k ℂ)
    have heq : (F : Matrix k k ℂ)ᴴ*(b • (1 : Matrix k k ℂ)-G)*F =
        b • (1 : Matrix k k ℂ)-diagonal (fun j => (gamma j:ℂ)) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
        show (F : Matrix k k ℂ)ᴴ*(F : Matrix k k ℂ)=1 from Unitary.coe_star_mul_self F,hd]
    rw [heq] at hp
    have hh := (Complex.nonneg_iff.mp (hp.diag_nonneg (i:=i))).1
    have hr : 0 ≤ b-gamma i := by simpa using hh
    linarith

/-- The full-frame parameterization covers every arbitrary finite source
matrix configuration; compatibility and the actual trace budget are preserved
exactly. The output's frame-choice invariance is a separate statement. -/
theorem exists_feasible_of_generators
    (tau C0 G0 G1 : Matrix k k ℂ) (alpha beta xi : ℝ)
    (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (hG0 : G0.PosSemidef) (hG1 : G1.PosSemidef)
    (hcap0 : G0 ≤ beta • (1 : Matrix k k ℂ))
    (hcap1 : G1 ≤ alpha • (1 : Matrix k k ℂ))
    (hcomp : G0 * tau * G1 = 0)
    (hbudget : rTr (C0 * G0) + rTr ((tau - C0) * G1) ≤ xi) :
    ∃ (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 : k → ℝ),
      rateMatrix F0 gamma0=G0 ∧ rateMatrix F1 gamma1=G1 ∧
        Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1 := by
  obtain ⟨F0,gamma0,heq0,hlo0,hhi0⟩ := exists_capped_rate_representation G0 beta hG0 hcap0
  obtain ⟨F1,gamma1,heq1,hlo1,hhi1⟩ := exists_capped_rate_representation G1 alpha hG1 hcap1
  refine ⟨F0,F1,gamma0,gamma1,heq0,heq1,?_⟩
  exact ⟨hC0,hC1,hlo0,hlo1,hhi0,hhi1,by simpa only [heq0,heq1] using hcomp,
    by simpa only [heq0,heq1] using hbudget⟩

end C149.GeneralRateProfile
