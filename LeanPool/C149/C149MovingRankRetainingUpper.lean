/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingInputOutputBudget
public import LeanPool.C149.C149.DRE43UniversalRankSupport

/-! C149/C003-B DRE41–44: retain the rank of the same extracted physical
label-one generator across the actual noisy output limit and input budget.
All admissible supporting multipliers act on that one tuple. The separate
zero-rank endpoint is the source one-label identity, not an evaluation of H. -/

@[expose] public section


noncomputable section
open Matrix Filter MeasureTheory Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingRankRetainingUpper
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.TwoEigenvalueGeometricWrapper
open C149.ScalarSupportMax C149DRE43RankCount C149.DRE43Completion
open C149.DRE44.RawRateAdmissibility

/-- Vanishing label-one generator rank removes every nonnegative label-one
rate. The literal inverse-dual threshold integral is then a times the surviving
label-zero input coefficient, for arbitrary complex comparison coherences. -/
theorem physical_rate_output_one_label_of_rank_zero
    {H : Type*} [Fintype H] [DecidableEq H]
    (C₀ C₁ : Matrix H H ℂ) (c β : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hβ : 0 ≤ β) (F₀ F₁ : Matrix.unitaryGroup H ℂ) (gamma₀ gamma₁ : H → ℝ)
    (hγ₀ : ∀ i, 0 ≤ gamma₀ i) (hcap₀ : ∀ i, gamma₀ i ≤ β)
    (hγ₁ : ∀ i, 0 ≤ gamma₁ i) (hrank : (rateMatrix F₁ gamma₁).rank = 0) :
    rateMatrix F₁ gamma₁ = 0 ∧
    physicalRateOutput C₀ C₁ c β F₀ F₁ gamma₀ gamma₁ =
      (1-c^2)*rTr (C₀*rateMatrix F₀ gamma₀) := by
  classical
  have hcut : rateCut gamma₁ 0 = ∅ := Finset.card_eq_zero.mp
    ((C149.DRE43UniversalRankSupport.rateMatrix_rank_eq_positive_cut F₁ gamma₁ hγ₁).symm.trans
      hrank)
  have hzero (i : H) : gamma₁ i = 0 := by
    have hn : i ∉ rateCut gamma₁ 0 := by rw [hcut]; simp
    simp only [rateCut,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hn
    exact le_antisymm hn (hγ₁ i)
  refine ⟨by simp [rateMatrix,hzero],?_⟩
  unfold physicalRateOutput
  calc
    _ = ∫ t in 0..β, (1-c^2)*mass C₀ (cutFrame F₀ (rateCut gamma₀ t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hβ] at ht
      have hempty := rateCut_eq_empty gamma₁ 0 t (by intro i; rw [hzero i]) ht.1
      have hi : IsEmpty ↥(rateCut gamma₁ t) := by rw [hempty]; infer_instance
      let := hi
      dsimp only
      rw [physical_mass_eq C₀ C₁ c hc hc1 _ _ (cutFrame_isometry F₀ _) (cutFrame_isometry F₁ _)]
      exact comparisonMass_empty_right C₀ C₁ c hc hc1 _ _
    _ = (1-c^2)*rTr (C₀*rateMatrix F₀ gamma₀) := by
      rw [intervalIntegral.integral_const_mul,rate_input_integral gamma₀ F₀ C₀ β hγ₀ hcap₀]
      rfl

/-- A one-label input coefficient has the actual global beta cap, since its
comparison mass is at most the trace-one helper. -/
theorem one_label_input_coefficient_le_cap
    {H : Type*} [Fintype H] [DecidableEq H]
    (τ C₀ G₀ : Matrix H H ℂ) (β : ℝ) (hβ : 0 ≤ β)
    (hτtrace : Matrix.trace τ = 1) (hC₀ : 0 ≤ C₀) (hCcap : C₀ ≤ τ)
    (hGcap : G₀ ≤ β • (1 : Matrix H H ℂ)) :
    rTr (C₀*G₀) ≤ β := by
  have hmass := C003B.PositiveTrace.rTr_nonneg
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hCcap))
  have hτ : rTr τ = 1 := by simp only [rTr,hτtrace,Complex.one_re]
  rw [C003B.PositiveTrace.rTr_sub,hτ] at hmass
  have hbound := C003B.PositiveTrace.trace_mul_nonneg
    (Matrix.nonneg_iff_posSemidef.mp hC₀)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hGcap))
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    C003B.PositiveTrace.rTr_sub,C003B.PositiveTrace.rTr_real_smul] at hbound
  exact (by linarith : rTr (C₀*G₀) ≤ β*rTr C₀).trans
    ((mul_le_mul_of_nonneg_left (by linarith : rTr C₀ ≤ 1) hβ).trans_eq (mul_one β))

/-- One physical extraction, independent of lambda, retains capped compatible
generators, the input budget, actual noisy-output limit, and all rank-stratified
support inequalities. Rank zero separately gives the one-label endpoint. No
maximum over ranks, H identity, optimizer or output-limit premise is used. -/
theorem physical_moving_rank_retaining_upper
    (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (R S : ℕ → Matrix (Fin 2 × (Fin N ⊕ Fin N)) (Fin 2 × (Fin N ⊕ Fin N)) ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, helperMarginal (R k) = repeatedHelper N p q)
    (hSτ : ∀ k, helperMarginal (S k) = repeatedHelper N p q)
    (time budget : ℕ → ℝ) (ξ : ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 ξ))
    (hinput : ∀ᶠ k : ℕ in atTop,
      C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k) ∧
      quantumRelEntropy (R k) (S k) ≤ budget k)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤ K * Real.exp (-time k * α) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤ K * Real.exp (-time k * β))
 :
    ∃ (φ : ℕ → ℕ) (C₀lim G₀ G₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
      (F₀ F₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ) (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => physicalLabelBlock (R (φ k)) 0) atTop (𝓝 C₀lim) ∧
      0 ≤ C₀lim ∧ C₀lim ≤ (repeatedHelper N p q) ∧
      Tendsto (fun k => rawGenerator (physicalLabelBlock (S (φ k)) 0)
        β (time (φ k))) atTop (𝓝 G₀) ∧
      Tendsto (fun k => rawGenerator (physicalLabelBlock (S (φ k)) 1)
        α (time (φ k))) atTop (𝓝 G₁) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) ∧
      G₀ * (repeatedHelper N p q) * G₁ = 0 ∧
      G₀ = spectralState F₀ gamma₀ ∧ G₁ = spectralState F₁ gamma₁ ∧
      (∀ i, 0 ≤ gamma₀ i ∧ gamma₀ i ≤ β) ∧
      (∀ i, 0 ≤ gamma₁ i ∧ gamma₁ i ≤ α) ∧
      rTr (C₀lim*G₀) + rTr (((repeatedHelper N p q)-C₀lim)*G₁) ≤ ξ ∧
      (∀ᶠ k : ℕ in atTop,
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
          (physicalLabelBlock (R (φ k)) 0) (physicalLabelBlock (R (φ k)) 1)).PosDef ∧
        trace (preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
          (physicalLabelBlock (R (φ k)) 0) (physicalLabelBlock (R (φ k)) 1)) = 1 ∧
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
          (physicalLabelBlock (S (φ k)) 0) (physicalLabelBlock (S (φ k)) 1)).PosDef ∧
        trace (preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
          (physicalLabelBlock (S (φ k)) 0) (physicalLabelBlock (S (φ k)) 1)) = 1) ∧
      Tendsto (fun k => quantumRelEntropy
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
          (physicalLabelBlock (R (φ k)) 0) (physicalLabelBlock (R (φ k)) 1))
        (preparedOutput (σ₀ (φ k)) (σ₁ (φ k))
          (physicalLabelBlock (S (φ k)) 0) (physicalLabelBlock (S (φ k)) 1)) /
          time (φ k)) atTop
        (𝓝 (physicalRateOutput C₀lim ((repeatedHelper N p q)-C₀lim) c β F₀ F₁ gamma₀ gamma₁)) ∧
      G₁.rank ≤ 2*N ∧
      (∀ lambda : ℝ, 0 ≤ lambda →
        lambda ≤ 1-c^2-C149.DRE43TraceScalar.chi (p/q)*
          ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2)) →
        physicalRateOutput C₀lim (repeatedHelper N p q-C₀lim) c β F₀ F₁ gamma₀ gamma₁ ≤
          lambda*ξ + rankEnvelope N G₁.rank α β (1-c^2-lambda)
            (supportMax p q c α β lambda (hq.trans hqp) hq hpq1 hc.le hc1)) ∧
      (G₁.rank = 0 → G₁ = 0 ∧
        physicalRateOutput C₀lim (repeatedHelper N p q-C₀lim) c β F₀ F₁ gamma₀ gamma₁ =
          (1-c^2)*(rTr (C₀lim*G₀) + rTr ((repeatedHelper N p q-C₀lim)*G₁)) ∧
        physicalRateOutput C₀lim (repeatedHelper N p q-C₀lim) c β F₀ F₁ gamma₀ gamma₁ ≤
          (1-c^2)*min ξ β) := by
  classical
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hτtrace : Matrix.trace (repeatedHelper N p q) = 1 := by
    simp only [repeatedHelper,Matrix.trace_diagonal,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNp.ne'
    field_simp
    exact_mod_cast hpq1
  obtain ⟨hfloor,hceil⟩ := C149.DRE43Completion.repeatedHelper_bounds N hN p q hqp.le
  obtain ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hX,hfaith,hout⟩ :=
    C149.DRE44.MovingInputOutputBudget.physical_moving_input_budget_output_native_Y
      R S (repeatedHelper N p q) hR hS hRτ hSτ hτtrace time budget ξ htime htime1
      hbudgetlim hinput α β hα hαβ.le c hc hc1 κ K (q/(N:ℝ)) (p/(N:ℝ)) hκ hK
      (div_pos hq hNp) (div_pos (hq.trans hqp) hNp) hfloor hceil σ₀ σ₁ hnoise
  have hr₀ : rateMatrix F₀ gamma₀ = G₀ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₀.symm
  have hr₁ : rateMatrix F₁ gamma₁ = G₁ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₁.symm
  refine ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hX,hfaith,hout,?_,?_,?_⟩
  · simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using G₁.rank_le_card_width
  · intro lambda hlambda hmargin
    have hsupp := C149.DRE43UniversalRankSupport.physical_rate_output_le_generator_rankEnvelope
      hN p q c α β lambda hq hqp hpq1 hc.le hc1 hα hαβ hlambda hmargin F₀ F₁ gamma₀ gamma₁
      (fun i => (hγ₀ i).1) (fun i => (hγ₁ i).1)
      (fun i => (hγ₀ i).2) (fun i => (hγ₁ i).2)
      (by simpa only [hr₀,hr₁] using hcompat)
      C₀lim (repeatedHelper N p q-C₀lim) (Matrix.nonneg_iff_posSemidef.mp hCnonneg)
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hCcap)) (by abel)
    rw [hr₀,hr₁] at hsupp
    simp only [C003B.BlockGap.rTr,Matrix.trace_add,Complex.add_re] at hsupp
    dsimp only [C003B.PositiveTrace.rTr] at hX ⊢
    nlinarith [mul_le_mul_of_nonneg_left hX hlambda]
  · intro hzero
    obtain ⟨hGzero,hY⟩ := physical_rate_output_one_label_of_rank_zero
      C₀lim (repeatedHelper N p q-C₀lim) c β hc.le hc1 (hα.trans hαβ).le
      F₀ F₁ gamma₀ gamma₁ (fun i => (hγ₀ i).1) (fun i => (hγ₀ i).2)
      (fun i => (hγ₁ i).1) (by simpa only [hr₁] using hzero)
    rw [hr₁] at hGzero
    rw [hr₀] at hY
    have hXzero : rTr (C₀lim*G₀) ≤ ξ := by simpa only [hGzero,mul_zero,rTr,trace_zero,
      Complex.zero_re,add_zero] using hX
    have hXcap := one_label_input_coefficient_le_cap
      (repeatedHelper N p q) C₀lim G₀ β (hα.trans hαβ).le hτtrace hCnonneg hCcap hG₀cap
    have ha : 0 ≤ 1-c^2 := by nlinarith
    refine ⟨hGzero,?_,?_⟩
    · simpa only [hGzero,mul_zero,rTr,trace_zero,Complex.zero_re,add_zero] using hY
    · rw [hY]
      exact mul_le_mul_of_nonneg_left (le_min hXzero hXcap) ha

end C149.DRE44.MovingRankRetainingUpper
