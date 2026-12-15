/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40LambdaAPhysicalIntegral
public import LeanPool.C149.C149MovingInputOutputBudget

/-! C149/C003-B DRE40–44: fixed slope a=3/4 on the SAME extracted
physical moving pair. Full coherent supported finite-budget input pairs are
retained. The literal output rate integral is bounded by aX+mu using the accepted
physical spectral-cut theorem, then the same extraction's input coefficient
X≤ξ and actual noisy-output limit yield an eventual upper. No desired output
bound or output divergence limit is assumed; no rank maximum, scalar H identity,
profile supremum, all-input equality, or infimum/maximum exchange is asserted. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE40LambdaA.MovingUpper
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.TwoEigenvalueGeometricWrapper

/-- An arbitrary real sequence has an eventual upper if every subsequence
admits a further convergent subsequence whose limit satisfies that upper. -/
private theorem eventual_upper_of_subsequence_limits (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (y : ℝ), StrictMono φ ∧ y ≤ B ∧
        Tendsto (fun k => f (ψ (φ k))) atTop (𝓝 y)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k ≤ B+ε := by
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ k : ℕ in atTop, B+ε < f k := by
    simpa only [Filter.not_eventually,not_le] using hn
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨φ,y,hφ,hy,hlim⟩ := h ψ hψ
  have hlo : B+ε ≤ y :=
    ge_of_tendsto hlim (Eventually.of_forall (fun k => (hbad (φ k)).le))
  linarith

/-- For every fixed repeated helper of positive rank, every full coherent PSD
moving input pair with that exact marginal and eventual supported finite input
budget obeys the fixed a-slope upper for its ACTUAL noisy output Umegaki.
The source controls are p=4/5,q=1/5,c=1/2,alpha=1,beta=2. The spectral-cut
inequality is applied to the very C/G/frame tuple supplying both X≤ξ and the
output limit. Arbitrary complex tau-orthogonal cut frames and non-block-diagonal
comparison blocks remain allowed. This is a per-sequence upper for arbitrary ξ;
it is not an all-input equality or a claim about a physical profile supremum. -/
theorem physical_moving_lambda_a_upper
    (N : ℕ) (hN : 0 < N)
    (R S : ℕ → Matrix (Fin 2 × (Fin N ⊕ Fin N)) (Fin 2 × (Fin N ⊕ Fin N)) ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, helperMarginal (R k) = repeatedHelper N (4 / 5) (1 / 5))
    (hSτ : ∀ k, helperMarginal (S k) = repeatedHelper N (4 / 5) (1 / 5))
    (time budget : ℕ → ℝ) (ξ : ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 ξ))
    (hinput : ∀ᶠ k : ℕ in atTop,
      C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k) ∧
      quantumRelEntropy (R k) (S k) ≤ budget k)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame (1 / 2)) 0‖ ≤ K * Real.exp (-time k * 1) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame (1 / 2)) 1‖ ≤ K * Real.exp (-time k * 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      quantumRelEntropy
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (R k) 0) (physicalLabelBlock (R k) 1))
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (S k) 0) (physicalLabelBlock (S k) 1)) / time k ≤
      (3/4:ℝ)*ξ + 108/2275 + ε := by
  classical
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hτtrace : Matrix.trace (repeatedHelper N (4/5) (1/5)) = 1 := by
    simp only [repeatedHelper,Matrix.trace_diagonal,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNp.ne'
    field_simp
    norm_num
  obtain ⟨hfloor,hceil⟩ := C149.DRE43Completion.repeatedHelper_bounds
    N hN (4/5) (1/5) (by norm_num)
  apply eventual_upper_of_subsequence_limits
  intro ψ hψ
  obtain ⟨φ,C₀,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hX,hfaith,hout⟩ :=
    C149.DRE44.MovingInputOutputBudget.physical_moving_input_budget_output_native_Y
      (R ∘ ψ) (S ∘ ψ) (repeatedHelper N (4/5) (1/5))
      (fun k => hR (ψ k)) (fun k => hS (ψ k))
      (fun k => hRτ (ψ k)) (fun k => hSτ (ψ k)) hτtrace
      (time ∘ ψ) (budget ∘ ψ) ξ (htime.comp hψ.tendsto_atTop) (fun k => htime1 (ψ k))
      (hbudgetlim.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hinput)
      1 2 (by norm_num) (by norm_num) (1/2) (by norm_num) (by norm_num)
      κ K ((1/5)/(N:ℝ)) ((4/5)/(N:ℝ)) hκ hK
      (div_pos (by norm_num) hNp) (div_pos (by norm_num) hNp) hfloor hceil
      (σ₀ ∘ ψ) (σ₁ ∘ ψ) (hψ.tendsto_atTop.eventually hnoise)
  have hr₀ : rateMatrix F₀ gamma₀ = G₀ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₀.symm
  have hr₁ : rateMatrix F₁ gamma₁ = G₁ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₁.symm
  have hsupp := C149.DRE40LambdaA.physical_rate_output_sub_a_input_le_mu N hN
    F₀ F₁ gamma₀ gamma₁ (fun i => (hγ₀ i).1) (fun i => (hγ₁ i).1)
    (fun i => (hγ₀ i).2) (fun i => (hγ₁ i).2)
    (by simpa only [hr₀,hr₁] using hcompat)
    C₀ (repeatedHelper N (4/5) (1/5)-C₀)
    (Matrix.nonneg_iff_posSemidef.mp hCnonneg)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hCcap)) (by abel)
  rw [hr₀,hr₁] at hsupp
  simp only [C003B.BlockGap.rTr,Matrix.trace_add,Complex.add_re] at hsupp
  dsimp only [C003B.PositiveTrace.rTr] at hX
  refine ⟨φ,physicalRateOutput C₀ (repeatedHelper N (4/5) (1/5)-C₀)
    (1/2) 2 F₀ F₁ gamma₀ gamma₁,hφ,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hX (show (0:ℝ) ≤ 3/4 by norm_num)]
  · simpa only [Function.comp_apply] using hout

end C149.DRE40LambdaA.MovingUpper
