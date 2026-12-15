/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingInputOutputBudget
public import LeanPool.C149.C149.DRE43UniversalRankSupport

/-! C149/C003-B DRE41 §2.3 and DRE44 §3: the physical moving-pair
upper reduction joined to the accepted native rank-support envelope.
This yields an eventual upper bound for each arbitrary supported finite-budget
physical sequence. The finite maximum over ranks is explicit. There is no
assumed output limit, profile continuity, optimizer, minimax exchange, scalar
H/contact identity, or unsupported singular-input finite-cost convention. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingAllPairsRankUpper
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.TwoEigenvalueGeometricWrapper
open C149.ScalarSupportMax C149DRE43RankCount

/-- The finite all-rank support envelope, with precisely the native K_j values. -/
def allRankSupport (N : ℕ) (alpha beta A S : ℝ) : ℝ :=
  (Finset.range (2*N+1)).sup' (by simp) (fun j => rankEnvelope N j alpha beta A S)

lemma rankEnvelope_le_allRankSupport (N j : ℕ) (alpha beta A S : ℝ)
    (hj : j ≤ 2 * N) :
    rankEnvelope N j alpha beta A S ≤ allRankSupport N alpha beta A S := by
  exact Finset.le_sup' (s := Finset.range (2*N+1))
    (f := fun j => rankEnvelope N j alpha beta A S) (Finset.mem_range.mpr (by omega))

/-- A subsequence compactness upper argument; no boundedness or desired limit
is assumed of the original real sequence. -/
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

/-- Source all-pairs asymptotic upper support, for one fixed repeated-spectrum
helper. For every admissible multiplier and every positive tolerance the actual
noisy output Umegaki/time is eventually below lambda*xi + max_j K_j + tolerance.
The full coherent inputs may have singular references, but ordinary finite cost
requires eventual kernel support. This is an upper support theorem for every
sequence, not a scalar evaluation of the source's all-input profile curve. -/
theorem physical_moving_all_pairs_rank_upper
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
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      quantumRelEntropy
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (R k) 0) (physicalLabelBlock (R k) 1))
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (S k) 0) (physicalLabelBlock (S k) 1)) / time k ≤
      lambda*ξ + allRankSupport N α β (1-c^2-lambda)
        (supportMax p q c α β lambda (hq.trans hqp) hq hpq1 hc.le hc1) + ε := by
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
  apply eventual_upper_of_subsequence_limits
  intro ψ hψ
  obtain ⟨φ,C₀,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hX,hfaith,hout⟩ :=
    C149.DRE44.MovingInputOutputBudget.physical_moving_input_budget_output_native_Y
      (R ∘ ψ) (S ∘ ψ) (repeatedHelper N p q) (fun k => hR (ψ k)) (fun k => hS (ψ k))
      (fun k => hRτ (ψ k)) (fun k => hSτ (ψ k)) hτtrace
      (time ∘ ψ) (budget ∘ ψ) ξ (htime.comp hψ.tendsto_atTop) (fun k => htime1 (ψ k))
      (hbudgetlim.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hinput)
      α β hα hαβ.le c hc hc1 κ K (q/(N:ℝ)) (p/(N:ℝ)) hκ hK
      (div_pos hq hNp) (div_pos (hq.trans hqp) hNp) hfloor hceil
      (σ₀ ∘ ψ) (σ₁ ∘ ψ) (hψ.tendsto_atTop.eventually hnoise)
  have hr₀ : rateMatrix F₀ gamma₀ = G₀ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₀.symm
  have hr₁ : rateMatrix F₁ gamma₁ = G₁ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₁.symm
  have hsupp := C149.DRE43UniversalRankSupport.physical_rate_output_le_generator_rankEnvelope
    hN p q c α β lambda hq hqp hpq1 hc.le hc1 hα hαβ hlambda hmargin F₀ F₁ gamma₀ gamma₁
    (fun i => (hγ₀ i).1) (fun i => (hγ₁ i).1)
    (fun i => (hγ₀ i).2) (fun i => (hγ₁ i).2)
    (by simpa only [hr₀,hr₁] using hcompat)
    C₀ (repeatedHelper N p q-C₀) (Matrix.nonneg_iff_posSemidef.mp hCnonneg)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hCcap)) (by abel)
  rw [hr₀,hr₁] at hsupp
  simp only [C003B.BlockGap.rTr,Matrix.trace_add,Complex.add_re] at hsupp
  dsimp only [C003B.PositiveTrace.rTr] at hX
  have hj : G₁.rank ≤ 2*N := by
    simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using G₁.rank_le_card_width
  have henv := rankEnvelope_le_allRankSupport N G₁.rank α β (1-c^2-lambda)
    (supportMax p q c α β lambda (hq.trans hqp) hq hpq1 hc.le hc1) hj
  refine ⟨φ,physicalRateOutput C₀ (repeatedHelper N p q-C₀) c β F₀ F₁ gamma₀ gamma₁,
    hφ,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hX hlambda]
  · simpa only [Function.comp_apply] using hout

end C149.DRE44.MovingAllPairsRankUpper
