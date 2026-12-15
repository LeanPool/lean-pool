/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingOutputUmegaki
public import LeanPool.C149.C149PhysicalInputJoin
public import LeanPool.C149.C003B.ProductCone

/-! C149/C003-B DRE41–44: one physical subsequence joins input budget
feasibility to the actual noisy output Umegaki/native-Y limit. The full input
pair may have coherent labels and singular references. Eventual kernel support
makes its finite CFC formula ordinary supported Umegaki divergence. An actual
input budget is assumed, but no input or output divergence limit is assumed.
Unsupported references with extended infinite cost are outside this theorem. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingInputOutputBudget
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.DRE44.RawRateAdmissibility
open C149.ClippedReference C149.ClippedInputCost C149.ProfileRelativeEntropy

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The supported finite-cost budget upper-reduction interface of source DRE41
§2.3. One and the same physical moving subsequence has source-feasible C/G with
X≤ξ and actual noisy output Umegaki/time→native Y. The budget may vary with time;
only its normalized limit is prescribed. Singular reference support is explicit,
and no profile, optimizer, rank bound, or divergence limit is a premise. -/
theorem physical_moving_input_budget_output_native_Y
    (R S : ℕ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ) (τ : Matrix H H ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, C003B.TracialBinaryCQ.helperMarginal (R k) = τ)
    (hSτ : ∀ k, C003B.TracialBinaryCQ.helperMarginal (S k) = τ)
    (hτtrace : Matrix.trace τ = 1)
    (time budget : ℕ → ℝ) (ξ : ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 ξ))
    (hinput : ∀ᶠ k : ℕ in atTop,
      C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k) ∧
      quantumRelEntropy (R k) (S k) ≤ budget k)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K m M : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤
        K * Real.exp (-time k * α) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤
        K * Real.exp (-time k * β)) :
    ∃ (φ : ℕ → ℕ) (C₀lim G₀ G₁ : Matrix H H ℂ)
      (F₀ F₁ : Matrix.unitaryGroup H ℂ) (gamma₀ gamma₁ : H → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => physicalLabelBlock (R (φ k)) 0) atTop (𝓝 C₀lim) ∧
      0 ≤ C₀lim ∧ C₀lim ≤ τ ∧
      Tendsto (fun k => rawGenerator (physicalLabelBlock (S (φ k)) 0)
        β (time (φ k))) atTop (𝓝 G₀) ∧
      Tendsto (fun k => rawGenerator (physicalLabelBlock (S (φ k)) 1)
        α (time (φ k))) atTop (𝓝 G₁) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 ∧
      G₀ = spectralState F₀ gamma₀ ∧ G₁ = spectralState F₁ gamma₁ ∧
      (∀ i, 0 ≤ gamma₀ i ∧ gamma₀ i ≤ β) ∧
      (∀ i, 0 ≤ gamma₁ i ∧ gamma₁ i ≤ α) ∧
      rTr (C₀lim*G₀) + rTr ((τ-C₀lim)*G₁) ≤ ξ ∧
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
        (𝓝 (physicalRateOutput C₀lim (τ-C₀lim) c β F₀ F₁ gamma₀ gamma₁)) := by
  let A₀ k := physicalLabelBlock (S k) 0
  let A₁ k := physicalLabelBlock (S k) 1
  let C₀ k := physicalLabelBlock (R k) 0
  have hA₀ (k : ℕ) : (A₀ k).PosSemidef := (hS k).submatrix _
  have hA₁ (k : ℕ) : (A₁ k).PosSemidef := (hS k).submatrix _
  have hsum (k : ℕ) : A₀ k + A₁ k = τ :=
    (physicalLabelBlock_sum (S k)).trans (hSτ k)
  have hRsum (k : ℕ) : C₀ k + physicalLabelBlock (R k) 1 = τ :=
    (physicalLabelBlock_sum (R k)).trans (hRτ k)
  have hRlabel1 (k : ℕ) : physicalLabelBlock (R k) 1 = τ-C₀ k := by
    rw [← hRsum k]
    module
  have hC₀ (k : ℕ) : (C₀ k).PosSemidef ∧ C₀ k ≤ τ := by
    refine ⟨(hR k).submatrix _,?_⟩
    rw [← hRsum k]
    exact le_add_of_nonneg_right ((hR k).submatrix (fun i => (1,i))).nonneg
  have hτ : τ.PosDef :=
    (((Matrix.PosDef.one (n := H) (R := ℂ)).smul hm).isStrictlyPositive.of_le hfloor).posDef
  have hτ1 : τ ≤ 1 :=
    Matrix.le_iff.mpr (C003B.ProductCone.trace_one_le_identity hτ.posSemidef hτtrace)
  have hτTr : rTr τ = 1 := by simp only [rTr,hτtrace,Complex.one_re]
  obtain ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hfaith,hout⟩ :=
    C149.DRE44.MovingOutputUmegaki.physical_moving_output_Umegaki_native_Y
      A₀ A₁ C₀ τ hA₀ hA₁ hsum hC₀ hτ1 hτtrace time htime htime1
      α β hα hαβ c hc hc1 κ K m M hκ hK hm hM hfloor hceil σ₀ σ₁ hnoise
  have htφ : Tendsto (time ∘ φ) atTop atTop := htime.comp hφ.tendsto_atTop
  have hG₀clip := clippedGenerator_tendsto_of_raw
    (A₀ ∘ φ) (fun k => hA₀ (φ k)) β (time ∘ φ) htφ G₀ hG₀
  have hG₁clip := clippedGenerator_tendsto_of_raw
    (A₁ ∘ φ) (fun k => hA₁ (φ k)) α (time ∘ φ) htφ G₁ hG₁
  have hC₁ : Tendsto (fun k => physicalLabelBlock (R (φ k)) 1)
      atTop (𝓝 (τ-C₀lim)) := by
    simpa only [hRlabel1,Function.comp_apply] using
      (tendsto_const_nhds (x := τ)).sub hC
  have hpair₀ := C149.GraphEntropyExpansion.tendsto_real_trace (hC.mul hG₀clip)
  have hpair₁ := C149.GraphEntropyExpansion.tendsto_real_trace (hC₁.mul hG₁clip)
  have hX : Tendsto (fun k =>
      cappedInputCoefficient (A₀ (φ k)) (C₀ (φ k)) β (time (φ k)) +
      cappedInputCoefficient (A₁ (φ k)) (physicalLabelBlock (R (φ k)) 1) α (time (φ k)))
      atTop (𝓝 (rTr (C₀lim*G₀) + rTr ((τ-C₀lim)*G₁))) := by
    simpa only [cappedInputCoefficient,clippedGenerator,rTr,Function.comp_apply] using
      hpair₀.add hpair₁
  let E : ℝ := matrixEntropy τ + 2*Real.log 2
  have hEover : Tendsto (fun k => E / time (φ k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp htφ).const_mul E
  have hupper : Tendsto (fun k => budget (φ k) / time (φ k) + E / time (φ k))
      atTop (𝓝 ξ) := by
    simpa only [add_zero,Function.comp_apply] using
      (hbudgetlim.comp hφ.tendsto_atTop).add hEover
  have hXbudget : rTr (C₀lim*G₀) + rTr ((τ-C₀lim)*G₁) ≤ ξ := by
    apply le_of_tendsto_of_tendsto hX hupper
    filter_upwards [hφ.tendsto_atTop.eventually hinput] with k hk
    have htpos : 0 < time (φ k) := lt_of_lt_of_le zero_lt_one (htime1 (φ k))
    have hf := C149.PhysicalInputJoin.supported_physical_input_bound
      (R (φ k)) (S (φ k)) τ hτ (hR (φ k)) (hS (φ k))
      (hRτ (φ k)) (hSτ (φ k)) hk.1 hτTr α β (time (φ k)) htpos
    have hb : time (φ k) *
        (cappedInputCoefficient (A₀ (φ k)) (C₀ (φ k)) β (time (φ k)) +
         cappedInputCoefficient (A₁ (φ k)) (physicalLabelBlock (R (φ k)) 1) α (time (φ k)))
        ≤ budget (φ k) + E := by
      change time (φ k) * _ ≤ _ at hf
      dsimp only [A₀,A₁,C₀,E]
      linarith [hk.2]
    calc
      _ ≤ (budget (φ k)+E) / time (φ k) :=
        (le_div_iff₀ htpos).mpr (by simpa only [mul_comm] using hb)
      _ = budget (φ k) / time (φ k) + E / time (φ k) := by ring
  refine ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hXbudget,?_,?_⟩
  · simpa only [A₀,A₁,C₀,hRlabel1] using hfaith
  · simpa only [A₀,A₁,C₀,hRlabel1] using hout

end C149.DRE44.MovingInputOutputBudget
