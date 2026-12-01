/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46PhysicalIntegral
public import LeanPool.C149.C149PhysicalProfileSupremum
public import LeanPool.C149.C149QubitLateScalar
public import LeanPool.C149.C149MovingOutputUmegaki
public import LeanPool.C149.C003B.ProductCone

/-! Input-independent physical saturation upper for an arbitrary fixed finite
faithful trace-one helper and general controls. The only internal interface is
the threshold-mass cap, proved independently in C149GeneralSharpSaturation.
Actual moving coherent pairs are reduced by output-only compact extraction.
No input-cost limit or assumed output limit appears in the reduction. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.FullInfiniteInputUpper
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE43ThresholdSupport C149.TwoEigenvalueGeometricWrapper C149.DRE46Scalar

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Internal interface for the independently proved threshold saturation cap.
No physical output-limit assumption appears here. -/
def RateOutputCap (tau : Matrix H H ℂ) (c alpha beta : ℝ) : Prop :=
  ∀ (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ),
    (∀ i, 0≤gamma0 i ∧ gamma0 i≤beta) →
    (∀ i, 0≤gamma1 i ∧ gamma1 i≤alpha) →
    rateMatrix F0 gamma0 * tau * rateMatrix F1 gamma1=0 →
    ∀ C0 : Matrix H H ℂ, C0.PosSemidef → C0≤tau →
      physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1≤(1-c^2)*beta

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

/-- The actual arbitrary coherent PSD moving pair has normalized output at most
(1-c^2)*beta asymptotically, with no restriction on its input divergence. -/
theorem physical_moving_saturation_upper
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hcap : RateOutputCap tau c alpha beta)
    (R S : ℕ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, helperMarginal (R k) = tau)
    (hSτ : ∀ k, helperMarginal (S k) = tau)
    (time : ℕ → ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * alpha)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * beta)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤ K * Real.exp (-time k * alpha) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤ K * Real.exp (-time k * beta)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      quantumRelEntropy
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (R k) 0) (physicalLabelBlock (R k) 1))
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (S k) 0) (physicalLabelBlock (S k) 1)) / time k ≤
      ((1-c^2)*beta) + ε := by
  classical
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds htau
  apply eventual_upper_of_subsequence_limits
  intro ψ hψ
  let A₀ k := physicalLabelBlock (S (ψ k)) 0
  let A₁ k := physicalLabelBlock (S (ψ k)) 1
  let C₀ k := physicalLabelBlock (R (ψ k)) 0
  have hA₀ (k : ℕ) : (A₀ k).PosSemidef := (hS (ψ k)).submatrix _
  have hA₁ (k : ℕ) : (A₁ k).PosSemidef := (hS (ψ k)).submatrix _
  have hsum (k : ℕ) : A₀ k + A₁ k = tau :=
    (physicalLabelBlock_sum (S (ψ k))).trans (hSτ (ψ k))
  have hRsum (k : ℕ) : C₀ k + physicalLabelBlock (R (ψ k)) 1 =
      tau :=
    (physicalLabelBlock_sum (R (ψ k))).trans (hRτ (ψ k))
  have hRlabel1 (k : ℕ) : physicalLabelBlock (R (ψ k)) 1 =
      tau-C₀ k := by
    rw [←hRsum k]
    module
  have hC₀ (k : ℕ) : (C₀ k).PosSemidef ∧ C₀ k ≤ tau := by
    refine ⟨(hR (ψ k)).submatrix _,?_⟩
    rw [←hRsum k]
    exact le_add_of_nonneg_right ((hR (ψ k)).submatrix (fun i => (1,i))).nonneg
  have hτ1 : tau ≤ 1 :=
    Matrix.le_iff.mpr (C003B.ProductCone.trace_one_le_identity htau.posSemidef htauTrace)
  obtain ⟨φ,C₀lim,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hfaith,hout⟩ :=
    C149.DRE44.MovingOutputUmegaki.physical_moving_output_Umegaki_native_Y
      A₀ A₁ C₀ (tau) hA₀ hA₁ hsum hC₀ hτ1 htauTrace
      (time ∘ ψ) (htime.comp hψ.tendsto_atTop) (fun k => htime1 (ψ k))
      alpha beta ha hab c hc hc1
      κ K m M hκ hK hm (hm.trans_le hmM) hfloor hceil
      (σ₀ ∘ ψ) (σ₁ ∘ ψ) (hψ.tendsto_atTop.eventually hnoise)
  have hr₀ : rateMatrix F₀ gamma₀ = G₀ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₀.symm
  have hr₁ : rateMatrix F₁ gamma₁ = G₁ := by
    simpa only [rateMatrix,spectralState,realDiagonal,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hspec₁.symm
  have hsupp := hcap F₀ F₁ gamma₀ gamma₁ hγ₀ hγ₁
    (by simpa only [hr₀,hr₁] using hcompat) C₀lim
    (Matrix.nonneg_iff_posSemidef.mp hCnonneg) hCcap
  refine ⟨φ,physicalRateOutput C₀lim (tau-C₀lim)
    c beta F₀ F₁ gamma₀ gamma₁,hφ,hsupp,?_⟩
  · simpa only [Function.comp_apply,A₀,A₁,C₀,hRlabel1] using hout

/-- For every fixed finite faithful helper, the actual finite-time output
set is nonempty and bounded above eventually, and its exact/budget sSup/T has
the input-independent saturation upper (1-c^2)*beta. Domain boundedness is a conclusion. Only this
sequence version asks for nonempty domains at every index. -/
theorem physical_profile_saturation_upper
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hcap : RateOutputCap tau c alpha beta)
    (mode : InputMode) (time budget : ℕ → ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hdom : ∀ k, (admissiblePairs (tau) mode (budget k)).Nonempty)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * alpha)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * beta)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤ K * Real.exp (-time k * alpha) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤ K * Real.exp (-time k * beta)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (noisyOutputValues (σ₀ k) (σ₁ k) (tau) mode (budget k)).Nonempty ∧
      BddAbove (noisyOutputValues (σ₀ k) (σ₁ k)
        (tau) mode (budget k)) ∧
      noisyProfile (σ₀ k) (σ₁ k) (tau) mode (budget k) / time k ≤
        ((1-c^2)*beta) + ε := by
  classical
  let D (k : ℕ) := admissiblePairs (tau) mode (budget k)
  let f (k : ℕ) (P : PSDPair H) :=
    noisyOutputValue (σ₀ k) (σ₁ k) P / time k
  let B := ((1-c^2)*beta)
  have hselected (P : ℕ → PSDPair H) (hP : ∀ k, P k ∈ D k) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k (P k) ≤ B+ε := by
    exact physical_moving_saturation_upper tau htau htauTrace c alpha beta hc hc1 ha hab hcap
      (fun k => (P k).comparison) (fun k => (P k).reference)
      (fun k => (P k).comparison_psd) (fun k => (P k).reference_psd)
      (fun k => (hP k).1) (fun k => (hP k).2.1)
      time htime htime1
      κ K hκ hK σ₀ σ₁ hnoise
  have hu := eventual_uniform_upper_of_all_selections D f B hdom hselected
  intro ε hε
  filter_upwards [hu ε hε] with k hk
  have ht : 0 < time k := by linarith [htime1 k]
  have hne : (noisyOutputValues (σ₀ k) (σ₁ k)
      (tau) mode (budget k)).Nonempty := by
    obtain ⟨P,hP⟩ := hdom k
    exact ⟨_,P,hP,rfl⟩
  have hbound : ∀ y ∈ noisyOutputValues (σ₀ k) (σ₁ k)
      (tau) mode (budget k), y ≤ (B+ε)*time k := by
    intro y hy
    obtain ⟨P,hP,rfl⟩ := hy
    exact (div_le_iff₀ ht).mp (hk P hP)
  refine ⟨hne,⟨(B+ε)*time k,hbound⟩,?_⟩
  apply (div_le_iff₀ ht).mpr
  exact csSup_le hne hbound

/-- Arbitrary real-time input paths, including diverging normalized input, fixed finite faithful
helper and
actual source noise, with no input-ratio hypothesis. No output boundedness,
profile continuity, optimizer, or all-times domain nonemptiness is assumed.
For possibly negative x(T), the actual NEW27 real empty-domain convention is
kept. On a physically nonnegative budget path this is the source profile upper. -/
theorem physical_profile_saturation_upper_real
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hcap : RateOutputCap tau c alpha beta)
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop,
      noisyProfile (sigma0 T) (sigma1 T) (tau) mode (x T)/T ≤
        ((1-c^2)*beta)+eps := by
  classical
  intro eps heps
  by_contra hn
  have hfrequent : ∃ᶠ T : ℝ in atTop,
      ((1-c^2)*beta)+eps <
        noisyProfile (sigma0 T) (sigma1 T) (tau) mode (x T)/T := by
    simpa only [Filter.not_eventually,not_le] using hn
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n:ℝ) ≤ T ∧
      ((1-c^2)*beta)+eps <
        noisyProfile (sigma0 T) (sigma1 T) (tau) mode (x T)/T :=
    frequently_atTop.mp hfrequent (max 1 (n:ℝ))
  choose time htimege hbad using hex
  have ht : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right 1 (n:ℝ)).trans (htimege n))
      tendsto_natCast_atTop_atTop
  have ht1 (n : ℕ) : 1 ≤ time n := (le_max_left 1 (n:ℝ)).trans (htimege n)
  have hdom (n : ℕ) :
      (admissiblePairs (tau) mode (x (time n))).Nonempty := by
    by_contra hne
    have hv : noisyOutputValues (sigma0 (time n)) (sigma1 (time n))
        (tau) mode (x (time n)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P,hP,_⟩
        exact (hne ⟨P,hP⟩).elim
      · intro hy
        exact hy.elim
    have hp : noisyProfile (sigma0 (time n)) (sigma1 (time n))
        (tau) mode (x (time n)) = 0 := by
      dsimp only [noisyProfile]
      rw [hv]
      simp
    have hb := hbad n
    rw [hp,zero_div] at hb
    have hnonneg : (0:ℝ) ≤ ((1-c^2)*beta)+eps := by
      have hb : 0<beta := ha.trans_le hab
      have ha0 : 0<1-c^2 := by nlinarith
      positivity
    exact (not_lt_of_ge hnonneg) hb
  have hu := physical_profile_saturation_upper tau htau htauTrace c alpha beta hc hc1 ha hab
    hcap mode time (x ∘ time) ht ht1
    hdom kappa K hkappa hK (sigma0 ∘ time) (sigma1 ∘ time)
    (ht.eventually hnoise) eps heps
  obtain ⟨n,hn⟩ := hu.exists
  exact (not_lt_of_ge hn.2.2) (hbad n)

/-- Extended-real limsup upper for the actual finite-time physical exact or
budget supremum, with a fixed finite helper and any real input path, including unbounded input/time.
The upper is derived from actual output extraction; no uniform finite-xi inference is used. -/
theorem physical_profile_saturation_limsup
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta : ℝ) (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hcap : RateOutputCap tau c alpha beta)
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (tau) mode (x T)/T:EReal)) atTop ≤ (((1-c^2)*beta):EReal) := by
  apply (limsup_le_iff').mpr
  intro y hy
  by_cases hytop : y=⊤
  · subst y
    exact Eventually.of_forall (fun _ => le_top)
  · lift y to ℝ using ⟨hytop,ne_bot_of_gt hy⟩
    have hy' : ((1-c^2)*beta) < y := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [physical_profile_saturation_upper_real tau htau htauTrace c alpha beta hc
      hc1 ha hab hcap mode sigma0 sigma1
      hkappa hK hnoise x (y-((1-c^2)*beta)) (sub_pos.mpr hy')] with T hT
    change (((noisyProfile (sigma0 T) (sigma1 T)
      (tau) mode (x T)/T:ℝ):EReal) ≤ (y:EReal))
    exact EReal.coe_le_coe_iff.mpr (by linarith)


end C149.FullInfiniteInputUpper
