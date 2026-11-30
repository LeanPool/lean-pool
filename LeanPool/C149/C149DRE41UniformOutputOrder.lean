/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41FixedOutputUmegaki
public import LeanPool.C149.C149DRE41ExactInputCalibration

/-! C149/C003-B DRE41 uniform physical/capped-output order prerequisite.
The constants are selected before arbitrary raw rates. The time threshold may
depend on the fixed positive rates and source noise family. No entropy/profile
or moving-scale limit is asserted; channel noise remains evaluated at T.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker Topology

namespace C149.DRE41.UniformOutputOrder
open C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness C149.DRE41.InputLog
open C149.DRE41.NoisyOutputOrder C149.DRE41.FixedOutputUmegaki
open C149.DRE41.ExactInputCalibration
variable {H J J₁ : Type*} [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁]

/-- Exact accepted finite-time argument, with both rate functions universally
quantified AFTER the positive constants. No raw-rate cap is assumed. -/
theorem physical_capped_uniform_rates {V : Matrix (Fin 2) (Fin 2) ℂ}
    {S τ : Matrix H H ℂ} {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    {α β κ K m M : ℝ}
    (hV : IsUnit V) (hα : 0 < α) (hβ : 0 < β) (_hαβ : α ≤ β)
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ)
      (T : ℝ) (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ),
      0 ≤ T →
      (∀ j, 0 ≤ Real.exp (-T*γ₀ j) ∧ Real.exp (-T*γ₀ j) ≤ min 1 (m/2)) →
      (∀ j, 0 ≤ Real.exp (-T*γ₁ j) ∧ Real.exp (-T*γ₁ j) ≤ min 1 (m/2)) →
      Real.exp (-T*α) ≤ 1/2 → Real.exp (-T*β) ≤ 1/2 →
      σ₀.PosSemidef → σ₁.PosSemidef → trace σ₀=1 → trace σ₁=1 →
      (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ →
      (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ →
      ‖σ₀-purePreparation V 0‖ ≤ K*Real.exp (-T*α) →
      ‖σ₁-purePreparation V 1‖ ≤ K*Real.exp (-T*β) →
      let A₀ := S*referenceEffect (S*U₀) (S*U₁)
        (fun j => Real.exp (-T*γ₀ j)) (fun j => Real.exp (-T*γ₁ j))*S
      let A₁ := τ-A₀
      let B := frame V*blockState
        (diagonalModel U₀ (Matrix.diagonal fun j => (Real.exp (-T*min (γ₀ j) β) : ℂ)))
        (diagonalModel U₁ (Matrix.diagonal fun j => (Real.exp (-T*min (γ₁ j) α) : ℂ)))*
          (frame V)ᴴ
      L • B ≤ preparedOutput σ₀ σ₁ A₀ A₁ ∧ preparedOutput σ₀ σ₁ A₀ A₁ ≤ U • B := by
  obtain ⟨L₀, hL₀, U₀', hU₀', hcross⟩ :=
    uniform_crossedFloor hV hκ hK hm hM hfloor hceil
  have hconst := constants_pos hm hM.le
  let l := min (lowerConstant m M) 1
  let u := 2*max (upperConstant m M) 1
  have hl : 0 < l := lt_min hconst.1 (by norm_num)
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨L₀*l, mul_pos hL₀ hl, U₀'*u, mul_pos hU₀' hu, ?_⟩
  intro γ₀ γ₁ T σ₀ σ₁ hT hd₀ hd₁ hαsmall hβsmall hσ₀ hσ₁ ht₀ ht₁ hf₀ hf₁ hn₀ hn₁
  let d₀ := fun j => Real.exp (-T*γ₀ j)
  let d₁ := fun j => Real.exp (-T*γ₁ j)
  let A₀ := S*referenceEffect (S*U₀) (S*U₁) d₀ d₁*S
  let A₁ := τ-A₀
  have hc' : U₁ᴴ*τ*U₀=0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  have h₀ := physicalReference_model_sandwich hm hM.le hS hSS hτ hU₀ hU₁
    hcompat hfloor hceil (fun j => ⟨(hd₀ j).1, (hd₀ j).2.trans (min_le_left _ _)⟩)
      (fun j => ⟨(hd₁ j).1, (hd₁ j).2.trans (min_le_right _ _)⟩)
  have h₁' := physicalReference_model_sandwich hm hM.le hS hSS hτ hU₁ hU₀
    hc' hfloor hceil (fun j => ⟨(hd₁ j).1, (hd₁ j).2.trans (min_le_left _ _)⟩)
      (fun j => ⟨(hd₀ j).1, (hd₀ j).2.trans (min_le_right _ _)⟩)
  have hswap : A₁ = S*referenceEffect (S*U₁) (S*U₀) d₁ d₀*S :=
    physicalReference_swap hS hSS hτ hU₀ hU₁ d₀ d₁
  have h₁ : lowerConstant m M • diagonalModel U₁ (Matrix.diagonal fun j => (d₁ j : ℂ)) ≤ A₁ ∧
      A₁ ≤ upperConstant m M • diagonalModel U₁ (Matrix.diagonal fun j => (d₁ j : ℂ)) := by
    rw [hswap]; exact h₁'
  have hA₀ : A₀.PosSemidef := ((diagonalModel_posDef U₀ hU₀ d₀
    (fun j => Real.exp_pos _)).posSemidef.smul hconst.1.le).nonneg.trans h₀.1 |>.posSemidef
  have hA₁ : A₁.PosSemidef := ((diagonalModel_posDef U₁ hU₁ d₁
    (fun j => Real.exp_pos _)).posSemidef.smul hconst.1.le).nonneg.trans h₁.1 |>.posSemidef
  have hmarg : A₀+A₁=τ := by dsimp [A₁]; abel
  have hC := hcross A₀ A₁ σ₀ σ₁ (Real.exp (-T*α)) (Real.exp (-T*β))
    hA₀ hA₁ hmarg hσ₀ hσ₁ (Real.exp_pos _).le (Real.exp_pos _).le
    hαsmall hβsmall hf₀ hf₁ hn₀ hn₁
  have hcap₀ := witness_floor_cap hU₀ γ₀ hT hβ.le hconst.1 hconst.2 h₀.1 h₀.2
  have hcap₁ := witness_floor_cap hU₁ γ₁ hT hα.le hconst.1 hconst.2 h₁.1 h₁.2
  have hloB := block_mono hcap₀.1 hcap₁.1
  have hhiB := block_mono hcap₀.2 hcap₁.2
  rw [block_smul] at hloB hhiB
  have hlo := matrix_congruence_mono hloB (frame V)
  have hhi := matrix_congruence_mono hhiB (frame V)
  simp only [Matrix.mul_smul, Matrix.smul_mul] at hlo hhi
  constructor
  · simpa only [smul_smul] using (real_scale_mono hL₀.le hlo).trans hC.1
  · simpa only [smul_smul] using hC.2.trans (real_scale_mono hU₀'.le hhi)


/-- For fixed witness spectral bounds, the order constants are independent of
all raw rates and of the admissible preparation family. One eventual threshold
then controls every h in [1/2,3/2] for each fixed positive rate pair. -/
theorem physicalOutput_scaled_capped_eventually
    {S τ : Matrix H H ℂ} {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) {α β κ K m M : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ),
      (∀ j, 0 < γ₀ j) → (∀ j, 0 < γ₁ j) →
      ∀ (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      SourceNoise c α β κ K σ₀ σ₁ →
      ∀ᶠ T : ℝ in atTop, ∀ h ∈ Set.Icc (1/2 : ℝ) (3/2),
        let B := cappedOutputModel (canonicalQubitFrame c) U₀ U₁
          (scaledRates h γ₀) (scaledRates h γ₁) α β T
        let N := physicalOutput S τ U₀ U₁
          (scaledRates h γ₀) (scaledRates h γ₁) σ₀ σ₁ T
        L • B ≤ N ∧ N ≤ U • B := by
  obtain ⟨L,hL,U,hU,hpoint⟩ := physical_capped_uniform_rates
    (canonicalQubitFrame_isUnit hc hc1) hα (hα.trans_le hαβ) hαβ hκ hK
    hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil
  refine ⟨L,hL,U,hU,?_⟩
  intro γ₀ γ₁ hγ₀ hγ₁ σ₀ σ₁ hnoise
  have hsmall : 0 < min 1 (m/2) := lt_min (by norm_num) (by positivity)
  have hd₀ := exp_small_uniform γ₀ hγ₀ hsmall
  have hd₁ := exp_small_uniform γ₁ hγ₁ hsmall
  have ha := eventually_exponential_small (fun _ : Unit => α) (fun _ => hα)
    (show (0 : ℝ) < 1/2 by norm_num)
  have hb := eventually_exponential_small (fun _ : Unit => β)
    (fun _ => hα.trans_le hαβ) (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ),hd₀,hd₁,ha,hb,hnoise]
    with T hT hd₀ hd₁ ha hb hn h hh
  exact hpoint (scaledRates h γ₀) (scaledRates h γ₁) T (σ₀ T) (σ₁ T) hT
    (fun j => ⟨(Real.exp_pos _).le,hd₀ h hh j⟩)
    (fun j => ⟨(Real.exp_pos _).le,hd₁ h hh j⟩) (ha ()) (hb ())
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1
    hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2

/-- Source-facing physical witness version: the spectral lower/upper bounds and
square-root witness identities are derived from tau, without added hypotheses.
Active column types may be empty; only the physical helper type is nonempty. -/
theorem source_physicalOutput_scaled_capped_eventually
    {τ : Matrix H H ℂ} {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) {α β κ K : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hκ : 0 < κ) (hK : 0 < K)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ),
      (∀ j, 0 < γ₀ j) → (∀ j, 0 < γ₁ j) →
      ∀ (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      SourceNoise c α β κ K σ₀ σ₁ →
      ∀ᶠ T : ℝ in atTop, ∀ h ∈ Set.Icc (1/2 : ℝ) (3/2),
        let B := cappedOutputModel (canonicalQubitFrame c) U₀ U₁
          (scaledRates h γ₀) (scaledRates h γ₁) α β T
        let N := physicalOutput (CFC.sqrt τ) τ U₀ U₁
          (scaledRates h γ₀) (scaledRates h γ₁) σ₀ σ₁ T
        L • B ≤ N ∧ N ≤ U • B := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds hτ
  have hS : (CFC.sqrt τ).IsHermitian := (CFC.sqrt_nonneg τ).posSemidef.isHermitian
  have hSS : CFC.sqrt τ * CFC.sqrt τ = τ := by
    simpa only [pow_two] using CFC.sq_sqrt τ hτ.posSemidef.nonneg
  exact physicalOutput_scaled_capped_eventually c hc hc1 hα hαβ hκ hK
    hm (hm.trans_le hmM) hS hSS hτ hU₀ hU₁ hcompat hfloor hceil

end C149.DRE41.UniformOutputOrder
