/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41CappedOutputOrder
public import LeanPool.C149.C149.PhysicalHS
public import LeanPool.C149.C149.FiniteIndexTransport
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.Tuple.Sort

/-!
C149/C003-B native DRE41 physical output log bridge.
This proves the fixed-constant Loewner-to-log step and its literal physical
specialization. It does not assert the capped-model inverse-dual layer formula,
a physical trace limit, exact-input calibration, or Theorem 41.2. No proof
holes or new axioms are used.
-/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker Topology

namespace C149.DRE41.PhysicalOutputLog

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Uniform logarithmic error under a fixed two-sided Loewner comparison.
Neither the model nor the physical output is assumed to commute with the other. -/
theorem log_error_of_order {B N : Matrix I I ℂ} (hB : B.PosDef)
    {L U : ℝ} (hL : 0 < L) (hU : 0 < U)
    (hlo : L • B ≤ N) (hhi : N ≤ U • B) :
    ‖CFC.log N - CFC.log B‖ ≤ |Real.log L| + |Real.log U| := by
  have hN : IsStrictlyPositive N := (hB.smul hL).isStrictlyPositive.of_le hlo
  have hl := CFC.log_le_log hlo (hB.smul hL).isStrictlyPositive
  have hu := CFC.log_le_log hhi hN
  rw [CFC.log_smul' B hL hB.isStrictlyPositive,
    Algebra.algebraMap_eq_smul_one] at hl
  rw [CFC.log_smul' B hU hB.isStrictlyPositive,
    Algebra.algebraMap_eq_smul_one] at hu
  have hlow : Real.log L • (1 : Matrix I I ℂ) ≤ CFC.log N - CFC.log B :=
    (le_sub_iff_add_le).2 (by simpa only [add_comm] using hl)
  have hhigh : CFC.log N - CFC.log B ≤ Real.log U • (1 : Matrix I I ℂ) :=
    (sub_le_iff_le_add).2 (by simpa only [add_comm] using hu)
  have hsa : IsSelfAdjoint (CFC.log N - CFC.log B) :=
    (IsSelfAdjoint.cfc (f := Real.log) (a := N)).sub
      (IsSelfAdjoint.cfc (f := Real.log) (a := B))
  have hnorm := IsSelfAdjoint.norm_le_max_of_le_of_le hlow hhigh hsa
  have hlNorm : ‖Real.log L • (1 : Matrix I I ℂ)‖ = |Real.log L| := by simp
  have huNorm : ‖Real.log U • (1 : Matrix I I ℂ)‖ = |Real.log U| := by simp
  rw [hlNorm, huNorm] at hnorm
  exact hnorm.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

/-- A fixed-constant Loewner comparison makes the two normalized logarithms
asymptotically equal. This is a norm statement, hence does not require a
commuting comparison state. -/
theorem normalized_log_difference_tendsto_zero
    (B N : ℝ → Matrix I I ℂ)
    (hB : ∀ᶠ T : ℝ in atTop, (B T).PosDef)
    {L U : ℝ} (hL : 0 < L) (hU : 0 < U)
    (horder : ∀ᶠ T : ℝ in atTop, L • B T ≤ N T ∧ N T ≤ U • B T) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) •
      (CFC.log (N T)-CFC.log (B T))) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hb : ∀ᶠ T : ℝ in atTop,
      ‖(-(T⁻¹)) • (CFC.log (N T)-CFC.log (B T))‖ ≤
        (|Real.log L|+|Real.log U|)/T := by
    filter_upwards [hB, horder, eventually_gt_atTop (0 : ℝ)] with T hp ho hT
    have hh := log_error_of_order hp hL hU ho.1 ho.2
    have hs := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hT.le)
    simpa only [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_pos hT, div_eq_mul_inv, mul_comm] using hs
  have hc : Tendsto (fun T : ℝ => (|Real.log L|+|Real.log U|)/T)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul
        (|Real.log L|+|Real.log U|)
  simpa only [sub_zero] using
    squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) hb hc

/-- Once a capped model's fixed inverse-dual logarithmic limit is known, the
same limit holds for any physical family uniformly comparable to that model.
The model-side spectral/layer identification is a separate hypothesis here. -/
theorem normalized_log_transfer
    (B N : ℝ → Matrix I I ℂ) (K : Matrix I I ℂ)
    (hB : ∀ᶠ T : ℝ in atTop, (B T).PosDef)
    {L U : ℝ} (hL : 0 < L) (hU : 0 < U)
    (horder : ∀ᶠ T : ℝ in atTop, L • B T ≤ N T ∧ N T ≤ U • B T)
    (hmodel : Tendsto (fun T : ℝ => (-(T⁻¹)) • CFC.log (B T))
      atTop (𝓝 K)) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) • CFC.log (N T))
      atTop (𝓝 K) := by
  have hd := normalized_log_difference_tendsto_zero B N hB hL hU horder
  have hsum := hmodel.add hd
  have hsum' : Tendsto (fun T : ℝ =>
      (-(T⁻¹)) • CFC.log (B T) +
        (-(T⁻¹)) • (CFC.log (N T)-CFC.log (B T))) atTop (𝓝 K) := by
    simpa only [add_zero] using hsum
  convert hsum' using 1
  funext T
  module

omit [Nonempty I] in
/-- Continuous trace pairing turns operator-norm log convergence and
comparison-state convergence into the physical cross-entropy coefficient.
The source-specific preparation and `Y_G(C)` identifications remain separate. -/
theorem trace_pairing_tendsto
    (N R : ℝ → Matrix I I ℂ) (R₀ K : Matrix I I ℂ)
    (hR : Tendsto R atTop (𝓝 R₀))
    (hlog : Tendsto (fun T : ℝ => (-(T⁻¹)) • CFC.log (N T))
      atTop (𝓝 K)) :
    Tendsto (fun T : ℝ => (trace
      (R T * ((-(T⁻¹)) • CFC.log (N T)))).re)
      atTop (𝓝 (trace (R₀*K)).re) := by
  exact ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto (R₀*K)).comp
    (hR.mul hlog)

variable {H J₀ J₁ : Type*} [Fintype H] [DecidableEq H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

private def labelCoordinateEquiv : (H ⊕ H) ≃ Fin 2 × H where
  toFun := C149.DRE41.NoisyOutputOrder.coordinate
  invFun p := if p.1=0 then Sum.inl p.2 else Sum.inr p.2
  left_inv i := by cases i <;> simp [C149.DRE41.NoisyOutputOrder.coordinate]
  right_inv p := by
    rcases p with ⟨i,x⟩
    fin_cases i <;> simp [C149.DRE41.NoisyOutputOrder.coordinate]

/-- The source qubit frame remains invertible after lifting to every finite
helper, including zero dimension. -/
theorem lifted_frame_isUnit (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V) :
    IsUnit (C149.DRE41.NoisyOutputOrder.frame (H:=H) V) := by
  have hI : IsUnit (1 : Matrix H H ℂ) := isUnit_one
  have hK : IsUnit (V ⊗ₖ (1 : Matrix H H ℂ)) := hV.kronecker hI
  have he : (labelCoordinateEquiv : (H ⊕ H) → Fin 2 × H) =
      C149.DRE41.NoisyOutputOrder.coordinate := rfl
  simpa only [C149.DRE41.NoisyOutputOrder.frame,
    C149.DRE41.NoisyOutputOrder.lift, he] using
    (Matrix.isUnit_submatrix_equiv labelCoordinateEquiv labelCoordinateEquiv).2 hK

/-- The exact crossed-capped output model is faithful. This supplies the
strict-positivity premise for taking its operator logarithm; it does not
assume any preparation shape or a bound on the uncapped raw rates. -/
theorem cappedOutputModel_posDef (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β T : ℝ) :
    (C149.DRE41.NoisyOutputOrder.cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T).PosDef := by
  have h₀ := C149.DRE41.InputLog.diagonalModel_posDef U₀ hU₀
    (fun j => Real.exp (-T*min (γ₀ j) β)) (fun j => Real.exp_pos _)
  have h₁ := C149.DRE41.InputLog.diagonalModel_posDef U₁ hU₁
    (fun j => Real.exp (-T*min (γ₁ j) α)) (fun j => Real.exp_pos _)
  have hblock : (C149.DRE41.PhysicalWitness.blockState
      (C149.DRE41.InputSandwich.diagonalModel U₀
        (Matrix.diagonal fun j => (Real.exp (-T*min (γ₀ j) β) : ℂ)))
      (C149.DRE41.InputSandwich.diagonalModel U₁
        (Matrix.diagonal fun j => (Real.exp (-T*min (γ₁ j) α) : ℂ)))).PosDef := by
    simpa only [C149.DRE41.PhysicalWitness.blockState,
      C149.PhysicalHS.reference] using C149.PhysicalHS.reference_posDef h₀ h₁
  exact (lifted_frame_isUnit V hV).posDef_star_right_conjugate_iff.mpr hblock

/-- The actual source (41.10) noisy output and its fixed crossed-capped model
have a uniformly bounded operator-log difference. This is the physical
specialization of (41.7), not an assumed logarithmic approximation. -/
theorem physical_capped_log_error_eventually [Nonempty H]
    {V : Matrix (Fin 2) (Fin 2) ℂ} {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K m M : ℝ}
    (hV : IsUnit V) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β)
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hnoise : ∀ᶠ T : ℝ in atTop,
      (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
      trace (σ₀ T) = 1 ∧ trace (σ₁ T) = 1 ∧
      (κ * Real.exp (-T * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
      (κ * Real.exp (-T * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
      ‖σ₀ T - C149.DRE41.NoisyOutputOrder.purePreparation V 0‖ ≤
        K * Real.exp (-T * α) ∧
      ‖σ₁ T - C149.DRE41.NoisyOutputOrder.purePreparation V 1‖ ≤
        K * Real.exp (-T * β)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ᶠ T : ℝ in atTop,
        let A₀ := C149.DRE41.NoisyOutputOrder.actualReference₀
          S U₀ U₁ γ₀ γ₁ T
        let A₁ := τ-A₀
        let B := C149.DRE41.NoisyOutputOrder.cappedOutputModel
          V U₀ U₁ γ₀ γ₁ α β T
        ‖CFC.log (C149.DRE41.NoisyOutputOrder.preparedOutput
            (σ₀ T) (σ₁ T) A₀ A₁)-CFC.log B‖ ≤
          |Real.log L|+|Real.log U| := by
  let : Nonempty (H ⊕ H) := ⟨Sum.inl Classical.ofNonempty⟩
  obtain ⟨L,hL,U,hU,horder⟩ :=
    C149.DRE41.NoisyOutputOrder.physical_capped_eventually γ₀ γ₁ hγ₀ hγ₁
      σ₀ σ₁ hV hα hβ hαβ hκ hK hm hM hS hSS hτ hU₀ hU₁ hcompat
      hfloor hceil hnoise
  refine ⟨L,hL,U,hU,?_⟩
  filter_upwards [horder] with T hT
  exact log_error_of_order
    (cappedOutputModel_posDef V hV U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β T)
    hL hU hT.1 hT.2

/-- The source's literal noisy physical output and crossed-capped model have
the same normalized operator logarithm to first order. The model limit itself
is a separate fixed-spectrum theorem, not an extra premise here. -/
theorem physical_capped_normalized_log_difference [Nonempty H]
    {V : Matrix (Fin 2) (Fin 2) ℂ} {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K m M : ℝ}
    (hV : IsUnit V) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β)
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hnoise : ∀ᶠ T : ℝ in atTop,
      (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
      trace (σ₀ T) = 1 ∧ trace (σ₁ T) = 1 ∧
      (κ * Real.exp (-T * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
      (κ * Real.exp (-T * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
      ‖σ₀ T - C149.DRE41.NoisyOutputOrder.purePreparation V 0‖ ≤
        K * Real.exp (-T * α) ∧
      ‖σ₁ T - C149.DRE41.NoisyOutputOrder.purePreparation V 1‖ ≤
        K * Real.exp (-T * β)) :
    Tendsto (fun T : ℝ =>
      let A₀ := C149.DRE41.NoisyOutputOrder.actualReference₀
        S U₀ U₁ γ₀ γ₁ T
      let A₁ := τ-A₀
      let B := C149.DRE41.NoisyOutputOrder.cappedOutputModel
        V U₀ U₁ γ₀ γ₁ α β T
      (-(T⁻¹)) • (CFC.log (C149.DRE41.NoisyOutputOrder.preparedOutput
        (σ₀ T) (σ₁ T) A₀ A₁)-CFC.log B)) atTop (𝓝 0) := by
  let : Nonempty (H ⊕ H) := ⟨Sum.inl Classical.ofNonempty⟩
  obtain ⟨L,hL,U,hU,horder⟩ :=
    C149.DRE41.NoisyOutputOrder.physical_capped_eventually γ₀ γ₁ hγ₀ hγ₁
      σ₀ σ₁ hV hα hβ hαβ hκ hK hm hM hS hSS hτ hU₀ hU₁ hcompat
      hfloor hceil hnoise
  have hB : ∀ᶠ T : ℝ in atTop,
      (C149.DRE41.NoisyOutputOrder.cappedOutputModel
        V U₀ U₁ γ₀ γ₁ α β T).PosDef :=
    Eventually.of_forall fun T =>
      cappedOutputModel_posDef V hV U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β T
  exact normalized_log_difference_tendsto_zero
    (fun T => C149.DRE41.NoisyOutputOrder.cappedOutputModel
      V U₀ U₁ γ₀ γ₁ α β T)
    (fun T =>
      let A₀ := C149.DRE41.NoisyOutputOrder.actualReference₀ S U₀ U₁ γ₀ γ₁ T
      C149.DRE41.NoisyOutputOrder.preparedOutput (σ₀ T) (σ₁ T) A₀ (τ-A₀))
    hB hL hU horder

variable {a b : Type*} [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- Finite-index reindexing commutes with real continuous functional calculus.
This is the concrete transport needed to use the accepted `Fin(n+1)` output
log theorem on the actual `H ⊕ H` physical model. -/
theorem cfc_reindex (e : a ≃ b) (f : ℝ → ℝ)
    {A : Matrix a a ℂ} (hA : A.IsHermitian) :
    cfc f (Matrix.reindex e e A) = Matrix.reindex e e (cfc f A) := by
  let φ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hc : Continuous φ :=
    φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs : IsSelfAdjoint (φ A) := by
    change star (φ A) = φ A
    rw [← map_star, hA.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc φ f A (A.finite_real_spectrum.continuousOn f)
    hc hA.isSelfAdjoint hs).symm

/-- Sort the *fixed* finite exponent list in descending order before using
the inverse-dual ordered-flag theorem. Ties and zero rates are retained. -/
theorem antitone_sorted_rates {n : ℕ} (ρ : Fin (n + 1) → ℝ) :
    Antitone (ρ ∘ Tuple.sort (fun i => -ρ i)) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun i => -ρ i) hij
  dsimp [Function.comp] at h ⊢
  linarith

end C149.DRE41.PhysicalOutputLog
