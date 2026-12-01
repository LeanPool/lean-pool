/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41TwoLabelFixedModel
public import LeanPool.C149.C149DRE41OutputLog
public import LeanPool.C149.OutputLogTransfer

/-! C149/C003-B DRE41: fixed sorting and the literal two-label crossed-capped
model's normalized CFC-log limit. This is an operator-log model theorem;
it does not identify native Y or a physical Umegaki coefficient. -/

@[expose] public section


noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.SortedOutputLog
open C149.DRE41.OutputLog C149.DRE41.PhysicalOutputLog
open C149.DRE41.TwoLabelFixedModel C149.DRE41.NoisyOutputOrder
open C149.DRE41.InputLog C003B.QuantumEntropy

variable {K L : Type*} [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] {n : ℕ}

/-- Transport a full spectral unitary by one fixed finite-index equivalence. -/
def reindexUnitary (e : K ≃ L) (E : unitary (Matrix K K ℂ)) :
    unitary (Matrix L L ℂ) :=
  let φ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  ⟨φ (E : Matrix K K ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change star (φ (E : Matrix K K ℂ)) * φ (E : Matrix K K ℂ) = 1
      rw [← map_star, ← map_mul, coe_star_mul_self, map_one]
    · change φ (E : Matrix K K ℂ) * star (φ (E : Matrix K K ℂ)) = 1
      rw [← map_star, ← map_mul]
      have hu : (E : Matrix K K ℂ) * star (E : Matrix K K ℂ) = 1 :=
        coe_mul_star_self E
      rw [hu, map_one]⟩

@[simp] lemma reindexUnitary_coe (e : K ≃ L) (E : unitary (Matrix K K ℂ)) :
    (reindexUnitary e E : Matrix L L ℂ) = Matrix.reindex e e (E : Matrix K K ℂ) := rfl

/-- The entire sorting equivalence is fixed before the asymptotic parameter. -/
def sortedIndexEquiv (e₀ : K ≃ Fin (n + 1)) (ρ : K → ℝ) : K ≃ Fin (n+1) :=
  e₀.trans (Tuple.sort (fun i => -(ρ (e₀.symm i)))).symm

/-- The rates in the fixed order determined by the sorting equivalence. -/
def sortedRates (e₀ : K ≃ Fin (n + 1)) (ρ : K → ℝ) : Fin (n+1) → ℝ :=
  ρ ∘ (sortedIndexEquiv e₀ ρ).symm

omit [Fintype K] [DecidableEq K] in
lemma sortedRates_antitone (e₀ : K ≃ Fin (n + 1)) (ρ : K → ℝ) :
    Antitone (sortedRates e₀ ρ) := by
  exact antitone_sorted_rates (ρ ∘ e₀.symm)

/-- Reindex the complete congruence, not a time-dependent eigenbasis. -/
lemma spectralModel_reindex (e : K ≃ L) (E : unitary (Matrix K K ℂ))
    (V : Matrix K K ℂ) (ρ : K → ℝ) (T : ℝ) :
    Matrix.reindex e e (V * spectralState E (fun i => Real.exp (-T*ρ i)) * Vᴴ) =
      Matrix.reindex e e V * (reindexUnitary e E : Matrix L L ℂ) *
        Matrix.diagonal (fun i => (Real.exp (-T*ρ (e.symm i)) : ℂ)) *
        (reindexUnitary e E : Matrix L L ℂ)ᴴ * (Matrix.reindex e e V)ᴴ := by
  let φ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hd : φ (realDiagonal (fun i => Real.exp (-T*ρ i))) =
      Matrix.diagonal (fun i => (Real.exp (-T*ρ (e.symm i)) : ℂ)) := by
    ext i j
    simp [φ, realDiagonal, Matrix.reindex_apply, Matrix.diagonal_apply,
      e.symm.injective.eq_iff]
  change φ (V * spectralState E (fun i => Real.exp (-T*ρ i)) * star V) = _
  unfold spectralState
  rw [conjStarAlgAut_apply, map_mul, map_mul, map_mul, map_mul, map_star, map_star, hd]
  simp only [reindexUnitary_coe, φ, C149.FiniteIndexTransport.reindexStarAlgEquiv_apply,
    star_eq_conjTranspose, Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] in
lemma reindex_order (e : K ≃ L) {A B : Matrix K K ℂ} (h : A ≤ B) :
    Matrix.reindex e e A ≤ Matrix.reindex e e B := by
  exact Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix e.symm)

omit [Fintype K] [Fintype L] in
lemma reindex_real_smul_one (e : K ≃ L) (r : ℝ) :
    Matrix.reindex e e (r • (1 : Matrix K K ℂ)) = r • (1 : Matrix L L ℂ) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

omit [DecidableEq K] [DecidableEq L] in
lemma reindex_gram (e : K ≃ L) (V : Matrix K K ℂ) :
    Matrix.reindex e e (Vᴴ*V) = (Matrix.reindex e e V)ᴴ * Matrix.reindex e e V := by
  classical
  let φ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  change φ (star V * V) = star (φ V) * φ V
  rw [map_mul, map_star]

/-- Pull a finite fixed inverse-dual layer operator back to the original
coordinates. The sorting equivalence, rates and full frame are independent of T. -/
def fixedLayerOperator (e₀ : K ≃ Fin (n + 1)) (ρ : K → ℝ)
    (E : unitary (Matrix K K ℂ)) (V : Matrix K K ℂ) : Matrix K K ℂ :=
  let e := sortedIndexEquiv e₀ ρ
  Matrix.reindex e.symm e.symm
    (rateLayerOperator (sortedRates e₀ ρ) (reindexUnitary e E) (Matrix.reindex e e V))

/-- Any fixed full spectral model has the accepted finite layer limit after
one time-independent sorting. Ties and zero rates need no separation. -/
theorem fixed_spectral_normalized_log_tendsto
    (e₀ : K ≃ Fin (n + 1)) (ρ : K → ℝ)
    (E : unitary (Matrix K K ℂ)) (V : Matrix K K ℂ) (hV : IsUnit V)
    (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hlo : m • (1 : Matrix K K ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix K K ℂ)) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) •
      CFC.log (V * spectralState E (fun i => Real.exp (-T*ρ i)) * Vᴴ))
      atTop (𝓝 (fixedLayerOperator e₀ ρ E V)) := by
  let e := sortedIndexEquiv e₀ ρ
  let W := Matrix.reindex e e V
  let F := reindexUnitary e E
  have hW : IsUnit W := hV.map (Matrix.reindexAlgEquiv ℂ ℂ e)
  have hlow : m • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) ≤ Wᴴ*W := by
    simpa only [reindex_real_smul_one, reindex_gram] using reindex_order e hlo
  have hhigh : Wᴴ*W ≤ M • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
    simpa only [reindex_real_smul_one, reindex_gram] using reindex_order e hhi
  have hlim := fixed_exponent_normalized_log_tendsto (sortedRates e₀ ρ)
    (sortedRates_antitone e₀ ρ) F W hW m M hm hM hlow hhigh
  have hc : Continuous (Matrix.reindex e.symm e.symm :
      Matrix (Fin (n+1)) (Fin (n+1)) ℂ → Matrix K K ℂ) :=
    continuous_id.matrix_submatrix e e
  have hback := (hc.tendsto _).comp hlim
  convert hback using 1
  · funext T
    have hA : (V * spectralState E (fun i => Real.exp (-T*ρ i)) * Vᴴ).IsHermitian :=
      isHermitian_mul_mul_conjTranspose V (by
        unfold spectralState
        rw [conjStarAlgAut_apply]
        exact isHermitian_mul_mul_conjTranspose (E : Matrix K K ℂ)
          (realDiagonal_isHermitian _))
    have heq : Matrix.reindex e e
        (V * spectralState E (fun i => Real.exp (-T*ρ i)) * Vᴴ) =
        exponentialModel (sortedRates e₀ ρ) F W T := by
      simpa only [exponentialModel, sortedRates, Function.comp_apply] using
        spectralModel_reindex e E V ρ T
    dsimp only [Function.comp_apply]
    rw [← heq]
    simp only [CFC.log, cfc_reindex e Real.log hA]
    ext i j
    simp [Matrix.reindex_apply]
  · rfl

variable {H J₀ J₁ : Type*}
variable [Fintype H] [DecidableEq H]
variable [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

omit [Fintype H] [DecidableEq H] in
/-- Full generator spectrum, with the ordinary complementary zero modes. -/
theorem cappedGeneratorHermitian (U : Matrix H J₀ ℂ) (γ : J₀ → ℝ) (b : ℝ) :
    (rawExponent U (fun j => min (γ j) b)).IsHermitian :=
  isHermitian_mul_mul_conjTranspose U (realDiagonal_isHermitian _)

/-- The two capped label spectra, including their complementary zero modes. -/
def cappedFullRates (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β : ℝ) : H ⊕ H → ℝ :=
  Sum.elim (cappedGeneratorHermitian U₀ γ₀ β).eigenvalues
    (cappedGeneratorHermitian U₁ γ₁ α).eigenvalues

/-- The block eigenbasis for the two capped label generators. -/
def cappedFullBasis (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β : ℝ) :
    unitary (Matrix (H ⊕ H) (H ⊕ H) ℂ) :=
  blockUnitary (cappedGeneratorHermitian U₀ γ₀ β).eigenvectorUnitary
    (cappedGeneratorHermitian U₁ γ₁ α).eigenvectorUnitary

/-- Literal native CQ frame Gram bounds, derived from 0<c<1. -/
theorem native_frame_gram_bounds (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    let V := C149.PhysicalHS.cqVectors (k:=H) c
    IsUnit V ∧ (1-c) • (1 : Matrix (H ⊕ H) (H ⊕ H) ℂ) ≤ Vᴴ*V ∧
      Vᴴ*V ≤ (1+c) • (1 : Matrix (H ⊕ H) (H ⊕ H) ℂ) := by
  dsimp only
  refine ⟨C149.PhysicalHS.cqVectors_isUnit hc.le hc1, ?_, ?_⟩
  · rw [C149.PhysicalHS.cqVectors_gram hc.le hc1]
    have hp := (C149.PhysicalHS.one_add_flip_posSemidef (k:=H)).smul hc.le
    apply Matrix.le_iff.mpr
    convert hp using 1
    simp only [C149.PhysicalHS.cqGram, smul_add, sub_smul, one_smul]
    module_nf
  · rw [C149.PhysicalHS.cqVectors_gram hc.le hc1]
    have hp := (C149.PhysicalHS.one_sub_flip_posSemidef (k:=H)).smul hc.le
    apply Matrix.le_iff.mpr
    convert hp using 1
    simp only [C149.PhysicalHS.cqGram, smul_sub, add_smul, one_smul]
    module_nf

/-- One fixed ordinary finite enumeration, valid for every positive helper
support dimension, including one. Active frame dimensions may be zero. -/
def fullCoordinateEquiv [Nonempty H] :
    (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    have hp : 0 < Fintype.card (H ⊕ H) := Fintype.card_pos_iff.mpr inferInstance
    omega)

/-- The finite sorted inverse-dual layer operator for the literal two-label
crossed-capped model, in the native output coordinates. -/
def cappedLayerOperator [Nonempty H] (c : ℝ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β : ℝ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  fixedLayerOperator fullCoordinateEquiv
    (cappedFullRates U₀ U₁ γ₀ γ₁ α β)
    (cappedFullBasis U₀ U₁ γ₀ γ₁ α β)
    (C149.PhysicalHS.cqVectors c)

/-- Literal two-label crossed-capped output CFC logarithm converges to its
finite, time-independent sorted inverse-dual rate-layer operator. There is no
Gram-bound premise: both bounds follow from the native overlap 0<c<1.
No distinct-rate, nonempty-active-frame, alpha<beta, real-frame or commuting
preparation premise is used. The statement even allows zero caps. -/
theorem cappedOutputModel_normalized_log_tendsto [Nonempty H]
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β : ℝ) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) • CFC.log
      (cappedOutputModel (canonicalQubitFrame c) U₀ U₁ γ₀ γ₁ α β T))
      atTop (𝓝 (cappedLayerOperator c U₀ U₁ γ₀ γ₁ α β)) := by
  obtain ⟨hV,hlo,hhi⟩ := native_frame_gram_bounds (H:=H) c hc hc1
  have hlim := fixed_spectral_normalized_log_tendsto fullCoordinateEquiv
    (cappedFullRates U₀ U₁ γ₀ γ₁ α β)
    (cappedFullBasis U₀ U₁ γ₀ γ₁ α β)
    (C149.PhysicalHS.cqVectors c) hV (1-c) (1+c) (by linarith) (by linarith) hlo hhi
  have heq (T : ℝ) :
      cappedOutputModel (canonicalQubitFrame c) U₀ U₁ γ₀ γ₁ α β T =
        C149.PhysicalHS.cqVectors c *
          spectralState (cappedFullBasis U₀ U₁ γ₀ γ₁ α β)
            (fun i => Real.exp (-T*cappedFullRates U₀ U₁ γ₀ γ₁ α β i)) *
          (C149.PhysicalHS.cqVectors c)ᴴ := by
    simpa only [canonical_frame_eq, cappedFullBasis, cappedFullRates] using
      cappedOutputModel_fixed_spectral (canonicalQubitFrame c) U₀ U₁ hU₀ hU₁
        γ₀ γ₁ α β T
  simpa only [heq, cappedLayerOperator] using hlim

end C149.DRE41.SortedOutputLog
