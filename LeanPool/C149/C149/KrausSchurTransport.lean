/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.FiniteKraus
public import LeanPool.C149.C149.SchurMarginal

/-! Transport of supported Schur saturation and leakage under finite Kraus channels. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
namespace C149.FiniteKraus
variable {k d e a b : Type*} [Fintype k] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma rectangular_smul (V : k → Matrix e d ℂ) (c : ℝ)
    (X : Matrix (a × d) (b × d) ℂ) : rectangular V (c • X) = c • rectangular V X := by
  simp [rectangular, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma rectangular_zero (V : k → Matrix e d ℂ) :
    rectangular V (0 : Matrix (a × d) (b × d) ℂ) = 0 := by simp [rectangular]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma rectangular_block (V : k → Matrix e d ℂ) (X : Matrix (a × d) (b × d) ℂ)
    (i : a) (j : b) (r s : e) :
    rectangular V X (i, r) (j, s) = channel V (fun u v => X (i, u) (j, v)) r s := by
  have hl (W : Matrix e d ℂ) (q : b × d) :
      (lift a W * X) (i, r) q = ∑ u : d, W r u * X (i, u) q := by
    simp [lift, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  unfold rectangular channel
  rw [Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp_rw [hl]
  simp only [Fintype.sum_prod_type, conjTranspose_apply, lift, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, apply_ite]
  simp only [Finset.sum_ite_irrel, star_zero, mul_zero, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

omit [DecidableEq e] in
lemma rectangular_block_trace (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1) (X : Matrix (a × d) (b × d) ℂ) (i : a) (j : b) :
    (∑ r : e, rectangular V X (i, r) (j, r)) = ∑ u : d, X (i, u) (j, u) := by
  simp_rw [rectangular_block]
  exact channel_trace V hTP (fun u v => X (i, u) (j, v))

/-- Exact finite-Kraus scalar test for the supported Schur equality. -/
theorem saturation_iff_trace_quotient (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) (hv : trace (SchurGraph.C F A) ≠ 0) :
    let _F' := rectangular V F
    let T' := rectangular V (F * A)
    let C' := rectangular V (SchurGraph.C F A)
    C' = T'ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian * T' ↔
      trace (T'ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian * T') /
        trace (SchurGraph.C F A) = 1 := by
  dsimp
  have hb := channel_posSemidef (fun j => blockLift (a := a) (b := b) (V j))
    (SchurGraph.S_posSemidef hF A 1)
  have he : SchurGraph.S F A 1 = fromBlocks F (F * A) (F * A)ᴴ (SchurGraph.C F A) := by
    simp [SchurGraph.S, conjTranspose_mul, hF.isHermitian.eq]
  rw [he, block_channel] at hb
  rw [SchurGraph.positive_block_saturation_iff_trace _ hb, rectangular_trace V hTP,
    div_eq_iff hv, one_mul]
  exact eq_comm

/-- Source-admissible nonzero T supplies the nonzero denominator; it is not an extra claim. -/
theorem source_saturation_iff_trace_quotient (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (T : Matrix (a × d) (b × d) ℂ)
    (hT : SchurGraph.K hF.isHermitian * T = 0) (hT0 : T ≠ 0) :
    rectangular V (Tᴴ * SchurGraph.pinv hF.isHermitian * T) =
        (rectangular V T)ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
          rectangular V T ↔
      trace ((rectangular V T)ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
        rectangular V T) / trace (Tᴴ * SchurGraph.pinv hF.isHermitian * T) = 1 := by
  let A := SchurGraph.pinv hF.isHermitian * T
  have hc0 : SchurGraph.C F A ≠ 0 := SchurGraph.source_schur_nonzero hF T hT hT0
  have hv : trace (SchurGraph.C F A) ≠ 0 := by
    intro hz
    exact hc0 ((SchurGraph.C_posSemidef hF A).trace_eq_zero_iff.mp hz)
  have he := saturation_iff_trace_quotient V hTP hF A hv
  dsimp only at he
  simpa only [A, SchurGraph.pinv_slope_recovers hF.isHermitian T hT,
    SchurGraph.pinv_schur_completion hF.isHermitian T hT] using he

/-- The Moore slope of the actual output block. -/
def outputSlope (V : k → Matrix e d ℂ) {F : Matrix (a × d) (a × d) ℂ}
    (hF : F.PosSemidef) (A : Matrix (a × d) (b × d) ℂ) :
    Matrix (a × e) (b × e) ℂ :=
  SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian * rectangular V (F * A)

omit [DecidableEq d] in
lemma output_slope_recovers (V : k → Matrix e d ℂ)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) :
    rectangular V F * outputSlope V hF A = rectangular V (F * A) :=
  SchurGraph.pinv_slope_recovers _ _ (output_range_and_slack V hF A).1

omit [DecidableEq d] in
lemma saturated_output_completion (V : k → Matrix e d ℂ)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ)
    (hsat : rectangular V (SchurGraph.C F A) =
      (rectangular V (F * A))ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
        rectangular V (F * A)) :
    SchurGraph.C (rectangular V F) (outputSlope V hF A) = rectangular V (SchurGraph.C F A) := by
  rw [outputSlope, SchurGraph.pinv_schur_completion _ _ (output_range_and_slack V hF A).1]
  exact hsat.symm

omit [DecidableEq d] in
/-- Exact saturation transports both actual graph matrices, for every h. -/
theorem saturated_graph_transport (V : k → Matrix e d ℂ)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ)
    (hsat : rectangular V (SchurGraph.C F A) =
      (rectangular V (F * A))ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
        rectangular V (F * A)) (h : ℝ) :
    channel (fun j => blockLift (a := a) (b := b) (V j)) (SchurGraph.S F A h) =
        SchurGraph.S (rectangular V F) (outputSlope V hF A) h ∧
    channel (fun j => blockLift (a := a) (b := b) (V j)) (SchurGraph.R F A h) =
        SchurGraph.R (rectangular V F) (outputSlope V hF A) h := by
  have hF' := rectangular_posSemidef V hF
  have hc := saturated_output_completion V hF A hsat
  have ht := output_slope_recovers V hF A
  have hs : SchurGraph.S F A h =
      fromBlocks F (h • (F * A)) (h • (F * A))ᴴ ((h ^ 2) • SchurGraph.C F A) := by
    simp [SchurGraph.S, conjTranspose_mul, hF.isHermitian.eq]
  have hr : SchurGraph.R F A h =
      fromBlocks F 0 (0 : Matrix (a × d) (b × d) ℂ)ᴴ ((h ^ 2) • SchurGraph.C F A) := by
    simp [SchurGraph.R]
  constructor
  · rw [hs, block_channel]
    simp only [rectangular_smul, SchurGraph.S, ht, hc]
    congr 1
    simp [← ht, conjTranspose_mul, hF'.isHermitian.eq]
  · rw [hr, block_channel]
    simp only [rectangular_zero, conjTranspose_zero, rectangular_smul, SchurGraph.R, hc]

/-- TP and exact saturation supply the trace hypothesis for the proved leakage ratio. -/
theorem saturated_leakage_ratio (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ)
    (hsat : rectangular V (SchurGraph.C F A) =
      (rectangular V (F * A))ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
        rectangular V (F * A)) (hv : (trace (SchurGraph.C F A)).re ≠ 0) :
    Tendsto (fun h : ℝ =>
      SchurGraph.leakage (rectangular V F) (outputSlope V hF A) h /
        SchurGraph.leakage F A h) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  apply SchurGraph.leakage_ratio_tendsto
  · rw [saturated_output_completion V hF A hsat, rectangular_trace V hTP]
  · exact hv

theorem saturated_graph_trace_preserved (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ)
    (hsat : rectangular V (SchurGraph.C F A) =
      (rectangular V (F * A))ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
        rectangular V (F * A)) (h : ℝ) :
    trace (SchurGraph.S (rectangular V F) (outputSlope V hF A) h) =
        trace (SchurGraph.S F A h) ∧
      trace (SchurGraph.R (rectangular V F) (outputSlope V hF A) h) =
        trace (SchurGraph.R F A h) := by
  simp only [SchurGraph.trace_S, SchurGraph.trace_R,
    saturated_output_completion V hF A hsat, rectangular_trace V hTP, and_self]

/-- The full supported kernel projections, including singular upper directions, give ratio one. -/
theorem saturated_supported_kernels_and_leakage (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) (hA : SchurGraph.K hF.isHermitian * A = 0)
    (hsat : rectangular V (SchurGraph.C F A) =
      (rectangular V (F * A))ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian *
        rectangular V (F * A)) (hv : (trace (SchurGraph.C F A)).re ≠ 0) :
    (∀ (h : ℝ) (x : ((a × d) ⊕ (b × d)) → ℂ),
      SchurGraph.S F A h *ᵥ x = 0 ↔ SchurGraph.supportedQ hF.isHermitian A h *ᵥ x = x) ∧
    (∀ (h : ℝ) (x : ((a × e) ⊕ (b × e)) → ℂ),
      SchurGraph.S (rectangular V F) (outputSlope V hF A) h *ᵥ x = 0 ↔
        SchurGraph.supportedQ (rectangular_posSemidef V hF).isHermitian
          (outputSlope V hF A) h *ᵥ x = x) ∧
    Tendsto (fun h : ℝ =>
      (trace (SchurGraph.R (rectangular V F) (outputSlope V hF A) h *
        SchurGraph.supportedQ (rectangular_posSemidef V hF).isHermitian
          (outputSlope V hF A) h)).re /
      (trace (SchurGraph.R F A h * SchurGraph.supportedQ hF.isHermitian A h)).re)
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  refine ⟨fun h => (SchurGraph.supported_kernel_projection hF.isHermitian A h hA).2.2.2, ?_, ?_⟩
  · intro h
    apply (SchurGraph.supported_kernel_projection
      (rectangular_posSemidef V hF).isHermitian (outputSlope V hF A) h ?_).2.2.2
    exact SchurGraph.pinv_slope_supported _ _
  · simpa only [SchurGraph.leakage, SchurGraph.supported_exact_leakage,
      SchurGraph.exact_leakage] using saturated_leakage_ratio V hTP hF A hsat hv

/-- TP transports the trace-null signal and hence the actual equal-helper marginal. -/
theorem saturated_output_equal_helperMarginal (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) (h : ℝ)
    (hnull : ∀ i : a, ∀ j : b, ∑ u : d, (F * A) (i, u) (j, u) = 0) :
    SchurGraph.helperMarginal
        (SchurGraph.S (rectangular V F) (outputSlope V hF A) h) =
      SchurGraph.helperMarginal
        (SchurGraph.R (rectangular V F) (outputSlope V hF A) h) := by
  apply SchurGraph.graph_equal_helperMarginal (rectangular_posSemidef V hF).isHermitian
  intro i j
  rw [output_slope_recovers, rectangular_block_trace V hTP]
  exact hnull i j

end C149.FiniteKraus
