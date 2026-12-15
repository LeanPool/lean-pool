/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRateProfile

/-! Actual inverse-dual range projections grow when spectral columns are added.
This gives rate monotonicity of the literal physical output integral. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralRateOutputMonotone
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.ThresholdMass

variable {n I J : Type*} [Fintype n] [DecidableEq n]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq n] in
/-- Selecting a subset of an independent column family gives a smaller actual
orthogonal range projection. No order of the projections is assumed. -/
theorem rangeProjection_le_of_submatrix
    (W : Matrix n I ℂ) (V : Matrix n J ℂ) (f : I → J)
    (hWV : W = V.submatrix id f)
    (hW : IsUnit (Wᴴ * W)) (hV : IsUnit (Vᴴ * V)) :
    rangeProjection W ≤ rangeProjection V := by
  classical
  let P := rangeProjection W
  let Q := rangeProjection V
  have hP : P.IsHermitian := rangeProjection_hermitian W
  have hQ : Q.IsHermitian := rangeProjection_hermitian V
  have hP2 : P*P=P := rangeProjection_idempotent W hW
  have hQ2 : Q*Q=Q := rangeProjection_idempotent V hV
  have hQV : Q*V=V := by
    have h := rangeProjection_contains V hV
    have hh : V-Q*V=0 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul] using h
    exact (sub_eq_zero.mp hh).symm
  have hQW : Q*W=W := by
    rw [hWV]
    ext i j
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using
      congrArg (fun A : Matrix n J ℂ => A i (f j)) hQV
  have hQP : Q*P=P := by
    change Q*(W*(Wᴴ*W)⁻¹*Wᴴ)=W*(Wᴴ*W)⁻¹*Wᴴ
    simp only [← Matrix.mul_assoc, hQW]
  have hPQ : P*Q=P := by
    have h := congrArg Matrix.conjTranspose hQP
    simpa only [Matrix.conjTranspose_mul,hP.eq,hQ.eq] using h
  have hDiff : (Q-P).IsHermitian := hQ.sub hP
  have hDiff2 : (Q-P)*(Q-P)=Q-P := by
    calc
      _ = Q*Q-Q*P-P*Q+P*P := by noncomm_ring
      _ = Q-P := by rw [hQ2,hQP,hPQ,hP2]; abel
  exact Matrix.le_iff.mpr (projection_posSemidef hDiff hDiff2)

variable {k I0 I1 J0 J1 : Type*} [Fintype k] [DecidableEq k]
  [Fintype I0] [DecidableEq I0] [Fintype I1] [DecidableEq I1]
  [Fintype J0] [DecidableEq J0] [Fintype J1] [DecidableEq J1]

omit [Fintype I0] [DecidableEq I0] [Fintype I1] [DecidableEq I1]
  [Fintype J0] [DecidableEq J0] [Fintype J1] [DecidableEq J1] in
/-- The inverse-dual map preserves literal column restrictions. -/
lemma dualColumns_submatrix
    (Z : Matrix (k ⊕ k) (k ⊕ k) ℂ)
    (U : Matrix k I1 ℂ) (V : Matrix k J1 ℂ)
    (f : I0 → I1) (g : J0 → J1) :
    C149.DualGram.dualColumns Z (U.submatrix id f) (V.submatrix id g) =
      (C149.DualGram.dualColumns Z U V).submatrix id (Sum.map f g) := by
  ext i j
  cases j <;> simp [C149.DualGram.dualColumns,C149.DualGram.helperColumns,
    Matrix.mul_apply,Matrix.submatrix_apply,Matrix.fromBlocks]

omit [DecidableEq k] in
/-- For fixed positive comparison blocks, adding isometric columns increases
the physical comparison mass through genuine range-projection inclusion. -/
theorem comparisonMass_mono_subframes
    (C0 C1 : Matrix k k ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (U0 : Matrix k I0 ℂ) (U1 : Matrix k I1 ℂ)
    (V0 : Matrix k J0 ℂ) (V1 : Matrix k J1 ℂ)
    (hU0 : U0ᴴ * U0 = 1) (hU1 : U1ᴴ * U1 = 1)
    (hV0 : V0ᴴ * V0 = 1) (hV1 : V1ᴴ * V1 = 1)
    (f : I0 → I1) (g : J0 → J1)
    (hU : U0 = U1.submatrix id f) (hV : V0 = V1.submatrix id g) :
    comparisonMass C0 C1 c U0 V0 ≤ comparisonMass C0 C1 c U1 V1 := by
  classical
  let Z := C149.PhysicalHS.cqVectors (k:=k) c
  let R := Z*C149.PhysicalHS.reference C0 C1*Zᴴ
  let W0 := C149.DualGram.dualColumns Z U0 V0
  let W1 := C149.DualGram.dualColumns Z U1 V1
  have hR : R.PosSemidef :=
    (C149.PhysicalHS.reference_posSemidef hC0 hC1).mul_mul_conjTranspose_same Z
  obtain ⟨hO0,hO1⟩ := overlap_contractions U0 V0 hU0 hV0
  obtain ⟨hO0',hO1'⟩ := overlap_contractions U1 V1 hU1 hV1
  have hG0 : IsUnit (W0ᴴ*W0) := physical_dual_gram_isUnit c 1 hc hc1
    U0 V0 hU0 hV0 (by nlinarith) (by simpa using hO0)
  have hG1 : IsUnit (W1ᴴ*W1) := physical_dual_gram_isUnit c 1 hc hc1
    U1 V1 hU1 hV1 (by nlinarith) (by simpa using hO0')
  have hW01 : W0=W1.submatrix id (Sum.map f g) := by
    dsimp [W0,W1]
    rw [hU,hV]
    exact dualColumns_submatrix Z U1 V1 f g
  have hOrder := rangeProjection_le_of_submatrix W0 W1 (Sum.map f g) hW01
    hG0 hG1
  have htrace := rTr_mul_nonneg hR (Matrix.le_iff.mp hOrder)
  simp only [Matrix.mul_sub,rTr_sub] at htrace
  have hmass0 : rTr (R*rangeProjection W0)=comparisonMass C0 C1 c U0 V0 :=
    physical_mass_eq C0 C1 c hc hc1 U0 V0 hU0 hV0
  have hmass1 : rTr (R*rangeProjection W1)=comparisonMass C0 C1 c U1 V1 :=
    physical_mass_eq C0 C1 c hc hc1 U1 V1 hU1 hV1
  rw [hmass0,hmass1] at htrace
  linarith

/-- Literal cut-frame masses grow under set inclusion, with independent
complex unitary frames for the two labels. -/
theorem comparisonMass_mono_cuts
    (C0 C1 : Matrix k k ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (F0 F1 : Matrix.unitaryGroup k ℂ)
    (S0 T0 S1 T1 : Finset k) (h0 : S0 ⊆ T0) (h1 : S1 ⊆ T1) :
    comparisonMass C0 C1 c (cutFrame F0 S0) (cutFrame F1 S1) ≤
      comparisonMass C0 C1 c (cutFrame F0 T0) (cutFrame F1 T1) := by
  exact comparisonMass_mono_subframes C0 C1 c hc hc1 hC0 hC1
    _ _ _ _ (cutFrame_isometry F0 _) (cutFrame_isometry F0 _)
    (cutFrame_isometry F1 _) (cutFrame_isometry F1 _)
    (fun i => ⟨i.val,h0 i.property⟩) (fun i => ⟨i.val,h1 i.property⟩) rfl rfl

/-- Componentwise larger rates increase the actual physical output. The
proof uses finite-step integrability and nested inverse-dual range projections;
it assumes neither a desired profile inequality nor rate bounds. -/
theorem physicalRateOutput_mono_rates
    (C0 C1 : Matrix k k ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hbeta : 0 ≤ beta) (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef)
    (F0 F1 : Matrix.unitaryGroup k ℂ) (gamma0 gamma1 eta0 eta1 : k → ℝ)
    (h0 : ∀ i, gamma0 i ≤ eta0 i) (h1 : ∀ i, gamma1 i ≤ eta1 i) :
    physicalRateOutput C0 C1 c beta F0 F1 gamma0 gamma1 ≤
      physicalRateOutput C0 C1 c beta F0 F1 eta0 eta1 := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1,
    physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  have hi0 := finite_cut_integrable gamma0 gamma1
    (fun S => comparisonMass C0 C1 c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta
  have hi1 := finite_cut_integrable eta0 eta1
    (fun S => comparisonMass C0 C1 c (cutFrame F0 S.1) (cutFrame F1 S.2)) 0 beta
  apply intervalIntegral.integral_mono_on hbeta hi0 hi1
  intro t _
  apply comparisonMass_mono_cuts C0 C1 c hc hc1 hC0 hC1 F0 F1
  · intro i hi
    simp only [rateCut,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi.trans_le (h0 i)
  · intro i hi
    simp only [rateCut,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi.trans_le (h1 i)

end C149.GeneralRateOutputMonotone
