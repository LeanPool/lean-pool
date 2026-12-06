/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.Factor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Finite Trace -/

@[expose] public section
noncomputable section

open ContinuousLinearMap RCLike
open scoped InnerProductSpace ComplexConjugate ComplexOrder
namespace C182TriadOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix of the actual operator on a finite test frame. No grid or cutoff
is substituted for the original Fourier operator. -/
def frameMatrix (v : n → H) (B : H →L[ℂ] H) : Matrix n n ℂ :=
  fun i j => ⟪v i,B (v j)⟫_ℂ

omit [Fintype n] [DecidableEq n] in
theorem frameMatrix_hermitian (v : n → H) (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) :
    (frameMatrix v B).IsHermitian := by
  ext i j
  have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB) (v i) (v j)
  change conj ⟪v j,B (v i)⟫_ℂ = ⟪v i,B (v j)⟫_ℂ
  rwa [inner_conj_symm]

omit [Fintype n] [DecidableEq n] in
theorem MarkedBlocks.marked_frame_diagonal (p : MarkedBlocks (ι := ι) (H := H))
    (K : H →L[ℂ] H) (hK : 0 ≤ K) (hn : ‖K‖ < 1)
    (v : n → H) (t : n → ι) (hv : ∀ i, p.P (t i) (v i) = v i) (i : n) :
    frameMatrix v (p.normalizedGram K) i i = ⟪v i,v i⟫_ℂ := by
  have hD := p.blockDeficiency_strict K hK hn
  have h0 : p.P (t i) * (p.normalizedGram K - 1) * p.P (t i) = 0 := by
    simpa using p.normalizedGram_block K hD (t i) (t i)
  have e := congrArg (fun T : H →L[ℂ] H => T (v i)) h0
  change p.P (t i) ((p.normalizedGram K-1) (p.P (t i) (v i))) = 0 at e
  rw [hv i] at e
  have hi : (p.P (t i)).adjoint = p.P (t i) := p.selfAdjoint (t i)
  have q : ⟪v i,(p.normalizedGram K-1) (v i)⟫_ℂ = 0 := by
    calc
      _ = ⟪p.P (t i) (v i),(p.normalizedGram K-1) (v i)⟫_ℂ := by rw [hv i]
      _ = ⟪v i,p.P (t i) ((p.normalizedGram K-1) (v i))⟫_ℂ := by
        rw [← hi,adjoint_inner_right,hi]
      _ = 0 := by rw [e,inner_zero_right]
  change ⟪v i,p.normalizedGram K (v i)⟫_ℂ = _
  exact sub_eq_zero.mp (by simpa only [sub_apply,one_apply_eq_self,inner_sub_right] using q)

theorem MarkedBlocks.marked_frame_trace (p : MarkedBlocks (ι := ι) (H := H))
    (K : H →L[ℂ] H) (hK : 0 ≤ K) (hn : ‖K‖ < 1)
    (v : n → H) (t : n → ι) (hv : ∀ i, p.P (t i) (v i) = v i)
    (ortho : Orthonormal ℂ v) :
    Matrix.trace (frameMatrix v (p.normalizedGram K) - 1) = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  simp [Matrix.diag, p.marked_frame_diagonal K hK hn v t hv i, inner_self_eq_norm_sq_to_K,
      ortho.norm_eq_one]

/-- Finite positive-compression version of the log-cost cancellation:
the statement concerns this actual compression, not a Fredholm determinant. -/
theorem finite_traceLog_identity (M : Matrix n n ℂ) (hM : M.PosDef)
    (ht : Matrix.trace (M - 1) = 0) :
    (∑ i : n, let x := hM.isHermitian.eigenvalues i; x-1-Real.log x) = -Real.log M.det.re := by
  have tr : M.trace = Matrix.trace (1 : Matrix n n ℂ) := by
    rw [Matrix.trace_sub,sub_eq_zero] at ht
    exact ht
  have trR : (∑ i : n, hM.isHermitian.eigenvalues i) = (Fintype.card n : ℝ) := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues, Matrix.trace_one, ← RCLike.ofReal_sum] at tr
    apply RCLike.ofReal_injective (K := ℂ)
    rw [RCLike.ofReal_natCast]
    exact tr
  have detR : M.det.re = ∏ i : n, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues,← RCLike.ofReal_prod]
    rfl
  change (∑ i : n, (hM.isHermitian.eigenvalues i - 1 -
    Real.log (hM.isHermitian.eigenvalues i))) = _
  rw [detR,Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne'),
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,trR]
  simp


omit [Fintype n] [DecidableEq n] in
/-- Strict positivity survives compression to any finite orthonormal frame. -/
theorem frameMatrix_posDef [Finite n] (v : n → H) (hv : Orthonormal ℂ v)
    (B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    (frameMatrix v B).PosDef := by
  let _ := Fintype.ofFinite n
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨frameMatrix_hermitian v B hB.isSelfAdjoint, ?_⟩
  intro x hx
  let w : H := ∑ i, x i • v i
  have hw : w ≠ 0 := by
    intro hz
    apply hx
    ext i
    have e := hv.inner_right_fintype x i
    change ⟪v i,w⟫_ℂ = x i at e
    simpa only [hz,inner_zero_right,Pi.zero_apply] using e.symm
  obtain ⟨L,hL,heq⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hB
  have hwL : L w ≠ 0 := by
    intro h
    obtain ⟨l,rfl⟩ := hL
    have e := congrArg (fun T : H →L[ℂ] H => T w) l.inv_mul
    change (↑l⁻¹ : H →L[ℂ] H) ((↑l : H →L[ℂ] H) w) = w at e
    rw [h,map_zero] at e
    exact hw e.symm
  have e : dotProduct (star x) (Matrix.mulVec (frameMatrix v B) x) = ⟪w,B w⟫_ℂ := by
    dsimp only [w, dotProduct, Matrix.mulVec, frameMatrix]
    simp only [Pi.star_apply,map_sum,map_smul,sum_inner,inner_smul_left,inner_sum,inner_smul_right]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [starRingEnd_apply]
    ring
  rw [e,heq]
  change 0 < ⟪w,L.adjoint (L w)⟫_ℂ
  rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow]
  exact (RCLike.ofReal_pos (K:=ℂ)).mpr (pow_pos (norm_pos_iff.mpr hwL) 2)

end C182TriadOp
