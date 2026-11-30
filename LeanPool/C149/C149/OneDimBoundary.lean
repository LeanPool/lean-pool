/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryRatio

/-! # One-dimensional sharp witness for the boundary ratio -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.OneDimBoundary
open C149.PhysicalHS C003B.QuantumEntropy

/-- The one-dimensional helper index type. -/
abbrev K := Fin 1
/-- The binary output index type for the one-dimensional helper. -/
abbrev Q := C149.PhysicalHS.Q K

/-- The first reference block of the one-dimensional witness. -/
def A : Matrix K K ℂ := 1
/-- The second reference block of the one-dimensional witness. -/
def B : Matrix K K ℂ := 0
/-- The first signal block of the one-dimensional witness. -/
def C : Matrix K K ℂ := 0
/-- The second signal block of the one-dimensional witness. -/
def D : Matrix K K ℂ := 1
/-- The faithful noise shared by the reference and signal. -/
def N : Matrix Q Q ℂ := (1/2 : ℝ) • 1

private theorem hA : A.PosSemidef := by simpa [A] using (Matrix.PosSemidef.one (n := K) (R := ℂ))
private theorem hB : B.PosSemidef := by simpa [B] using (Matrix.PosSemidef.zero (n := K) (R := ℂ))
private theorem hC : C.PosSemidef := by simpa [C] using (Matrix.PosSemidef.zero (n := K) (R := ℂ))
private theorem hD : D.PosSemidef := by simpa [D] using (Matrix.PosSemidef.one (n := K) (R := ℂ))
private theorem hN : N.PosDef := by
  simpa [N] using (Matrix.PosDef.one (n := Q) (R := ℂ)).smul (show (0:ℝ) < 1/2 by norm_num)

private theorem marginal_reference : A+B=1 := by simp [A,B]
private theorem marginal_signal : C+D=1 := by simp [C,D]

private theorem input_kernel :
    C149.SchurGraph.K (reference_posSemidef hA hB).isHermitian = reference B A := by
  apply C149.BoundaryGeometry.kernel_projection_unique
  · exact (reference_posSemidef hB hA).isHermitian
  · simp [A,B,reference,fromBlocks_multiply]
  · intro z hz
    funext i
    cases i with
    | inl j =>
      have hj := congrFun hz (.inl j)
      simpa [A,B,reference,Matrix.fromBlocks_mulVec] using hj.symm
    | inr j => simp [A,B,reference,Matrix.fromBlocks_mulVec]

private theorem output_reference (c : ℝ) :
    cqVectors (k:=K) c * reference A B * (cqVectors (k:=K) c)ᴴ = reference A B := by
  simp [A,B,cqVectors,reference,fromBlocks_multiply,fromBlocks_conjTranspose]

private theorem output_kernel (c : ℝ) :
    C149.SchurGraph.K
      ((reference_posSemidef hA hB).mul_mul_conjTranspose_same (cqVectors (k:=K) c)).isHermitian
      = reference B A := by
  have he := output_reference c
  apply C149.BoundaryGeometry.kernel_projection_unique
    ((reference_posSemidef hA hB).mul_mul_conjTranspose_same (cqVectors (k:=K) c)).isHermitian
    (reference_posSemidef hB hA).isHermitian
  · rw [he, ← input_kernel]
    exact C149.SchurGraph.F_mul_K (reference_posSemidef hA hB).isHermitian
  · intro z hz
    rw [he] at hz
    rw [← input_kernel]
    exact C149.SchurGraph.K_fixes_kernel
      (reference_posSemidef hA hB).isHermitian z hz

private theorem input_leakage :
    C003B.BlockGap.rTr (reference C D *
      C149.SchurGraph.K (reference_posSemidef hA hB).isHermitian) = 1 := by
  rw [input_kernel]
  simp [A,B,C,D,reference,fromBlocks_multiply,C003B.BlockGap.rTr,
    trace_fromBlocks]

private theorem output_leakage (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    C003B.BlockGap.rTr
      ((cqVectors (k:=K) c * reference C D * (cqVectors (k:=K) c)ᴴ) *
        C149.SchurGraph.K
          ((reference_posSemidef hA hB).mul_mul_conjTranspose_same
            (cqVectors (k := K) c)).isHermitian)
      = 1-c^2 := by
  rw [output_kernel c]
  have hc2 : c^2 ≤ 1 := by nlinarith
  rw [cq_congruence_reference C D c hc2]
  simp [A,B,C,D,reference,fromBlocks_multiply,C003B.BlockGap.rTr,
    trace_fromBlocks, -Complex.ofReal_pow]

/-- One-dimensional fixed-helper sharp witness. The reference and signal have
the same trace-one marginal, the noise is faithful and shares that marginal,
and the *actual* fixed-endpoint CFC Umegaki ratio tends to b_1(c)=1-c². -/
theorem prescribed_one_dim_boundary (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ D.PosSemidef ∧
    A+B=1 ∧ C+D=1 ∧ N.PosDef ∧
    Tendsto (fun ε : ℝ =>
      quantumRelEntropy ((1-ε) • (cqVectors (k:=K) c * reference C D * (cqVectors (k:=K) c)ᴴ) +
          ε • (cqVectors (k:=K) c * N * (cqVectors (k:=K) c)ᴴ))
        ((1-ε) • (cqVectors (k:=K) c * reference A B * (cqVectors (k:=K) c)ᴴ) +
          ε • (cqVectors (k:=K) c * N * (cqVectors (k:=K) c)ᴴ)) /
      quantumRelEntropy ((1-ε) • reference C D + ε • N)
        ((1-ε) • reference A B + ε • N))
      (𝓝[Set.Ioi 0] 0) (𝓝 (1-c^2)) := by
  refine ⟨hA,hB,hC,hD,marginal_reference,marginal_signal,hN,?_⟩
  have hβ : 0 < C003B.BlockGap.rTr (reference C D *
      C149.SchurGraph.K (reference_posSemidef hA hB).isHermitian) := by
    rw [input_leakage]; norm_num
  have h := (C149.BoundaryRatio.pinched_physical_boundary_ratio c 1 1 hc hc1
    (by norm_num) (le_refl 1) A B C D N hA hB hC hD hN
    (by simp [marginal_reference]) (by simp [marginal_reference]) hβ).1
  have hin : (reference C D *
      C149.SchurGraph.K (reference_posSemidef hA hB).isHermitian).trace.re = 1 := by
    simpa only [C003B.BlockGap.rTr] using input_leakage
  have hout : ((cqVectors (k:=K) c * reference C D * (cqVectors (k:=K) c)ᴴ) *
      C149.SchurGraph.K
        ((reference_posSemidef hA hB).mul_mul_conjTranspose_same
          (cqVectors (k := K) c)).isHermitian).trace.re
      = 1-c^2 := by
    simpa only [C003B.BlockGap.rTr] using output_leakage c hc hc1
  rw [hin,hout] at h
  simp only [div_one] at h
  change Tendsto _ (𝓝[Set.Ioi 0] 0) (𝓝 (1-c^2)) at h
  exact h


end C149.OneDimBoundary
