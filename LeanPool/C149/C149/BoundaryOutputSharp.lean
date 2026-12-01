/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundarySharpness

/-! # Sharp output kernel leakage for the two-dimensional witness -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.BoundaryOutputSharp
open C149.BoundarySharpness

/-- The block columns spanning the input kernel of the witness. -/
def kernelColumns (x y : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℂ :=
  C149.DualGram.helperColumns (kerPlusCol x y) (kerMinusCol x y)

theorem kernelColumns_isometry (x y : ℝ) (hs : x ^ 2 + y ^ 2 = 1) :
    (kernelColumns x y)ᴴ * kernelColumns x y = 1 := by
  have h := kernel_norms x y
  simp only [kernelColumns, C149.DualGram.helperColumns, fromBlocks_conjTranspose,
    conjTranspose_zero, fromBlocks_multiply, h.1, hs, Complex.ofReal_one, Matrix.mul_zero,
    add_zero, Matrix.zero_mul, h.2, zero_add, ← fromBlocks_one, fromBlocks_inj, true_and, and_self]
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem kernelColumns_projection (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hs : x ^ 2 + y ^ 2 = 1) :
    kernelColumns x y * (kernelColumns x y)ᴴ =
      C149.SchurGraph.K
        (C149.PhysicalHS.reference_posSemidef (refA_psd x y)
          (refB_psd x y)).isHermitian := by
  rw [C149.BoundaryGeometry.reference_kernel_blocks
    (refA x y) (refB x y) (refA_psd x y) (refB_psd x y)]
  rw [refA_spectral_kernel x y hx hy, refB_spectral_kernel x y hx hy]
  simp [kernelColumns, C149.DualGram.helperColumns,
    fromBlocks_conjTranspose, fromBlocks_multiply,
    kerPlusProj, kerMinusProj, hs, C149.PhysicalHS.reference]

theorem reference_kernelColumns (x y : ℝ) :
    C149.PhysicalHS.reference (refA x y) (refB x y) *
      kernelColumns x y = 0 := by
  simp [kernelColumns, C149.DualGram.helperColumns,
    C149.PhysicalHS.reference, fromBlocks_multiply,
    plus_kernel, minus_kernel]

theorem witness_overlap (x y : ℝ) :
    (kerPlusCol x y)ᴴ * kerMinusCol x y =
      !![((y^2-x^2 : ℝ) : ℂ)] := kernel_overlap x y

theorem witness_den_pos (c x y : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hs : x ^ 2 + y ^ 2 = 1) :
    0 < 1-c^2*(y^2-x^2)^2 := by
  have hx2 : 0 ≤ x^2 := sq_nonneg x
  have hy2 : 0 ≤ y^2 := sq_nonneg y
  have hq : (y^2-x^2)^2 ≤ 1 := by
    nlinarith [sq_nonneg (x*y)]
  have hc2 : c^2 < 1 := by nlinarith
  have hp : c^2*(y^2-x^2)^2 ≤ c^2 :=
    by simpa using mul_le_mul_of_nonneg_left hq (sq_nonneg c)
  linarith

private theorem real_singleton_gram (q : ℝ) :
    !![(q : ℂ)] * (!![(q : ℂ)])ᴴ =
      q ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pow_two]

theorem output_spectral_kernel (c x y : ℝ) (hc : 0 < c)
    (hc1 : c < 1) (hx : 0 < x) (hy : 0 < y)
    (hs : x ^ 2 + y ^ 2 = 1) :
    let Z := C149.PhysicalHS.cqVectors (k := Fin 2) c
    C149.SchurGraph.K
      ((C149.PhysicalHS.reference_posSemidef (refA_psd x y)
        (refB_psd x y)).mul_mul_conjTranspose_same Z).isHermitian =
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns Z (kerPlusCol x y) (kerMinusCol x y)) := by
  intro Z
  let U := kerPlusCol x y
  let V := kerMinusCol x y
  have hU : Uᴴ*U=1 := by
    rw [(kernel_norms x y).1, hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hV : Vᴴ*V=1 := by
    rw [(kernel_norms x y).2, hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hQ : Uᴴ*V=!![((y^2-x^2 : ℝ) : ℂ)] := kernel_overlap x y
  have hqorder : (Uᴴ*V)*(Uᴴ*V)ᴴ ≤ (y^2-x^2)^2 •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply le_of_eq
    simpa only [hQ] using real_singleton_gram (y ^ 2 - x ^ 2)
  have hG := C149.ThresholdMass.physical_dual_gram_isUnit
    c (y^2-x^2) hc.le hc1 U V hU hV
      (witness_den_pos c x y hc hc1 hs) hqorder
  have hS := C149.PhysicalHS.reference_posSemidef
    (refA_psd x y) (refB_psd x y)
  have hZ : IsUnit Z := C149.PhysicalHS.cqVectors_isUnit hc.le hc1
  have h := C149.BoundaryGeometry.congruence_kernel_projection
    (C149.PhysicalHS.reference (refA x y) (refB x y)) hS
    Z hZ (kernelColumns x y) (reference_kernelColumns x y)
      (kernelColumns_projection x y hx hy hs) hG
  simpa only [kernelColumns, C149.DualGram.dualColumns] using h

theorem scalar_core_inverse_diagonals (c q : ℝ)
    (hd : 0 < 1 - c ^ 2 * q ^ 2) :
    let Q : Matrix (Fin 1) (Fin 1) ℂ := !![(q : ℂ)]
    ((C149.DualGram.core c Q)⁻¹).toBlocks₁₁ =
      (1-c^2*q^2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    ((C149.DualGram.core c Q)⁻¹).toBlocks₂₂ =
      (1-c^2*q^2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro Q
  have hQq : Q*Qᴴ = q^2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    real_singleton_gram q
  have hQh : Qᴴ = Q := by
    ext i j; fin_cases i; fin_cases j
    simp [Q, Matrix.conjTranspose_apply]
  have h₀ : (1 : Matrix (Fin 1) (Fin 1) ℂ) - c^2 • (Q*Qᴴ) =
      (1-c^2*q^2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hQq]
    module
  have h₁ : (1 : Matrix (Fin 1) (Fin 1) ℂ) - c^2 • (Qᴴ*Q) =
      (1-c^2*q^2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hQh, show Q*Q = q^2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
      simpa only [hQh] using hQq]
    module
  have hu : IsUnit ((1-c^2*q^2) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    (Matrix.PosDef.one.smul hd).isUnit
  constructor
  · rw [C149.DualGram.core_inverse_upper c Q (h₀.symm ▸ hu), h₀]
    rw [C149.PhysicalHS.inv_real_smul isUnit_one hd.ne']
    simp
  · rw [C149.DualGram.core_inverse_lower c Q (h₁.symm ▸ hu), h₁]
    rw [C149.PhysicalHS.inv_real_smul isUnit_one hd.ne']
    simp


/-- Exact leakage of the *spectral* output kernel for the normalized
two-dimensional extreme-eigenspace witness. -/
theorem witness_output_leakage (c x y : ℝ) (hc : 0 < c)
    (hc1 : c < 1) (hx : 0 < x) (hy : 0 < y)
    (hs : x ^ 2 + y ^ 2 = 1) :
    let Z := C149.PhysicalHS.cqVectors (k := Fin 2) c
    C003B.BlockGap.rTr
      ((Z * C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) * Zᴴ) *
        C149.SchurGraph.K
          ((C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).mul_mul_conjTranspose_same Z).isHermitian) =
      ((1-c^2)/(1-c^2*(y^2-x^2)^2)) *
        (2*x^2*y^2) := by
  intro Z
  let U := kerPlusCol x y
  let V := kerMinusCol x y
  let Q : Matrix (Fin 1) (Fin 1) ℂ := Uᴴ*V
  let W := C149.DualGram.dualColumns Z U V
  let q : ℝ := y^2-x^2
  have hU : Uᴴ*U=1 := by
    rw [(kernel_norms x y).1, hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hV : Vᴴ*V=1 := by
    rw [(kernel_norms x y).2, hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hQ : Q=!![(q:ℂ)] := kernel_overlap x y
  have hd : 0 < 1-c^2*q^2 := witness_den_pos c x y hc hc1 hs
  have hqorder : Q*Qᴴ ≤ q^2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply le_of_eq
    simpa only [hQ] using real_singleton_gram q
  have hCore : IsUnit (C149.DualGram.core c Q) :=
    C149.ThresholdMass.core_isUnit_of_overlap_order c q Q hd hqorder
  have ha : 0 < 1-c^2 := by nlinarith
  have hGram : Wᴴ*W = (1-c^2)⁻¹ • C149.DualGram.core c Q :=
    C149.DualGram.cq_dualColumns_gram c hc.le hc1 U V hU hV
  have hGramInv : (Wᴴ*W)⁻¹ =
      (1-c^2) • (C149.DualGram.core c Q)⁻¹ := by
    rw [hGram, C149.PhysicalHS.inv_real_smul hCore (inv_ne_zero ha.ne')]
    simp
  have hcomp : Wᴴ *
      (Z * C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) * Zᴴ) * W =
      fromBlocks (Uᴴ * signalBlock x y * U) 0 0
        (Vᴴ * signalBlock x y * V) :=
    C149.DualGram.dualColumns_compression Z
      (C149.PhysicalHS.cqVectors_isUnit hc.le hc1) U V
      (signalBlock x y) (signalBlock x y)
  have hweights : Uᴴ * signalBlock x y * U =
      !![((x^2*y^2 : ℝ) : ℂ)] ∧
      Vᴴ * signalBlock x y * V =
      !![((x^2*y^2 : ℝ) : ℂ)] := kernel_signal_weights x y
  have hdiag := scalar_core_inverse_diagonals c q hd
  dsimp only at hdiag
  rw [output_spectral_kernel c x y hc hc1 hx hy hs]
  change C003B.BlockGap.rTr
      ((Z * C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) * Zᴴ) *
        C149.ThresholdMass.rangeProjection W) = _
  rw [C149.ThresholdMass.rangeProjection_trace, hcomp, hGramInv]
  simp only [Matrix.mul_smul, C003B.BlockGap.rTr_smul]
  rw [hweights.1, hweights.2, hQ]
  rw [C149.DualGram.block_diagonal_trace]
  rw [hdiag.1, hdiag.2]
  simp only [Matrix.mul_smul, Matrix.mul_one, C003B.BlockGap.rTr_smul]
  have hw : C003B.BlockGap.rTr (!![((x^2*y^2 : ℝ) : ℂ)]) =
      x^2*y^2 := by
    simp [C003B.BlockGap.rTr, Matrix.trace, -Complex.ofReal_pow, -Complex.ofReal_mul]
  rw [hw]
  ring


/-- The explicit two-dimensional witness saturates the physical DRE23
pinched boundary leakage coefficient. The denominator is strictly positive. -/
theorem witness_leakage_ratio_exact (c x y : ℝ) (hc : 0 < c)
    (hc1 : c < 1) (hx : 0 < x) (hy : 0 < y)
    (hs : x ^ 2 + y ^ 2 = 1) :
    let Z := C149.PhysicalHS.cqVectors (k := Fin 2) c
    let βout := C003B.BlockGap.rTr
      ((Z * C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) * Zᴴ) *
        C149.SchurGraph.K
          ((C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).mul_mul_conjTranspose_same Z).isHermitian)
    let βin := C003B.BlockGap.rTr
      (C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) *
        C149.SchurGraph.K
          (C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).isHermitian)
    βout/βin = (1-c^2)/(1-c^2*(y^2-x^2)^2) := by
  intro Z βout βin
  have hOut := witness_output_leakage c x y hc hc1 hx hy hs
  have hIn := witness_input_leakage x y hx hy
  dsimp only at hOut hIn
  dsimp only [βout, βin, Z]
  rw [hOut, hIn, hs]
  have hxy : 2*x^2*y^2 ≠ 0 := by positivity
  field_simp


/-- DRE23's prescribed faithful two-dimensional helper marginal. The
reference and signal share the exact trace-one marginal, and the boundary
leakage ratio equals the source coefficient. -/
theorem prescribed_two_dim_witness (c m M : ℝ) (hc : 0 < c)
    (hc1 : c < 1) (hm : 0 < m) (hmM : m ≤ M)
    (htrace : M + m = 1) :
    let x := Real.sqrt M
    let y := Real.sqrt m
    let Z := C149.PhysicalHS.cqVectors (k := Fin 2) c
    let βout := C003B.BlockGap.rTr
      ((Z * C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) * Zᴴ) *
        C149.SchurGraph.K
          ((C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).mul_mul_conjTranspose_same Z).isHermitian)
    let βin := C003B.BlockGap.rTr
      (C149.PhysicalHS.reference (signalBlock x y) (signalBlock x y) *
        C149.SchurGraph.K
          (C149.PhysicalHS.reference_posSemidef (refA_psd x y)
            (refB_psd x y)).isHermitian)
    refA x y + refB x y = marginal x y ∧
    signalBlock x y + signalBlock x y = marginal x y ∧
    (trace (marginal x y)).re=1 ∧
    βout/βin=(1-c^2)/(1-c^2*((M-m)/(M+m))^2) := by
  intro x y Z βout βin
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hx : 0 < x := Real.sqrt_pos.2 hM
  have hy : 0 < y := Real.sqrt_pos.2 hm
  have hs : x^2+y^2=1 := by
    dsimp only [x,y]
    rw [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le, htrace]
  refine ⟨reference_sum x y, ?_, ?_, ?_⟩
  · simp only [signalBlock]
    module
  · rw [marginal_trace x y, hs]
  · have h := witness_leakage_ratio_exact c x y hc hc1 hx hy hs
    dsimp only at h
    change βout/βin=(1-c^2)/(1-c^2*((M-m)/(M+m))^2)
    rw [h]
    have hx2 : x^2=M := Real.sq_sqrt hM.le
    have hy2 : y^2=m := Real.sq_sqrt hm.le
    rw [hx2, hy2, htrace]
    ring



end C149.BoundaryOutputSharp
