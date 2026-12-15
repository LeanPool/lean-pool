/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ThresholdFloor
public import LeanPool.C149.C149.SpectralGapCQ
public import LeanPool.C149.C149.SupportedSchurGraph

/-! # Boundary projection geometry

Identify the spectral kernel projection and the geometry of the limiting blocks.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.BoundaryGeometry

variable {n m : Type*} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- An orthogonal projector is the spectral kernel projection if its range is
exactly the kernel.  No rank or dimension argument is needed. -/
theorem kernel_projection_unique {F P : Matrix n n ℂ}
    (hF : F.IsHermitian) (hP : P.IsHermitian)
    (hFP : F * P = 0)
    (hfix : ∀ x : n → ℂ, F *ᵥ x = 0 → P *ᵥ x = x) :
    C149.SchurGraph.K hF = P := by
  have hKP : C149.SchurGraph.K hF * P = P := by
    ext i j
    have hz : F *ᵥ P.col j = 0 := by
      rw [← Matrix.col_mul_eq_mulVec_col, hFP]
      funext a
      rfl
    have hh := C149.SchurGraph.K_fixes_kernel hF (P.col j) hz
    exact congrFun hh i
  have hPK : P * C149.SchurGraph.K hF = C149.SchurGraph.K hF := by
    ext i j
    have hz : F *ᵥ (C149.SchurGraph.K hF).col j = 0 := by
      rw [← Matrix.col_mul_eq_mulVec_col, C149.SchurGraph.F_mul_K]
      funext a
      rfl
    exact congrFun (hfix _ hz) i
  have hKP' : C149.SchurGraph.K hF * P = C149.SchurGraph.K hF := by
    have hh := congrArg Matrix.conjTranspose hPK
    simpa only [conjTranspose_mul, hP.eq, C149.SchurGraph.K_hermitian] using hh
  exact hKP'.symm.trans hKP

/-- At threshold zero, a positive block's low spectral projection is its
exact kernel projection, with zero eigenvalues included. -/
theorem zero_cutoff_eq_kernel {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    C149.SpectralGap.lowSpectralProjection hA.isHermitian 0 =
      C149.SchurGraph.K hA.isHermitian := by
  unfold C149.SpectralGap.lowSpectralProjection
    C003B.BlockGap.spectralProjection C149.SchurGraph.K
  congr 1
  ext i j
  have hz (x : n) : (hA.isHermitian.eigenvalues x ≤ 0) ↔
      hA.isHermitian.eigenvalues x = 0 := by
    constructor
    · intro hx
      exact le_antisymm hx (hA.eigenvalues_nonneg x)
    · intro hx
      simp [hx]
  simp [hz]

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The spectral kernel of the block-diagonal pinched input is exactly the
direct sum of the two block kernel projectors. -/
theorem reference_kernel_blocks
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    C149.SchurGraph.K
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian =
    C149.PhysicalHS.reference
      (C149.SchurGraph.K hA.isHermitian)
      (C149.SchurGraph.K hB.isHermitian) := by
  let S : Matrix (k ⊕ k) (k ⊕ k) ℂ := C149.PhysicalHS.reference A B
  let P : Matrix (k ⊕ k) (k ⊕ k) ℂ :=
    C149.PhysicalHS.reference
      (C149.SchurGraph.K hA.isHermitian)
      (C149.SchurGraph.K hB.isHermitian)
  have hP : P.IsHermitian :=
    C149.PhysicalHS.reference_isHermitian _ _
      (C149.SchurGraph.K_posSemidef hA.isHermitian).isHermitian
      (C149.SchurGraph.K_posSemidef hB.isHermitian).isHermitian
  have hSP : S * P = 0 := by
    simp [S, P, C149.PhysicalHS.reference, fromBlocks_multiply,
      C149.SchurGraph.F_mul_K]
  have hfix (x : k ⊕ k → ℂ) (hx : S *ᵥ x = 0) : P *ᵥ x = x := by
    have hAx : A *ᵥ (x ∘ Sum.inl) = 0 := by
      funext i
      have hi := congrFun hx (Sum.inl i)
      simpa [S, C149.PhysicalHS.reference,
        Matrix.fromBlocks_mulVec] using hi
    have hBx : B *ᵥ (x ∘ Sum.inr) = 0 := by
      funext i
      have hi := congrFun hx (Sum.inr i)
      simpa [S, C149.PhysicalHS.reference,
        Matrix.fromBlocks_mulVec] using hi
    have hKA := C149.SchurGraph.K_fixes_kernel hA.isHermitian
      (x ∘ Sum.inl) hAx
    have hKB := C149.SchurGraph.K_fixes_kernel hB.isHermitian
      (x ∘ Sum.inr) hBx
    funext i
    cases i with
    | inl i =>
      have hh := congrFun hKA i
      simpa [P, C149.PhysicalHS.reference,
        Matrix.fromBlocks_mulVec] using hh
    | inr i =>
      have hh := congrFun hKB i
      simpa [P, C149.PhysicalHS.reference,
        Matrix.fromBlocks_mulVec] using hh
  exact kernel_projection_unique
    (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian
    hP hSP hfix

/-- The actual zero-eigenvector columns of each positive block form a full
orthonormal basis of the pinched input kernel, including empty kernels. -/
theorem actual_input_zero_kernel_columns
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian 0
    let V := C149.CrossNorm.lowColumns hB.isHermitian 0
    C149.ThresholdMass.inputProjection U V =
      C149.SchurGraph.K
        (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian := by
  intro U V
  rw [C149.ThresholdFloor.actual_input_projection_blocks A B hA hB 0,
    zero_cutoff_eq_kernel hA, zero_cutoff_eq_kernel hB]
  exact (reference_kernel_blocks A B hA hB).symm

/-- The inverse-adjoint image of a full column basis for the input kernel is
exactly the physical output kernel of an invertible congruence. -/
theorem congruence_kernel_projection
    (S : Matrix n n ℂ) (hS : S.PosSemidef)
    (Z : Matrix n n ℂ) (hZ : IsUnit Z)
    (U : Matrix n m ℂ)
    (hSU : S * U = 0)
    (hUK : U * Uᴴ = C149.SchurGraph.K hS.isHermitian)
    (hG : IsUnit (((Zᴴ)⁻¹ * U)ᴴ * ((Zᴴ)⁻¹ * U))) :
    C149.SchurGraph.K (hS.mul_mul_conjTranspose_same Z).isHermitian =
      C149.ThresholdMass.rangeProjection ((Zᴴ)⁻¹ * U) := by
  let D : Matrix n n ℂ := (Zᴴ)⁻¹
  let W : Matrix n m ℂ := D * U
  let T : Matrix n n ℂ := Z * S * Zᴴ
  let P : Matrix n n ℂ := C149.ThresholdMass.rangeProjection W
  have hDinv : D * Zᴴ = 1 :=
    C149.SpectralGapCQ.inverseAdjoint_mul hZ
  have hZD : Zᴴ * D = 1 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose Z).mpr hZ)
    exact Matrix.mul_nonsing_inv _ hu
  have hTW : T * W = 0 := by
    dsimp [T, W]
    calc
      Z * S * Zᴴ * (D * U) = Z * (S * ((Zᴴ * D) * U)) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [hZD]
        simpa using congrArg (fun X : Matrix n m ℂ => Z*X) hSU
  have hTP : T * P = 0 := by
    calc
      T * P = (T*W) * (Wᴴ*W)⁻¹ * Wᴴ := by
        simp only [P, C149.ThresholdMass.rangeProjection, Matrix.mul_assoc]
      _ = 0 := by rw [hTW]; simp
  have hPW : P * W = W := by
    have hh := C149.ThresholdMass.rangeProjection_contains W hG
    change (1-P)*W=0 at hh
    exact (show W = P * W by
      simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using hh).symm
  have hfix (x : n → ℂ) (hx : T *ᵥ x = 0) : P *ᵥ x = x := by
    have hSx : S *ᵥ (Zᴴ *ᵥ x) = 0 := by
      have hh := congrArg (fun y => Z⁻¹ *ᵥ y) hx
      have hZi : Z⁻¹ * Z = 1 := by
        have hu := (Matrix.isUnit_iff_isUnit_det _).mp hZ
        exact Matrix.nonsing_inv_mul _ hu
      simpa only [T, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        hZi, one_mul, Matrix.mulVec_zero] using hh
    have hKx := C149.SchurGraph.K_fixes_kernel hS.isHermitian (Zᴴ *ᵥ x) hSx
    have hUx : (U * Uᴴ) *ᵥ (Zᴴ *ᵥ x) = Zᴴ *ᵥ x := by
      rw [hUK]
      exact hKx
    have hxW : W *ᵥ (Uᴴ *ᵥ (Zᴴ *ᵥ x)) = x := by
      calc
        W *ᵥ (Uᴴ *ᵥ (Zᴴ *ᵥ x)) = D *ᵥ ((U*Uᴴ) *ᵥ (Zᴴ*ᵥ x)) := by
          simp only [W, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = D *ᵥ (Zᴴ *ᵥ x) := by rw [hUx]
        _ = x := by rw [Matrix.mulVec_mulVec, hDinv, Matrix.one_mulVec]
    calc
      P *ᵥ x = P *ᵥ (W *ᵥ (Uᴴ *ᵥ (Zᴴ *ᵥ x))) := by rw [hxW]
      _ = W *ᵥ (Uᴴ *ᵥ (Zᴴ *ᵥ x)) := by
        rw [Matrix.mulVec_mulVec, hPW]
      _ = x := hxW
  exact kernel_projection_unique
    (hS.mul_mul_conjTranspose_same Z).isHermitian
    (C149.ThresholdMass.rangeProjection_hermitian W) hTP hfix

variable [Nonempty k]

/-- For the literal pure-output CQ matrix, the spectral output kernel is the
dual-column range of the two actual zero-eigenspace bases.  The helper order
provides the strict rectangular Gram bound; no kernel dimension is assumed. -/
theorem cq_output_kernel_eq_dual_range
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian 0
    let V := C149.CrossNorm.lowColumns hB.isHermitian 0
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    C149.SchurGraph.K
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian =
    C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V) := by
  intro U V Z
  let S : Matrix (k ⊕ k) (k ⊕ k) ℂ := C149.PhysicalHS.reference A B
  let H : Matrix (k ⊕ k)
      (C149.CrossNorm.LowIndex hA.isHermitian 0 ⊕
       C149.CrossNorm.LowIndex hB.isHermitian 0) ℂ :=
    C149.DualGram.helperColumns U V
  let q : ℝ := (M-m)/(M+m)
  have hHiso : Hᴴ * H = 1 := by
    simp [H, C149.DualGram.helperColumns, U, V,
      fromBlocks_conjTranspose, fromBlocks_multiply,
      C149.CrossNorm.lowColumns_isometry, ← Matrix.fromBlocks_one]
  have hHK : H*Hᴴ = C149.SchurGraph.K
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian :=
    actual_input_zero_kernel_columns A B hA hB
  have hSH : S * H = 0 := by
    have hfix : (C149.SchurGraph.K
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian) * H = H := by
      rw [← hHK, Matrix.mul_assoc, hHiso]
      simp
    calc
      S*H = S*(C149.SchurGraph.K
          (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian*H) := by rw [hfix]
      _ = 0 := by
        rw [← Matrix.mul_assoc, C149.SchurGraph.F_mul_K]
        simp
  have hOrders := C149.CrossNorm.low_cross_gram_order
    A B hA hB m M 0 hm hmM (le_refl 0) hlo hhi
  have hzero : (0:ℝ) < m/2 := by linarith
  have hd : 0 < 1-c^2*q^2 := by
    simpa [q] using
      C149.CrossNorm.low_cross_denominator_pos c m M 0
        hc hc1 hm hmM (le_refl 0) hzero
  have hOrder₀ : (Uᴴ*V)*(Uᴴ*V)ᴴ ≤ q^2 •
      (1 : Matrix (C149.CrossNorm.LowIndex hA.isHermitian 0)
        (C149.CrossNorm.LowIndex hA.isHermitian 0) ℂ) := by
    simpa [U,V,q] using hOrders.1
  have hG : IsUnit
      ((C149.DualGram.dualColumns Z U V)ᴴ *
        C149.DualGram.dualColumns Z U V) :=
    C149.ThresholdMass.physical_dual_gram_isUnit c q hc.le hc1 U V
      (C149.CrossNorm.lowColumns_isometry hA.isHermitian 0)
      (C149.CrossNorm.lowColumns_isometry hB.isHermitian 0)
      hd hOrder₀
  exact congruence_kernel_projection S
    (C149.PhysicalHS.reference_posSemidef hA hB) Z
    (C149.PhysicalHS.cqVectors_isUnit hc.le hc1) H hSH hHK hG

/-- DRE23 Section 1's physical pinched-endpoint leakage upper bound for the
actual spectral kernel projectors of the input and pure-output CQ reference.
The marginal bounds have the source normalization and cover helper dimension
one and empty kernel sectors. -/
theorem pinched_kernel_leakage_upper
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (A B C D : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hD : D.PosSemidef)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let R := C149.PhysicalHS.reference C D
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    C003B.BlockGap.rTr ((Z*R*Zᴴ) *
      C149.SchurGraph.K
        ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian)
      ≤ ((1-c^2)/(1-c^2*((M-m)/(M+m))^2)) *
        C003B.BlockGap.rTr (R * C149.SchurGraph.K
          (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian) := by
  intro R Z
  let U := C149.CrossNorm.lowColumns hA.isHermitian 0
  let V := C149.CrossNorm.lowColumns hB.isHermitian 0
  have hOut := cq_output_kernel_eq_dual_range c m M hc hc1 hm hmM
    A B hA hB hlo hhi
  have hIn := actual_input_zero_kernel_columns A B hA hB
  have hzero : (0:ℝ) < m/2 := by linarith
  have hMass := C149.ThresholdFloor.actual_low_mass_bound
    c m M 0 hc hc1 hm hmM (le_refl 0) hzero
    A B C D hA hB hC hD hlo hhi
  dsimp only at hOut hIn hMass
  rw [hOut, ← hIn]
  simpa [R,Z,U,V] using hMass


end C149.BoundaryGeometry
