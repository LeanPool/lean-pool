/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryOutputSharp

/-! # Boundary leakage for an extreme eigenspace with a faithful complement -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.BoundaryComplement
open C149.PhysicalHS C149.BoundarySharpness

variable {r : Type*} [Fintype r] [DecidableEq r]
/-- The helper formed by the two extreme eigenspaces and the complement. -/
abbrev H (r : Type*) := Fin 2 ⊕ r

/-- A normalized extreme-eigenspace slice with physical mass t, completed by
a strictly positive diagonal helper block E. The two reference blocks have
the same faithful complement E/2, exactly as in DRE23 Section 3. -/
def upperBlock (t u v : ℝ) (E : Matrix r r ℂ) : Matrix (H r) (H r) ℂ :=
  fromBlocks (t • refA u v) 0 0 ((1/2 : ℝ) • E)

/-- The second reference block with the same faithful complement. -/
def lowerBlock (t u v : ℝ) (E : Matrix r r ℂ) : Matrix (H r) (H r) ℂ :=
  fromBlocks (t • refB u v) 0 0 ((1/2 : ℝ) • E)

/-- The common signal block with the same faithful complement. -/
def signalBlock (t u v : ℝ) (E : Matrix r r ℂ) : Matrix (H r) (H r) ℂ :=
  fromBlocks (t • C149.BoundarySharpness.signalBlock u v) 0 0 ((1/2 : ℝ) • E)

/-- The shared helper marginal combining the extreme slice and its complement. -/
def marginal (t u v : ℝ) (E : Matrix r r ℂ) : Matrix (H r) (H r) ℂ :=
  fromBlocks (t • C149.BoundarySharpness.marginal u v) 0 0 E

omit [Fintype r] [DecidableEq r] in
theorem common_marginal (t u v : ℝ) (E : Matrix r r ℂ) :
    upperBlock t u v E + lowerBlock t u v E = marginal t u v E ∧
    signalBlock t u v E + signalBlock t u v E = marginal t u v E := by
  constructor
  · simp only [upperBlock,lowerBlock,marginal,Matrix.fromBlocks_add,
      zero_add]
    congr 1
    · rw [← smul_add, reference_sum]
    · module
  · simp only [signalBlock,marginal,Matrix.fromBlocks_add,zero_add]
    congr 1
    · simp [C149.BoundarySharpness.signalBlock]
      module
    · module

omit [Fintype r] [DecidableEq r] in
theorem upper_psd [Finite r] (t u v : ℝ) (ht : 0 < t) (E : Matrix r r ℂ)
    (hE : E.PosDef) : (upperBlock t u v E).PosSemidef := by
  classical
  let _ := Fintype.ofFinite r
  let D : Matrix r r ℂ := (1/2 : ℝ) • E
  have hD : D.PosDef := hE.smul (by norm_num)
  let _ := hD.isUnit.invertible
  have hA : (t • refA u v).PosSemidef := (refA_psd u v).smul ht.le
  have h := (Matrix.PosDef.fromBlocks₂₂ (t • refA u v)
    (0 : Matrix (Fin 2) r ℂ) hD).mpr
      (by simpa using hA)
  simpa [upperBlock,D] using h

omit [Fintype r] [DecidableEq r] in
theorem lower_psd [Finite r] (t u v : ℝ) (ht : 0 < t) (E : Matrix r r ℂ)
    (hE : E.PosDef) : (lowerBlock t u v E).PosSemidef := by
  classical
  let _ := Fintype.ofFinite r
  let D : Matrix r r ℂ := (1/2 : ℝ) • E
  have hD : D.PosDef := hE.smul (by norm_num)
  let _ := hD.isUnit.invertible
  have hB : (t • refB u v).PosSemidef := (refB_psd u v).smul ht.le
  have h := (Matrix.PosDef.fromBlocks₂₂ (t • refB u v)
    (0 : Matrix (Fin 2) r ℂ) hD).mpr
      (by simpa using hB)
  simpa [lowerBlock,D] using h

omit [Fintype r] [DecidableEq r] in
theorem signal_pd [Finite r] (t u v : ℝ) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (E : Matrix r r ℂ) (hE : E.PosDef) :
    (signalBlock t u v E).PosDef := by
  classical
  let _ := Fintype.ofFinite r
  have hm : (C149.BoundarySharpness.marginal u v).PosDef := by
    have hdiag : C149.BoundarySharpness.marginal u v =
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((u^2 : ℝ) : ℂ) else ((v^2 : ℝ) : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C149.BoundarySharpness.marginal, Matrix.diagonal]
    rw [hdiag]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · simpa using (show (0:ℂ) < ((u^2:ℝ):ℂ) from by exact_mod_cast sq_pos_of_pos hu)
    · simpa using (show (0:ℂ) < ((v^2:ℝ):ℂ) from by exact_mod_cast sq_pos_of_pos hv)
  have hM : (t • C149.BoundarySharpness.signalBlock u v).PosDef := by
    have h := hm.smul (show (0:ℝ) < t*(1/2) by positivity)
    simpa [C149.BoundarySharpness.signalBlock,smul_smul] using h
  have hD : ((1/2 : ℝ) • E).PosDef := hE.smul (by norm_num)
  let _ := hD.isUnit.invertible
  have hp : (fromBlocks (t • C149.BoundarySharpness.signalBlock u v) 0 0
      ((1/2 : ℝ) • E)).PosSemidef := by
    simpa using (Matrix.PosDef.fromBlocks₂₂
      (t • C149.BoundarySharpness.signalBlock u v)
      (0 : Matrix (Fin 2) r ℂ) hD).mpr (by simpa using hM.posSemidef)
  exact hp.posDef_iff_isUnit.mpr
    (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hM.isUnit,hD.isUnit⟩)

/-- The first extreme-slice kernel projection extended by zero. -/
def plusKernel (u v : ℝ) : Matrix (H r) (H r) ℂ :=
  fromBlocks (kerPlusProj u v) 0 0 0

/-- The second extreme-slice kernel projection extended by zero. -/
def minusKernel (u v : ℝ) : Matrix (H r) (H r) ℂ :=
  fromBlocks (kerMinusProj u v) 0 0 0

/-- A strictly positive complement contributes no kernel directions. -/
theorem kernel_with_positive_complement
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {X : Matrix a a ℂ} {Y : Matrix b b ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    C149.SchurGraph.K
      (show (fromBlocks X (0 : Matrix a b ℂ) 0 Y).IsHermitian from
        (by
          change (fromBlocks X (0 : Matrix a b ℂ) 0 Y)ᴴ = _
          simp [fromBlocks_conjTranspose,hX.isHermitian.eq,hY.isHermitian.eq]))
      = fromBlocks (C149.SchurGraph.K hX.isHermitian) 0 0 0 := by
  let F : Matrix (a ⊕ b) (a ⊕ b) ℂ := fromBlocks X 0 0 Y
  let P : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
    fromBlocks (C149.SchurGraph.K hX.isHermitian) 0 0 0
  have hF : F.IsHermitian := by
    change Fᴴ = F
    simp [F,fromBlocks_conjTranspose,hX.isHermitian.eq,hY.isHermitian.eq]
  have hP : P.IsHermitian := by
    change Pᴴ = P
    simp [P,fromBlocks_conjTranspose,C149.SchurGraph.K_hermitian]
  have hFP : F*P=0 := by
    simp [F,P,fromBlocks_multiply,C149.SchurGraph.F_mul_K]
  have hfix (z : a ⊕ b → ℂ) (hz : F *ᵥ z = 0) : P *ᵥ z = z := by
    have hXz : X *ᵥ (z ∘ Sum.inl) = 0 := by
      funext i
      have hi := congrFun hz (.inl i)
      simpa [F,Matrix.fromBlocks_mulVec] using hi
    have hYz : Y *ᵥ (z ∘ Sum.inr) = 0 := by
      funext i
      have hi := congrFun hz (.inr i)
      simpa [F,Matrix.fromBlocks_mulVec] using hi
    have hzr : z ∘ Sum.inr = 0 := hY.mulVec_injective (by simpa using hYz)
    have hK := C149.SchurGraph.K_fixes_kernel hX.isHermitian (z ∘ Sum.inl) hXz
    funext i
    cases i with
    | inl i =>
      have hi := congrFun hK i
      simpa [P,Matrix.fromBlocks_mulVec] using hi
    | inr i =>
      have hi := congrFun hzr i
      simpa [P,Matrix.fromBlocks_mulVec] using hi.symm
  have h := C149.BoundaryGeometry.kernel_projection_unique hF hP hFP hfix
  simpa [F,P] using h

/-- Positive scalar rescaling leaves the spectral kernel projection unchanged. -/
theorem kernel_positive_smul
    {a : Type*} [Fintype a] [DecidableEq a]
    {X : Matrix a a ℂ} (hX : X.PosSemidef) (t : ℝ) (ht : 0 < t) :
    C149.SchurGraph.K ((hX.smul ht.le).isHermitian) =
      C149.SchurGraph.K hX.isHermitian := by
  let P := C149.SchurGraph.K hX.isHermitian
  have hP : P.IsHermitian := C149.SchurGraph.K_hermitian _
  have hFP : t • X * P = 0 := by
    rw [Matrix.smul_mul, show X*P=0 from C149.SchurGraph.F_mul_K hX.isHermitian]
    simp
  have hfix (z : a → ℂ) (hz : (t • X) *ᵥ z = 0) : P *ᵥ z = z := by
    have hXz : X *ᵥ z = 0 := by
      have h := hz
      rw [Matrix.smul_mulVec] at h
      exact (smul_eq_zero.mp h).resolve_left (ne_of_gt ht)
    exact C149.SchurGraph.K_fixes_kernel hX.isHermitian z hXz
  exact C149.BoundaryGeometry.kernel_projection_unique
    (hX.smul ht.le).isHermitian hP hFP hfix

theorem upper_kernel (t u v : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (E : Matrix r r ℂ) (hE : E.PosDef) :
    C149.SchurGraph.K (upper_psd t u v ht E hE).isHermitian = plusKernel u v := by
  have hD : ((1/2 : ℝ) • E).PosDef := hE.smul (by norm_num)
  have hX : (t • refA u v).PosSemidef := (refA_psd u v).smul ht.le
  have h := kernel_with_positive_complement hX hD
  rw [kernel_positive_smul (refA_psd u v) t ht] at h
  rw [refA_spectral_kernel u v hu hv] at h
  simpa [upperBlock,plusKernel] using h

theorem lower_kernel (t u v : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (E : Matrix r r ℂ) (hE : E.PosDef) :
    C149.SchurGraph.K (lower_psd t u v ht E hE).isHermitian = minusKernel u v := by
  have hD : ((1/2 : ℝ) • E).PosDef := hE.smul (by norm_num)
  have hX : (t • refB u v).PosSemidef := (refB_psd u v).smul ht.le
  have h := kernel_with_positive_complement hX hD
  rw [kernel_positive_smul (refB_psd u v) t ht] at h
  rw [refB_spectral_kernel u v hu hv] at h
  simpa [lowerBlock,minusKernel] using h

/-- Embed a column from the two extreme eigenspaces, with no complement
component. -/
def lifted (W : Matrix (Fin 2) (Fin 1) ℂ) : Matrix (H r) (Fin 1) ℂ :=
  fun i j => match i with
    | .inl a => W a j
    | .inr _ => 0

omit [DecidableEq r] in
theorem lifted_gram (U V : Matrix (Fin 2) (Fin 1) ℂ) :
    (lifted (r:=r) U)ᴴ * lifted V = Uᴴ*V := by
  ext i j
  simp [lifted,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_sum_type]

omit [Fintype r] [DecidableEq r] in
theorem lifted_projection (U : Matrix (Fin 2) (Fin 1) ℂ) :
    lifted (r:=r) U * (lifted (r:=r) U)ᴴ =
      (fromBlocks (U*Uᴴ) 0 0 0 : Matrix (H r) (H r) ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp [lifted,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.fromBlocks]

omit [DecidableEq r] in
theorem lifted_compression (t u v : ℝ) (E : Matrix r r ℂ)
    (U : Matrix (Fin 2) (Fin 1) ℂ) :
    (lifted U)ᴴ * signalBlock t u v E * lifted U =
      t • (Uᴴ * C149.BoundarySharpness.signalBlock u v * U) := by
  ext i j
  simp [lifted,signalBlock,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_sum_type,Fin.sum_univ_succ, Matrix.smul_apply]
  ring

theorem lifted_kernel_columns_projection
    (t u v : ℝ) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hs : u ^ 2 + v ^ 2 = 1) (E : Matrix r r ℂ) (hE : E.PosDef) :
    let U := lifted (r:=r) (kerPlusCol u v)
    let V := lifted (r:=r) (kerMinusCol u v)
    let H := C149.DualGram.helperColumns U V
    H*Hᴴ = C149.SchurGraph.K
      (C149.PhysicalHS.reference_posSemidef
        (upper_psd t u v ht E hE) (lower_psd t u v ht E hE)).isHermitian := by
  intro U V H
  rw [C149.BoundaryGeometry.reference_kernel_blocks
    (upperBlock t u v E) (lowerBlock t u v E)
    (upper_psd t u v ht E hE) (lower_psd t u v ht E hE)]
  rw [upper_kernel t u v ht hu hv E hE,lower_kernel t u v ht hu hv E hE]
  simp only [H,C149.DualGram.helperColumns,C149.PhysicalHS.reference,
    fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [lifted_projection (kerPlusCol u v),
    lifted_projection (kerMinusCol u v)]
  simp [plusKernel,minusKernel,kerPlusProj,kerMinusProj,hs]

omit [DecidableEq r] in
theorem lifted_reference_zero
    (t u v : ℝ) (E : Matrix r r ℂ) :
    let U := lifted (r:=r) (kerPlusCol u v)
    let V := lifted (r:=r) (kerMinusCol u v)
    C149.PhysicalHS.reference (upperBlock t u v E) (lowerBlock t u v E) *
      C149.DualGram.helperColumns U V = 0 := by
  intro U V
  ext i j
  cases i with
  | inl a =>
    cases a with
    | inl a =>
      fin_cases a <;> cases j <;>
        simp [U,V,upperBlock,lowerBlock,C149.PhysicalHS.reference,
          C149.DualGram.helperColumns,lifted,Matrix.mul_apply,
          Fintype.sum_sum_type,refA,plusCol,kerPlusCol,
          Fin.sum_univ_succ] <;> ring
    | inr a =>
      cases j <;>
        simp [U,V,upperBlock,lowerBlock,C149.PhysicalHS.reference,
          C149.DualGram.helperColumns,lifted,Matrix.mul_apply,
          Fintype.sum_sum_type]
  | inr a =>
    cases a with
    | inl a =>
      fin_cases a <;> cases j <;>
        simp [U,V,upperBlock,lowerBlock,C149.PhysicalHS.reference,
          C149.DualGram.helperColumns,lifted,Matrix.mul_apply,
          Fintype.sum_sum_type,refB,minusCol,kerMinusCol,
          Fin.sum_univ_succ] <;> ring
    | inr a =>
      cases j <;>
        simp [U,V,upperBlock,lowerBlock,C149.PhysicalHS.reference,
          C149.DualGram.helperColumns,lifted,Matrix.mul_apply,
          Fintype.sum_sum_type]

omit [DecidableEq r] in
theorem lifted_columns_isometry (u v : ℝ) (hs : u ^ 2 + v ^ 2 = 1) :
    let U := lifted (r:=r) (kerPlusCol u v)
    let V := lifted (r:=r) (kerMinusCol u v)
    let H := C149.DualGram.helperColumns U V
    Hᴴ*H = 1 := by
  intro U V H
  have hU : Uᴴ*U=1 := by
    rw [lifted_gram,(kernel_norms u v).1,hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hV : Vᴴ*V=1 := by
    rw [lifted_gram,(kernel_norms u v).2,hs]
    ext i j; fin_cases i; fin_cases j; simp
  simp [H,C149.DualGram.helperColumns,fromBlocks_conjTranspose,
    fromBlocks_multiply,hU,hV,← Matrix.fromBlocks_one]

theorem output_kernel
    (c t u v : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hs : u ^ 2 + v ^ 2 = 1)
    (E : Matrix r r ℂ) (hE : E.PosDef) :
    let _A := upperBlock t u v E
    let _B := lowerBlock t u v E
    let U := lifted (r:=r) (kerPlusCol u v)
    let V := lifted (r:=r) (kerMinusCol u v)
    let Z := cqVectors (k:=H r) c
    C149.SchurGraph.K
      ((reference_posSemidef (upper_psd t u v ht E hE)
        (lower_psd t u v ht E hE)).mul_mul_conjTranspose_same Z).isHermitian
      = C149.ThresholdMass.rangeProjection
          (C149.DualGram.dualColumns Z U V) := by
  intro A B U V Z
  let Hc := C149.DualGram.helperColumns U V
  have hU : Uᴴ*U=1 := by
    rw [lifted_gram,(kernel_norms u v).1,hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hV : Vᴴ*V=1 := by
    rw [lifted_gram,(kernel_norms u v).2,hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hQ : Uᴴ*V=!![((v^2-u^2 : ℝ) : ℂ)] := by
    rw [lifted_gram]
    exact kernel_overlap u v
  have hqorder : (Uᴴ*V)*(Uᴴ*V)ᴴ ≤ (v^2-u^2)^2 •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply le_of_eq
    rw [hQ]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pow_two]
  have hG := C149.ThresholdMass.physical_dual_gram_isUnit
    c (v^2-u^2) hc.le hc1 U V hU hV
    (C149.BoundaryOutputSharp.witness_den_pos c u v hc hc1 hs) hqorder
  have hS : (reference A B).PosSemidef :=
    reference_posSemidef (upper_psd t u v ht E hE) (lower_psd t u v ht E hE)
  have hZ : IsUnit Z := cqVectors_isUnit hc.le hc1
  have h := C149.BoundaryGeometry.congruence_kernel_projection
    (reference A B) hS Z hZ Hc
    (lifted_reference_zero t u v E)
    (lifted_kernel_columns_projection t u v ht hu hv hs E hE) hG
  simpa only [Hc,C149.DualGram.dualColumns] using h

/-- The faithful complement carries no input zero-kernel mass. The actual
input leakage is the extreme-slice mass t times the accepted qubit leakage. -/
theorem input_leakage
    (t u v : ℝ) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hs : u ^ 2 + v ^ 2 = 1) (E : Matrix r r ℂ) (hE : E.PosDef) :
    let _A := upperBlock t u v E
    let _B := lowerBlock t u v E
    let C := signalBlock t u v E
    C003B.BlockGap.rTr
      (reference C C * C149.SchurGraph.K
        (reference_posSemidef (upper_psd t u v ht E hE)
          (lower_psd t u v ht E hE)).isHermitian) =
      t * (2*u^2*v^2) := by
  intro _ _ C
  rw [C149.BoundaryGeometry.reference_kernel_blocks
    (upperBlock t u v E) (lowerBlock t u v E)
    (upper_psd t u v ht E hE) (lower_psd t u v ht E hE)]
  rw [upper_kernel t u v ht hu hv E hE,
    lower_kernel t u v ht hu hv E hE]
  simp only [reference,fromBlocks_multiply,C003B.BlockGap.rTr_fromBlocks,
    mul_zero,zero_mul,add_zero,zero_add]
  have hp := C149.BoundarySharpness.leakage_plus u v hu hv
  have hm := C149.BoundarySharpness.leakage_minus u v hu hv
  simp only [C, signalBlock, plusKernel, minusKernel, fromBlocks_multiply,
    C003B.BlockGap.rTr_fromBlocks, C003B.BlockGap.rTr_smul, Matrix.smul_mul,
    Matrix.mul_zero, add_zero]
  change C003B.BlockGap.rTr
    (C149.BoundarySharpness.signalBlock u v * kerPlusProj u v) = _ at hp
  change C003B.BlockGap.rTr
    (C149.BoundarySharpness.signalBlock u v * kerMinusProj u v) = _ at hm
  rw [hp,hm,hs]
  simp [C003B.BlockGap.rTr]
  ring

theorem output_leakage
    (c t u v : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hs : u ^ 2 + v ^ 2 = 1) (E : Matrix r r ℂ) (hE : E.PosDef) :
    let _A := upperBlock t u v E
    let _B := lowerBlock t u v E
    let C := signalBlock t u v E
    let Z := cqVectors (k:=H r) c
    C003B.BlockGap.rTr
      ((Z * reference C C * Zᴴ) * C149.SchurGraph.K
        ((reference_posSemidef (upper_psd t u v ht E hE)
          (lower_psd t u v ht E hE)).mul_mul_conjTranspose_same Z).isHermitian) =
      t * ((1-c^2)/(1-c^2*(v^2-u^2)^2)) * (2*u^2*v^2) := by
  intro _ _ C Z
  let U := lifted (r:=r) (kerPlusCol u v)
  let V := lifted (r:=r) (kerMinusCol u v)
  let Q : Matrix (Fin 1) (Fin 1) ℂ := Uᴴ*V
  let W := C149.DualGram.dualColumns Z U V
  let q : ℝ := v^2-u^2
  have hU : Uᴴ*U=1 := by
    rw [lifted_gram,(kernel_norms u v).1,hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hV : Vᴴ*V=1 := by
    rw [lifted_gram,(kernel_norms u v).2,hs]
    ext i j; fin_cases i; fin_cases j; simp
  have hQ : Q=!![(q:ℂ)] := by
    change Uᴴ*V=!![((v^2-u^2 : ℝ) : ℂ)]
    simpa [U,V,lifted_gram] using kernel_overlap u v
  have hd : 0 < 1-c^2*q^2 :=
    C149.BoundaryOutputSharp.witness_den_pos c u v hc hc1 hs
  have hqorder : Q*Qᴴ ≤ q^2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply le_of_eq
    rw [hQ]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,pow_two]
  have hCore : IsUnit (C149.DualGram.core c Q) :=
    C149.ThresholdMass.core_isUnit_of_overlap_order c q Q hd hqorder
  have ha : 0 < 1-c^2 := by nlinarith
  have hGram : Wᴴ*W = (1-c^2)⁻¹ • C149.DualGram.core c Q :=
    C149.DualGram.cq_dualColumns_gram c hc.le hc1 U V hU hV
  have hGramInv : (Wᴴ*W)⁻¹ =
      (1-c^2) • (C149.DualGram.core c Q)⁻¹ := by
    rw [hGram,C149.PhysicalHS.inv_real_smul hCore (inv_ne_zero ha.ne')]
    simp
  have hcomp : Wᴴ*(Z*reference C C*Zᴴ)*W =
      fromBlocks (Uᴴ*C*U) 0 0 (Vᴴ*C*V) :=
    C149.DualGram.dualColumns_compression Z
      (cqVectors_isUnit hc.le hc1) U V C C
  have hweights : Uᴴ*C*U = t • !![((u^2*v^2 : ℝ) : ℂ)] ∧
      Vᴴ*C*V = t • !![((u^2*v^2 : ℝ) : ℂ)] := by
    constructor
    · simpa [C] using (lifted_compression t u v E (kerPlusCol u v)).trans
        (congrArg (t • ·) (kernel_signal_weights u v).1)
    · simpa [C] using (lifted_compression t u v E (kerMinusCol u v)).trans
        (congrArg (t • ·) (kernel_signal_weights u v).2)
  have hdiag := C149.BoundaryOutputSharp.scalar_core_inverse_diagonals c q hd
  dsimp only at hdiag
  rw [output_kernel c t u v hc hc1 ht hu hv hs E hE]
  change C003B.BlockGap.rTr
      ((Z*reference C C*Zᴴ)*C149.ThresholdMass.rangeProjection W) = _
  rw [C149.ThresholdMass.rangeProjection_trace,hcomp,hGramInv]
  simp only [Matrix.mul_smul,C003B.BlockGap.rTr_smul]
  rw [hweights.1,hweights.2,hQ]
  rw [C149.DualGram.block_diagonal_trace]
  rw [hdiag.1,hdiag.2]
  simp only [Matrix.mul_smul,Matrix.mul_one,C003B.BlockGap.rTr_smul]
  have hw : C003B.BlockGap.rTr (!![((u^2*v^2 : ℝ) : ℂ)]) =
      u^2*v^2 := by
    simp [C003B.BlockGap.rTr, Matrix.trace, -Complex.ofReal_pow, -Complex.ofReal_mul]
  rw [hw]
  ring

/-- The physical fixed-endpoint CFC Umegaki ratio of the genuine
extreme-eigenspace-plus-faithful-complement witness. The trace-one helper
normalization is explicit; no leakage or ratio equality is assumed. -/
theorem direct_sum_boundary_ratio
    (c t u v : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hs : u ^ 2 + v ^ 2 = 1) (E : Matrix r r ℂ) (hE : E.PosDef)
    (htrace : (trace (marginal t u v E)).re = 1) :
    let A := upperBlock t u v E
    let B := lowerBlock t u v E
    let C := signalBlock t u v E
    let R := reference C C
    let S := reference A B
    let Z := cqVectors (k:=H r) c
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosDef ∧
    A+B=marginal t u v E ∧ C+C=marginal t u v E ∧
    (trace (marginal t u v E)).re=1 ∧
    Tendsto (fun ε : ℝ =>
      C003B.QuantumEntropy.quantumRelEntropy
        ((1-ε) • (Z*R*Zᴴ)+ε • (Z*R*Zᴴ))
        ((1-ε) • (Z*S*Zᴴ)+ε • (Z*R*Zᴴ)) /
      C003B.QuantumEntropy.quantumRelEntropy
        ((1-ε) • R+ε • R) ((1-ε) • S+ε • R))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((1-c^2)/(1-c^2*(v^2-u^2)^2))) := by
  intro A B C R S Z
  have hA : A.PosSemidef := upper_psd t u v ht E hE
  have hB : B.PosSemidef := lower_psd t u v ht E hE
  have hC : C.PosDef := signal_pd t u v ht hu hv E hE
  have hS : S.PosSemidef := reference_posSemidef hA hB
  have hR : R.PosDef := reference_posDef hC hC
  have hSO : (Z*S*Zᴴ).PosSemidef := hS.mul_mul_conjTranspose_same Z
  have hRO : (Z*R*Zᴴ).PosDef := cqOutput_posDef hR hc.le hc1
  have hIn := input_leakage t u v ht hu hv hs E hE
  have hOut := output_leakage c t u v hc hc1 ht hu hv hs E hE
  dsimp only at hIn hOut
  have hβ : 0 < C003B.BlockGap.rTr
      (R*C149.SchurGraph.K hS.isHermitian) := by
    rw [hIn]
    positivity
  have hratio := C149.BoundaryRatio.ratio_of_log_coefficients
    (fun ε => C003B.QuantumEntropy.quantumRelEntropy
      ((1-ε) • (Z*R*Zᴴ)+ε • (Z*R*Zᴴ))
      ((1-ε) • (Z*S*Zᴴ)+ε • (Z*R*Zᴴ)))
    (fun ε => C003B.QuantumEntropy.quantumRelEntropy
      ((1-ε) • R+ε • R) ((1-ε) • S+ε • R))
    (C003B.BlockGap.rTr ((Z*R*Zᴴ)*C149.SchurGraph.K hSO.isHermitian))
    (C003B.BlockGap.rTr (R*C149.SchurGraph.K hS.isHermitian))
    hβ (C149.FixedBoundaryLog.fixed_convex_log_coefficient hSO hRO.posSemidef hRO)
    (C149.FixedBoundaryLog.fixed_convex_log_coefficient hS hR.posSemidef hR)
  refine ⟨hA,hB,hC,(common_marginal t u v E).1,
    (common_marginal t u v E).2,htrace,?_⟩
  rw [hIn,hOut] at hratio
  have hmass : t*(2*u^2*v^2) ≠ 0 := by positivity
  have hquot :
      (t*((1-c^2)/(1-c^2*(v^2-u^2)^2))*(2*u^2*v^2)) /
          (t*(2*u^2*v^2)) =
        (1-c^2)/(1-c^2*(v^2-u^2)^2) := by
    field_simp [hmass]
  rw [hquot] at hratio
  exact hratio


end C149.BoundaryComplement
