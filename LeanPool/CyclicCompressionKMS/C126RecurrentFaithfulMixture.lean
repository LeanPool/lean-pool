/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# C126: actual recurrent space and finite faithful stationary mixture

The indexing subtype consists of ALL actual PSD trace-one fixed matrices.
Finite-dimensional compactness selects finitely many members of that subtype.
An orthonormal basis of the actual recurrent subspace constructs J; existence
of J or of a faithful stationary mixture is not a premise.

The positive trace-preserving channel hypothesis is stronger than this local
construction needs: once an exactly returned catalyst supplies a fixed density,
complex linearity and the defining properties of the fixed densities suffice.
The physical duality equation is kept explicit in the final interface.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace C126RecurrentFaithfulMixture

/-- Complex square matrices on an index type. -/
abbrev Op (C : Type*) := Matrix C C ℂ

variable {C : Type*} [Fintype C]

/-- The condition that a positive semidefinite trace-one matrix is fixed by the channel. -/
def StationaryDensity (Phi : Op C →ₗ[ℂ] Op C) (rho : Op C) : Prop :=
  rho.PosSemidef ∧ Matrix.trace rho = 1 ∧ Phi rho = rho

/-- The subtype of stationary density matrices for the given channel. -/
abbrev FixedDensity (Phi : Op C →ₗ[ℂ] Op C) :=
  {rho : Op C // StationaryDensity Phi rho}

/-- The join is over all stationary density matrices, including singular ones. -/
noncomputable def recurrent (Phi : Op C →ₗ[ℂ] Op C) :
    Submodule ℂ (C → ℂ) :=
  ⨆ rho : FixedDensity Phi, LinearMap.range rho.val.mulVecLin

/-- Compactness is used on the actual submodule, with actual densities as the
index type. Inserting the given returned catalyst makes the selection nonempty. -/
theorem exists_finite_stationary_spanning
    (Phi : Op C →ₗ[ℂ] Op C) (tau0 : FixedDensity Phi) :
    ∃ s : Finset (FixedDensity Phi), s.Nonempty ∧
      recurrent Phi = ⨆ rho ∈ s, LinearMap.range rho.val.mulVecLin := by
  classical
  have hfg : (recurrent Phi).FG :=
    (Submodule.fg_iff_finiteDimensional (recurrent Phi)).mpr inferInstance
  have hcompact : IsCompactElement (recurrent Phi) :=
    (Submodule.fg_iff_compact (recurrent Phi)).mp hfg
  obtain ⟨s, hs⟩ := hcompact.exists_finset_of_le_iSup
    (fun rho : FixedDensity Phi => LinearMap.range rho.val.mulVecLin) le_rfl
  refine ⟨insert tau0 s, ⟨tau0, Finset.mem_insert_self _ _⟩, ?_⟩
  apply le_antisymm
  · exact hs.trans <| iSup_le fun rho => iSup_le fun hrho =>
      le_iSup_of_le rho <| le_iSup_of_le (Finset.mem_insert_of_mem hrho) le_rfl
  · exact iSup_le fun rho => iSup_le fun _ =>
      le_iSup (fun eta : FixedDensity Phi => LinearMap.range eta.val.mulVecLin) rho

/-- The matrix sum of a finite set of stationary densities. -/
noncomputable def stationarySum {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) : Op C :=
  ∑ rho ∈ s, rho.val

/-- Each selected density has strictly positive weight 1/card(s). -/
noncomputable def mixture {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) : Op C :=
  ((s.card : ℝ)⁻¹) • stationarySum s

theorem mixture_weight_pos {Phi : Op C →ₗ[ℂ] Op C}
    {s : Finset (FixedDensity Phi)} (hs : s.Nonempty) :
    0 < (s.card : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr hs.card_pos)

theorem stationarySum_posSemidef {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) : (stationarySum s).PosSemidef :=
  Matrix.posSemidef_sum s (fun rho _ => rho.property.1)

theorem mixture_posSemidef {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) : (mixture s).PosSemidef := by
  exact (stationarySum_posSemidef s).smul
    (inv_nonneg.mpr (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card))

theorem stationarySum_trace {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) :
    Matrix.trace (stationarySum s) = (s.card : ℂ) := by
  classical
  simp only [stationarySum, Matrix.trace_sum]
  simp only [show ∀ rho : FixedDensity Phi, Matrix.trace rho.val = 1
    from fun rho => rho.property.2.1]
  simp

theorem mixture_trace_one {Phi : Op C →ₗ[ℂ] Op C}
    {s : Finset (FixedDensity Phi)} (hs : s.Nonempty) :
    Matrix.trace (mixture s) = 1 := by
  rw [mixture, Matrix.trace_smul, stationarySum_trace]
  rw [RCLike.real_smul_eq_coe_mul]
  exact_mod_cast (inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr hs.card_ne_zero : (s.card : ℝ) ≠ 0))

theorem stationarySum_fixed {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) : Phi (stationarySum s) = stationarySum s := by
  classical
  simp only [stationarySum, map_sum]
  exact Finset.sum_congr rfl fun rho _ => rho.property.2.2

theorem mixture_fixed {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) : Phi (mixture s) = mixture s := by
  rw [mixture, LinearMap.map_smul_of_tower, stationarySum_fixed]

/-- A zero quadratic form of a finite PSD sum forces every selected quadratic
form to vanish. This is the exact kernel-of-sum/intersection step. -/
theorem selected_kernels_of_sum_kernel {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) (x : C → ℂ)
    (hx : stationarySum s *ᵥ x = 0) :
    ∀ rho ∈ s, rho.val *ᵥ x = 0 := by
  classical
  have hq : (∑ rho ∈ s, star x ⬝ᵥ (rho.val *ᵥ x)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec]
    change star x ⬝ᵥ (stationarySum s *ᵥ x) = 0
    rw [hx, dotProduct_zero]
  have hnonneg : ∀ rho ∈ s, 0 ≤ star x ⬝ᵥ (rho.val *ᵥ x) :=
    fun rho _ => rho.property.1.dotProduct_mulVec_nonneg x
  intro rho hrho
  exact rho.property.1.dotProduct_mulVec_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hq rho hrho)

/-- The finite selected ranges span S, so a vector of S annihilated by their
sum is orthogonal to itself. The annihilator is a concrete linear-map kernel. -/
theorem sum_kernel_on_recurrent_is_zero {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi))
    (hspan : recurrent Phi = ⨆ rho ∈ s, LinearMap.range rho.val.mulVecLin)
    (x : C → ℂ) (hx : x ∈ recurrent Phi)
    (hsum : stationarySum s *ᵥ x = 0) : x = 0 := by
  classical
  have hker := selected_kernels_of_sum_kernel s x hsum
  let ell : (C → ℂ) →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ (star x)
  have hle : recurrent Phi ≤ LinearMap.ker ell := by
    rw [hspan]
    refine iSup_le fun rho => iSup_le fun hrho => ?_
    rintro y ⟨z, rfl⟩
    change star x ⬝ᵥ (rho.val *ᵥ z) = 0
    apply star_eq_zero.mp
    rw [rho.property.1.isHermitian.star_dotProduct_mulVec_comm x z,
      hker rho hrho, dotProduct_zero]
  have hself : star x ⬝ᵥ x = 0 := hle hx
  exact dotProduct_star_self_eq_zero.mp hself

theorem mixture_kernel_on_recurrent_is_zero {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) (hs : s.Nonempty)
    (hspan : recurrent Phi = ⨆ rho ∈ s, LinearMap.range rho.val.mulVecLin)
    (x : C → ℂ) (hx : x ∈ recurrent Phi)
    (hzero : mixture s *ᵥ x = 0) : x = 0 := by
  apply sum_kernel_on_recurrent_is_zero s hspan x hx
  have hz : (s.card : ℝ)⁻¹ • (stationarySum s *ᵥ x) = 0 := by
    simpa only [mixture, Matrix.smul_mulVec] using hzero
  exact (smul_eq_zero.mp hz).resolve_left (mixture_weight_pos hs).ne'

theorem mixture_range_le_recurrent {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) :
    LinearMap.range (mixture s).mulVecLin ≤ recurrent Phi := by
  classical
  rintro y ⟨x, rfl⟩
  change mixture s *ᵥ x ∈ recurrent Phi
  rw [mixture, Matrix.smul_mulVec, stationarySum, Matrix.sum_mulVec]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  apply (recurrent Phi).smul_mem
  apply (recurrent Phi).sum_mem
  intro rho _
  exact (le_iSup (fun eta : FixedDensity Phi =>
    LinearMap.range eta.val.mulVecLin) rho) ⟨x, rfl⟩

/-! ## An actual orthonormal-basis inclusion of any coordinate subspace -/

/-- The subspace transferred from coordinate functions to Euclidean space. -/
noncomputable def euclideanSubspace (S : Submodule ℂ (C → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ C) :=
  S.comap (WithLp.linearEquiv 2 ℂ (C → ℂ)).toLinearMap

/-- The index type of an orthonormal basis of the Euclidean subspace. -/
abbrev BasisIndex (S : Submodule ℂ (C → ℂ)) :=
  Fin (Module.finrank ℂ (euclideanSubspace S))

/-- A chosen orthonormal basis of the Euclidean subspace. -/
noncomputable def subspaceBasis (S : Submodule ℂ (C → ℂ)) :
    OrthonormalBasis (BasisIndex S) ℂ (euclideanSubspace S) :=
  stdOrthonormalBasis ℂ (euclideanSubspace S)

/-- The inclusion matrix whose columns are the chosen orthonormal basis vectors. -/
noncomputable def basisInclusion (S : Submodule ℂ (C → ℂ)) :
    Matrix C (BasisIndex S) ℂ :=
  fun c r => (subspaceBasis S r : EuclideanSpace ℂ C) c

theorem basisInclusion_isometry (S : Submodule ℂ (C → ℂ)) :
    (basisInclusion S)ᴴ * basisInclusion S = 1 := by
  ext i j
  have h := (subspaceBasis S).inner_eq_ite i j
  simpa only [basisInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Submodule.coe_inner, PiLp.inner_apply,
    RCLike.inner_apply', RCLike.star_def] using h

omit [Fintype C] in
/-- A convenient commutative-field column form, avoiding opposite scalars. -/
theorem mulVec_eq_sum_columns {R : Type*} [Fintype R]
    (J : Matrix C R ℂ) (x : R → ℂ) :
    J *ᵥ x = ∑ r, x r • (fun c => J c r) := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem basisInclusion_range (S : Submodule ℂ (C → ℂ)) :
    LinearMap.range (basisInclusion S).mulVecLin = S := by
  classical
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    change basisInclusion S *ᵥ x ∈ S
    rw [mulVec_eq_sum_columns]
    apply S.sum_mem
    intro r _
    apply S.smul_mem
    exact (subspaceBasis S r).property
  · intro x hx
    let y : euclideanSubspace S := ⟨WithLp.toLp 2 x, hx⟩
    refine ⟨fun r => (subspaceBasis S).repr y r, ?_⟩
    change basisInclusion S *ᵥ (fun r => (subspaceBasis S).repr y r) = x
    rw [mulVec_eq_sum_columns]
    have h := congrArg
      (fun z : euclideanSubspace S => WithLp.ofLp (z : EuclideanSpace ℂ C))
      ((subspaceBasis S).sum_repr y)
    simpa only [Submodule.coe_sum, Submodule.coe_smul,
      WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      basisInclusion, y] using h

/-! ## Compression, reconstruction and faithfulness -/

section Compression

variable {R : Type*} [Fintype R] [DecidableEq R]

theorem projection_fixes_range (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (x : C → ℂ) (hx : x ∈ LinearMap.range J.mulVecLin) :
    (J * Jᴴ) *ᵥ x = x := by
  rcases hx with ⟨v, rfl⟩
  change (J * Jᴴ) *ᵥ (J *ᵥ v) = J *ᵥ v
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hJ, Matrix.mul_one]

theorem projection_left_fixes_matrix (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (A : Op C) (hA : LinearMap.range A.mulVecLin ≤ LinearMap.range J.mulVecLin) :
    (J * Jᴴ) * A = A := by
  classical
  ext c d
  have h := projection_fixes_range J hJ (A *ᵥ Pi.single d 1)
    (hA ⟨Pi.single d 1, rfl⟩)
  rw [Matrix.mulVec_mulVec] at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h c

theorem reconstruct_from_range (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (A : Op C) (hHerm : A.IsHermitian)
    (hA : LinearMap.range A.mulVecLin ≤ LinearMap.range J.mulVecLin) :
    J * (Jᴴ * A * J) * Jᴴ = A := by
  have hl := projection_left_fixes_matrix J hJ A hA
  have hr : A * (J * Jᴴ) = A := by
    have h := congrArg Matrix.conjTranspose hl
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hHerm.eq] using h
  calc
    J * (Jᴴ * A * J) * Jᴴ = (J * Jᴴ) * A * (J * Jᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hl, hr]

theorem compression_trace_of_range (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (A : Op C) (hA : LinearMap.range A.mulVecLin ≤ LinearMap.range J.mulVecLin) :
    Matrix.trace (Jᴴ * A * J) = Matrix.trace A := by
  calc
    Matrix.trace (Jᴴ * A * J) = Matrix.trace (J * (Jᴴ * A)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((J * Jᴴ) * A) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace A := by rw [projection_left_fixes_matrix J hJ A hA]

/-- This uses the already constructed finite mixture and actual recurrent S.
The only inclusion premises here are discharged by basisInclusion below. -/
theorem mixture_compression_posDef {Phi : Op C →ₗ[ℂ] Op C}
    (s : Finset (FixedDensity Phi)) (hs : s.Nonempty)
    (hspan : recurrent Phi = ⨆ rho ∈ s, LinearMap.range rho.val.mulVecLin)
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (hrange : LinearMap.range J.mulVecLin = recurrent Phi) :
    (Jᴴ * mixture s * J).PosDef := by
  have hpsd := (mixture_posSemidef s).conjTranspose_mul_mul_same J
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian ?_
  intro x hx
  apply lt_of_le_of_ne' (hpsd.dotProduct_mulVec_nonneg x)
  intro hzero
  have hq : star (J *ᵥ x) ⬝ᵥ (mixture s *ᵥ (J *ᵥ x)) = 0 := by
    simpa only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      using hzero
  have hfull : mixture s *ᵥ (J *ᵥ x) = 0 :=
    (mixture_posSemidef s).dotProduct_mulVec_zero_iff.mp hq
  have hxrange : J *ᵥ x ∈ recurrent Phi := by
    rw [← hrange]
    exact ⟨x, rfl⟩
  have hJx : J *ᵥ x = 0 :=
    mixture_kernel_on_recurrent_is_zero s hs hspan (J *ᵥ x) hxrange hfull
  apply hx
  have h := congrArg (fun y : C → ℂ => Jᴴ *ᵥ y) hJx
  simpa only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec, Matrix.mulVec_zero]
    using h

end Compression

/-- A single concrete packet. Neither a faithful mixture nor an isometric
inclusion is assumed: both are the displayed definitions of selected data. -/
theorem exists_recurrent_faithful_mixture
    (Phi : Op C →ₗ[ℂ] Op C) (tau0 : Op C)
    (htau0 : StationaryDensity Phi tau0) :
    ∃ s : Finset (FixedDensity Phi), s.Nonempty ∧
      (recurrent Phi = ⨆ rho ∈ s, LinearMap.range rho.val.mulVecLin) ∧
      let J := basisInclusion (recurrent Phi)
      let tau := mixture s
      let sigma := Jᴴ * tau * J
      Jᴴ * J = 1 ∧
      LinearMap.range J.mulVecLin = recurrent Phi ∧
      StationaryDensity Phi tau ∧ sigma.PosDef ∧
      Matrix.trace sigma = 1 ∧ J * sigma * Jᴴ = tau := by
  classical
  obtain ⟨s, hs, hspan⟩ := exists_finite_stationary_spanning Phi ⟨tau0, htau0⟩
  refine ⟨s, hs, hspan, ?_⟩
  dsimp only
  have hJ := basisInclusion_isometry (recurrent Phi)
  have hrange := basisInclusion_range (recurrent Phi)
  have hsub : LinearMap.range (mixture s).mulVecLin ≤
      LinearMap.range (basisInclusion (recurrent Phi)).mulVecLin := by
    rw [hrange]
    exact mixture_range_le_recurrent s
  exact ⟨hJ, hrange,
    ⟨mixture_posSemidef s, mixture_trace_one hs, mixture_fixed s⟩,
    mixture_compression_posDef s hs hspan _ hJ hrange,
    (compression_trace_of_range _ hJ _ hsub).trans (mixture_trace_one hs),
    reconstruct_from_range _ hJ _ (mixture_posSemidef s).isHermitian hsub⟩

/-! ## Exact full-space dual interface for the independent no-leakage join -/

/-- The dual is the actual physical full-space dual. Its identification with
Phi must come from the channel construction; it is not the desired stationarity. -/
theorem mixture_trace_dual_stationary
    (Phi : Op C →ₗ[ℂ] Op C) (D : Op C → Op C)
    (hdual : ∀ X Z : Op C,
      Matrix.trace (Phi X * Z) = Matrix.trace (X * D Z))
    (s : Finset (FixedDensity Phi)) (Z : Op C) :
    Matrix.trace (mixture s * D Z) = Matrix.trace (mixture s * Z) := by
  rw [← hdual (mixture s) Z, mixture_fixed]

/-- This conclusion is textually the full-C stationarity required by the
no-leakage packet, with the environmental identity and W left uncompressed. -/
theorem mixture_physical_trace_stationary
    {E : Type*} [Fintype E] [DecidableEq E]
    (Phi : Op C →ₗ[ℂ] Op C) (W : Matrix (C × E) C ℂ)
    (hdual : ∀ X Z : Op C,
      Matrix.trace (Phi X * Z) =
      Matrix.trace (X * (Wᴴ * (Z ⊗ₖ (1 : Op E)) * W)))
    (s : Finset (FixedDensity Phi)) :
    ∀ Z : Op C,
      Matrix.trace (mixture s * (Wᴴ * (Z ⊗ₖ (1 : Op E)) * W)) =
      Matrix.trace (mixture s * Z) := by
  intro Z
  exact mixture_trace_dual_stationary Phi
    (fun Z => Wᴴ * (Z ⊗ₖ (1 : Op E)) * W) hdual s Z

end C126RecurrentFaithfulMixture
