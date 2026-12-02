/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Peripheral.Spectrum.Spectrum
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Irreducible.AdjointFamily
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Irreducible.InvariantProjection
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Peripheral.Irreducible.ClosureFixedPointKraus
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Blocking
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.PrimitiveFixedPoint.Assembly
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor

/-!
# Periodicity removal by blocking

The general adjoint-eigenvalue and primitivity lemmas live in
`TNLean.Channel.Peripheral.AdjointSpectrum`. This file specializes them to
`Matrix (Fin D) (Fin D) ℂ` equipped with the Frobenius inner product
(induced by the identity matrix) and to MPS transfer maps.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace MPSTensor

open Matrix Finset Complex

/-!
## Frobenius adjoint of the transfer map

We equip `Matrix (Fin D) (Fin D) ℂ` with the Frobenius inner product coming from
`Matrix.toMatrixInnerProductSpace` with weight matrix `1`.

With this choice, the adjoint of `Kraus.transferMap A` is the transfer map of the
conjugate-transposed Kraus family `i ↦ (A i)ᴴ`.
-/

section TransferAdjoint

variable {α : Type*} [Fintype α] {D : ℕ}

noncomputable section

-- Frobenius norm / inner product from the weight matrix `1`.
/-- Use the matrix normed additive group instance in this scope. -/
local instance : NormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (Fin D) (n := Fin D) (𝕜 := ℂ) 1
    (Matrix.PosDef.one (n := Fin D) (R := ℂ))

/-- Use the matrix complex inner product space instance in this scope. -/
local instance : InnerProductSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  Matrix.toMatrixInnerProductSpace (Fin D) (n := Fin D) (𝕜 := ℂ) 1
    (Matrix.PosDef.one (n := Fin D) (R := ℂ)).posSemidef


end

end TransferAdjoint

/-!
## Main theorem: periodicity removal by blocking

This is the maintained Appendix-A blocking argument. Starting from a
left-canonical / trace-preserving tensor, we pass to the
conjugate-transposed Kraus family, use the adjoint-fixed-point peripheral
closure theorem, then take a common power and transport primitivity back
across the adjoint.
-/

theorem exists_block_isPrimitive_of_TP_of_isIrreducibleFamily
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrrT : Kraus.IsIrreducibleFamily (ι := α) (n := Fin D) A)
    (hDpos : 0 < D) :
    ∃ p : ℕ, 0 < p ∧
      _root_.IsPrimitive
        (Kraus.transferMap (ι := (Fin p → α)) (n := Fin D)
          (Kraus.block A p)) := by
  classical
  -- Work with the conjugate-transposed Kraus family `K i = (A i)ᴴ`.
  let K : MPTensor α (Fin D) := fun i => (A i)ᴴ
  have hTP' : Kraus.IsTP A := hTP
  have h_unitalK : KadisonSchwarz.IsUnitalKraus (ι := α) (D := D) K :=
    KadisonSchwarz.isUnitalKraus_conjTranspose (ι := α) (D := D) (K := A) hTP'
  -- Irreducibility of `Kraus.transferMap K` from tensor-irreducibility of `A`.
  have hIrrK : IsIrreducibleMap (Kraus.transferMap (ι := α) (n := Fin D) K) := by
    have hIrrAdj :=
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrT).traceAdjointMap
        (Kraus.isPositiveMap_mapLM A)
    rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose] at hIrrAdj
    exact hIrrAdj
  -- A positive definite fixed point for `Kraus.transferMap A`, hence for `Kraus.adjointMap K`.
  have hCh : IsChannel (Kraus.transferMap (ι := α) (n := Fin D) A) :=
    Kraus.isChannel_mapLM (D := D) A (by unfold Kraus.IsTP; convert hTP)
  obtain ⟨ρ, hρ_psd, hρ_ne, hρ_fix⟩ :=
    hCh.exists_posSemidef_fixedPoint (E := Kraus.transferMap (ι := α) (n := Fin D) A) hDpos
  have hIrrAmap : IsIrreducibleMap (Kraus.transferMap (ι := α) (n := Fin D) A) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily (ι := α) (D := D) A hIrrT
  have hρ_pd : ρ.PosDef :=
    Kraus.posSemidef_fixedPoint_isPosDef_of_irreducible (A := A) (ι := α) (D := D)
      hIrrAmap ρ hρ_psd hρ_ne hρ_fix
  have h_adjfix : Kraus.adjointMap K ρ = ρ := by
    -- `Kraus.adjointMap K = Kraus.transferMap A` when `K i = (A i)ᴴ`.
    simpa only [K, Kraus.adjointMap, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Kraus.transferMap_apply] using hρ_fix
  -- Root-of-unity peripheral eigenvalues for `Kraus.transferMap K`.
  let E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    Kraus.transferMap (ι := α) (n := Fin D) K
  have hfin : (peripheralEigenvalues E).Finite := peripheralEigenvalues_finite (f := E)
  have hroot : ∀ μ ∈ hfin.toFinset, ∃ q : ℕ, 0 < q ∧ μ ^ q = 1 := by
    intro μ hμ
    have hμ' : μ ∈ peripheralEigenvalues E := hfin.mem_toFinset.mp hμ
    simpa only using
      (Kraus.peripheral_isRootOfUnity_of_irreducible_unital_of_adjoint_fixedPoint
        (K := K) (ι := α) (D := D) h_unitalK ρ hρ_pd h_adjfix hIrrK μ
          (by simpa only [E] using hμ'))
  obtain ⟨p, hp_pos, hp_all⟩ :=
    exists_common_power_eq_one_of_finite (s := hfin.toFinset) hroot
  have hper : ∀ μ : ℂ, μ ∈ peripheralEigenvalues E → μ ^ p = 1 := by
    intro μ hμ
    have hμ_fin : μ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hμ
    exact hp_all μ hμ_fin
  -- `1` is a nonzero fixed point of `E` by unitality.
  have hfix_one : E (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    simpa only [E, K, Kraus.transferMap_apply, mul_one, conjTranspose_conjTranspose,
      KadisonSchwarz.IsUnitalKraus] using h_unitalK
  have hone_ne : (1 : Matrix (Fin D) (Fin D) ℂ) ≠ 0 := by
    classical
    let i0 : Fin D := ⟨0, hDpos⟩
    intro h
    have hentry := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i0 i0) h
    simp [i0] at hentry
  have hprim_pow_adj : peripheralEigenvalues (E ^ p) = {1} :=
    peripheralEigenvalues_pow_eq_singleton (E := E) (p := p) hp_pos hper 1 hfix_one hone_ne
  -- Turn primitivity of the adjoint power into primitivity of `(Kraus.transferMap A)^p`.
  -- We now bring in the Frobenius inner product so that `LinearMap.adjoint` makes sense.
  -- (All the channel/peripheral-spectrum lemmas above are independent of this choice.)
  -- Install the Frobenius inner product instances locally.
  have hM : (1 : Matrix (Fin D) (Fin D) ℂ).PosDef := by
    classical
    simpa only using (Matrix.PosDef.one (n := Fin D) (R := ℂ))
  let : NormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixNormedAddCommGroup (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM
  let : InnerProductSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixInnerProductSpace (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM.posSemidef
  have hE_adj : E = (Kraus.transferMap (ι := α) (n := Fin D) A).adjoint := by
    -- `E = Kraus.transferMap (A†)` and use the lemma.
    simpa only using (Kraus.mapLM_conjTranspose_eq_adjoint (K := A))
  -- Rewrite `E ^ p` as the adjoint of `(Kraus.transferMap A) ^ p`.
  have hpow_adj : E ^ p = ((Kraus.transferMap (ι := α) (n := Fin D) A) ^ p).adjoint := by
    -- First rewrite `E` using `hE_adj`.
    rw [hE_adj]
    -- Reduce to the general identity `(F^p).adjoint = (F.adjoint)^p`.
    have hpow : (((Kraus.transferMap (ι := α) (n := Fin D) A) ^ p).adjoint) =
        ((Kraus.transferMap (ι := α) (n := Fin D) A).adjoint) ^ p := by
      -- `star` on `Module.End` is the adjoint.
      simpa only [LinearMap.star_eq_adjoint] using
        (star_pow (x := Kraus.transferMap (ι := α) (n := Fin D) A) (n := p))
    -- Rearrange to match the goal.
    simpa only using hpow.symm
  have hprim_adj : _root_.IsPrimitive (((Kraus.transferMap A) ^ p).adjoint) := by
    rw [_root_.isPrimitive_iff]
    -- `hprim_pow_adj` is exactly the peripheral eigenvalue statement.
    simpa only [hpow_adj] using hprim_pow_adj
  have hprim_pow : _root_.IsPrimitive ((Kraus.transferMap (ι := α) (n := Fin D) A) ^ p) :=
    -- Use invariance under adjoint.
    (IsPrimitive.adjoint_iff (E := (Kraus.transferMap (ι := α) (n := Fin D) A) ^ p)).1 hprim_adj
  refine ⟨p, hp_pos, ?_⟩
  -- Convert the power into a physical blocking.
  -- `Kraus.transferMap (Kraus.block A p) = (Kraus.transferMap A) ^ p`.
  -- Then use `hprim_pow`.
  simpa only [Kraus.transferMap_block (A := A) (L := p)] using hprim_pow

end MPSTensor
