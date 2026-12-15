/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Transfer.Irreducible.Periodic
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Spectral.Radius.SpectralRadius

/-!
# Shared scaling lemmas for MPS tensors

This module collects the tensor-scaling identities that are used both by the
canonical-form construction and by transfer-normalization arguments.
-/

@[expose] public section

open MPTensor

open scoped Matrix ComplexOrder BigOperators Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Scaling an MPS tensor by `c` scales the transfer map by `c * star c`. -/
theorem transferMap_smul (c : ℂ) {α : Type*} [Fintype α] (A : MPTensor α (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.transferMap (fun i => c • A i) X = (c * starRingEnd ℂ c) • Kraus.transferMap A X := by
  simp only [Kraus.transferMap_apply, Matrix.conjTranspose_smul]
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.smul_sum]
  rfl

/-- Multiplying every tensor letter by a unit-norm scalar leaves the transfer
map unchanged. -/
theorem transferMap_smul_eq_of_norm_eq_one
    (A : MPTensor α (Fin D)) (c : ℂ) (hc : ‖c‖ = 1) :
    Kraus.transferMap (fun i => c • A i) = Kraus.transferMap A := by
  apply LinearMap.ext
  intro X
  rw [transferMap_smul]
  have hphase : c * starRingEnd ℂ c = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hc] using Complex.mul_conj c
  rw [hphase, one_smul]

/-- The transfer spectral radius scales by the squared modulus of the tensor scalar. -/
theorem spectralRadius_transferMap_smul
    (c : ℂ) (hc : c ≠ 0) (A : MPTensor α (Fin D)) :
    spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (Kraus.transferMap (fun i => c • A i))) =
      (ENNReal.ofNNReal ‖c‖₊) ^ 2 *
        spectralRadius ℂ
          ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
            (Kraus.transferMap A)) := by
  let E := (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
    (Kraus.transferMap A)
  have hmap :
      (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (Kraus.transferMap (fun i => c • A i)) =
        (c * starRingEnd ℂ c) • E := by
    apply ContinuousLinearMap.ext
    intro X
    change Kraus.transferMap (fun i => c • A i) X =
      (c * starRingEnd ℂ c) • Kraus.transferMap A X
    exact transferMap_smul c A X
  rw [hmap]
  change spectralRadius ℂ ((c * starRingEnd ℂ c) • E) =
    (ENNReal.ofNNReal ‖c‖₊) ^ 2 * spectralRadius ℂ E
  have hrad := spectralRadius_smul E
    (c := c * starRingEnd ℂ c) (mul_ne_zero hc (star_ne_zero.mpr hc))
  rw [hrad]
  rw [nnNorm_mul]
  have hcstar : ‖starRingEnd ℂ c‖₊ = ‖c‖₊ := nnNorm_star c
  rw [hcstar, ENNReal.coe_mul, pow_two]

/-- Unit-norm scaling preserves left-canonical normalization. -/
theorem leftCanonical_smul_of_norm_one (c : ℂ) (hc : ‖c‖ = 1)
    (A : MPTensor α (Fin D)) (hA : ∑ i : α, (A i)ᴴ * (A i) = 1) :
    ∑ i : α, (c • A i)ᴴ * (c • A i) = 1 := by
  simp only [Matrix.conjTranspose_smul]
  simp_rw [smul_mul_smul_comm]
  rw [← Finset.smul_sum, hA]
  have hsc : (star c : ℂ) * c = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hc] using
      (Complex.normSq_eq_conj_mul_self (z := c)).symm
  rw [hsc, one_smul]

/-- If both `A` and its scalar multiple are left-canonical, then the scalar has
unit norm.

This is the scalar normalization used in arXiv:1708.00029, Appendix A,
lines 1082--1084: once sectorwise proportionality has been extracted, the
left-canonical equations force the proportionality scalar to be a phase. -/
theorem norm_eq_one_of_leftCanonical_smul [NeZero D] (c : ℂ) (A : MPTensor α (Fin D))
    (hA : IsLeftCanonical A) (hcA : IsLeftCanonical (fun i => c • A i)) :
    ‖c‖ = 1 := by
  unfold IsLeftCanonical at hA hcA
  have hscaled : (star c * c) • (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    calc
      (star c * c) • (1 : Matrix (Fin D) (Fin D) ℂ)
          = (star c * c) • ∑ i : α, (A i)ᴴ * A i := by rw [hA]
      _ = ∑ i : α, (c • A i)ᴴ * (c • A i) := by
        simp only [Matrix.conjTranspose_smul]
        simp_rw [smul_mul_smul_comm]
        rw [← Finset.smul_sum]
      _ = 1 := hcA
  have hentry :=
    congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M 0 0) hscaled
  have hstar_mul : star c * c = 1 := by
    simpa [Matrix.smul_apply] using hentry
  have hnormSq : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using
      (Complex.normSq_eq_conj_mul_self (z := c)).symm
  have hsq_complex : ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hnormSq, hstar_mul]
  have hsq_real : ‖c‖ ^ 2 = 1 := Complex.ofReal_injective hsq_complex
  nlinarith [norm_nonneg c]

/-- Appendix-A scalar normalization in the form used after product-one phase
extraction.

If \(A^i=(\kappa\xi)B^i\), both tensor families are left-canonical, and
\(\xi\) already has unit norm, then \(\kappa\) has unit norm.  This isolates
the normalization step in arXiv:1708.00029, Appendix A, lines 1082--1084, after
the \(\Omega_u\)-contraction and scalar extraction have produced the sector
relation. -/
theorem kappa_norm_eq_one_of_leftCanonical_smul [NeZero D]
    {κ ξ : ℂ} (hξ : ‖ξ‖ = 1) (A B : MPTensor α (Fin D))
    (hA : IsLeftCanonical A) (hB : IsLeftCanonical B)
    (hAB : ∀ i : α, A i = (κ * ξ) • B i) :
    ‖κ‖ = 1 := by
  have hscaled : IsLeftCanonical (fun i : α => (κ * ξ) • B i) := by
    unfold IsLeftCanonical Kraus.IsTP at hA ⊢
    simpa [hAB] using hA
  have hκξ : ‖κ * ξ‖ = 1 :=
    norm_eq_one_of_leftCanonical_smul (κ * ξ) B hB hscaled
  simpa [norm_mul, hξ] using hκξ

/-- Unit-norm scaling preserves periodicity data. -/
theorem isPeriodic_smul_of_norm_one
    {m : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (A : MPTensor α (Fin D)) (hA : IsPeriodic m A) :
    IsPeriodic m (fun i => c • A i) := by
  have hc_ne : c ≠ 0 := Complex.ne_zero_of_norm_eq_one hc
  have hTransfer : Kraus.transferMap (fun i => c • A i) = Kraus.transferMap A :=
    transferMap_smul_eq_of_norm_eq_one A c hc
  refine ⟨isIrreducibleFamily_smul hc_ne A hA.irreducible,
    leftCanonical_smul_of_norm_one c hc A hA.leftCanonical,
    hA.period_pos, ?_⟩
  simpa [hTransfer] using hA.peripheral_eq

/-- The phase `μ / ‖μ‖` of a nonzero scalar has unit norm. -/
theorem phase_norm_one {μ : ℂ} (hμ : μ ≠ 0) :
    ‖μ / ↑‖μ‖‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr hμ)

/-- Multiplying every block weight by the same scalar multiplies length-`N`
MPV coefficients by `c ^ N`. -/
theorem mpv_toTensorFromBlocks_weight_mul_left {α : Type*} [Finite α] {r : ℕ}
    {dim : Fin r → ℕ} (c : ℂ) (μ : Fin r → ℂ)
    (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {N : ℕ} (σ : Fin N → α) :
    mpv (toTensorFromBlocks (μ := fun k => c * μ k) A) σ =
      c ^ N * mpv (toTensorFromBlocks (μ := μ) A) σ := by
  have := Fintype.ofFinite α
  rw [mpv_toTensorFromBlocks_eq_sum, mpv_toTensorFromBlocks_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_pow, smul_eq_mul, mul_assoc]

end MPSTensor
