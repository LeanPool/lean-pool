/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.Channel
public import LeanPool.C149.C003B.PositiveTrace

/-!
# Trace bounds for positive matrices

The trace of a positive matrix bounds its marginal and the endpoint output.
-/

@[expose] public section

noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder
namespace C003B.ConeBasics
variable {n : Type*} [Fintype n] [DecidableEq n]
open C003B.PositiveTrace

/-- Every PSD matrix is bounded by its actual trace times the identity. -/
theorem psd_le_trace_identity {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ((rTr A : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  have htr : rTr A = ∑ i, hA.isHermitian.eigenvalues i := by
    simp [rTr, hA.isHermitian.trace_eq_sum_eigenvalues]
  have heig (i : n) : hA.isHermitian.eigenvalues i ≤ rTr A := by
    rw [htr]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  let E : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
  let Φ := conjStarAlgAut ℂ (Matrix n n ℂ) hA.isHermitian.eigenvectorUnitary
  have hEq : ((rTr A : ℂ) • (1 : Matrix n n ℂ) - A) = Φ ((rTr A : ℂ) • 1-E) := by
    rw [map_sub, map_smul, map_one]
    congr 1
    exact hA.isHermitian.spectral_theorem
  rw [hEq]
  have hd : (((rTr A : ℂ) • (1 : Matrix n n ℂ))-E).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, Function.comp_apply]
    change (0 : ℂ) ≤ (rTr A : ℂ) - (hA.isHermitian.eigenvalues i : ℂ)
    exact_mod_cast sub_nonneg.mpr (heig i)
  simpa only [Φ, conjStarAlgAut_apply, star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

end C003B.ConeBasics

namespace C003B.ConeBasics
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open C003B.PositiveTrace

omit [DecidableEq κ] in
lemma denominator_inverse_nonneg (hd : 2 ≤ Fintype.card κ) :
    0 ≤ ((Fintype.card κ : ℂ)^2-1)⁻¹ := by
  have h := inv_nonneg.mpr (C003B.denominator_pos hd).le
  simpa only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_one] using Complex.zero_le_real.mpr h

omit [DecidableEq κ] in
/-- A genuine universal marginal cap, derived from positivity and the trace. -/
theorem marginal_le_trace_identity {A : Matrix (ι × κ) (ι × κ) ℂ}
    (hA : A.PosSemidef) :
    (((rTr A : ℂ) • (1 : Matrix ι ι ℂ))-partialTrace A).PosSemidef := by
  have h := psd_le_trace_identity (partialTrace_posSemidef hA)
  simpa only [rTr, partialTrace_trace] using h

/-- Actual output cap used by the global spectral budget. This does not assume
    or establish that budget or any contraction coefficient. -/
theorem endpoint_le_trace_cap {A : Matrix (ι × κ) (ι × κ) ℂ}
    (hA : A.PosSemidef) (hd : 2 ≤ Fintype.card κ) :
    ((((Fintype.card κ : ℂ)^2-1)⁻¹ •
      ((Fintype.card κ : ℂ) • ((rTr A : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ))))
      - endpoint A).PosSemidef := by
  have hL : (((rTr A : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ))-lift (partialTrace A)).PosSemidef := by
    have h := lift_posSemidef (κ := κ) (marginal_le_trace_identity hA)
    simpa only [lift_sub, lift_smul, lift_one] using h
  have hd0 : 0 ≤ (Fintype.card κ : ℂ) := by
    exact_mod_cast (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)
  have hs := ((hL.smul hd0).add hA).smul (denominator_inverse_nonneg hd)
  convert hs using 1
  unfold endpoint
  module

/-- All normalized PSD inputs obey the correct Euclidean-spectral matrix cap. -/
theorem endpoint_density_cap {A : Matrix (ι × κ) (ι × κ) ℂ}
    (hA : A.PosSemidef) (htr : rTr A = 1) (hd : 2 ≤ Fintype.card κ) :
    ((((Fintype.card κ : ℂ)^2-1)⁻¹ * (Fintype.card κ : ℂ)) •
      (1 : Matrix (ι × κ) (ι × κ) ℂ) - endpoint A).PosSemidef := by
  simpa only [htr, Complex.ofReal_one, one_smul, smul_smul] using endpoint_le_trace_cap hA hd

end C003B.ConeBasics

/- Every saved theorem is axiom-audited in the cold release. -/
