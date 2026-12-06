/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GenericCPContinuity
public import Mathlib.Analysis.Matrix.PosDef

/-! Positivity of the actual Hermitian Sylvester inverse. This is a local
matrix-analysis dependency for the source coherent-stability proof. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace C113.CoherentStability
variable {n : Type*} [Fintype n]

/-- A positive definite weight makes the Hermitian anticommutator inverse
positive: no integral or desired stability estimate is a premise. -/
theorem posSemidef_of_anticommutator {M C : Matrix n n ℂ}
    (hM : M.PosDef) (hC : C.IsHermitian)
    (hP : (M * C + C * M).PosSemidef) : C.PosSemidef := by
  classical
  apply hC.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  change 0 ≤ hC.eigenvalues i
  let v : n → ℂ := ⇑(hC.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro hv
    have he : hC.eigenvectorBasis i = 0 := by
      apply PiLp.ext
      intro j
      exact congrFun hv j
    have hn := hC.eigenvectorBasis.norm_eq_one i
    rw [he, norm_zero] at hn
    norm_num at hn
  have hev : C *ᵥ v = (hC.eigenvalues i : ℂ) • v := by
    ext j
    simpa [v, Pi.smul_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hC.mulVec_eigenvectorBasis i) j
  have hp := hP.dotProduct_mulVec_nonneg v
  have hm := hM.dotProduct_mulVec_pos hv
  have hs : star v ⬝ᵥ (C *ᵥ (M *ᵥ v)) =
      (hC.eigenvalues i : ℂ) * (star v ⬝ᵥ (M *ᵥ v)) := by
    calc
      _ = star (C *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
        rw [dotProduct_mulVec, star_mulVec, hC.eq]
      _ = _ := by
        rw [hev]
        simp [star_smul, smul_dotProduct]
  have he : star v ⬝ᵥ ((M * C + C * M) *ᵥ v) =
      (2 * (hC.eigenvalues i : ℂ)) * (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hev,
      mulVec_smul, dotProduct_smul, hs]
    ring
  rw [he] at hp
  have hmr : 0 < (star v ⬝ᵥ (M *ᵥ v)).re := (Complex.pos_iff.mp hm).1
  have hpr : 0 ≤ (2 * (hC.eigenvalues i : ℂ) *
      (star v ⬝ᵥ (M *ᵥ v))).re := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.mul_re, Complex.mul_im] at hpr
  nlinarith

end C113.CoherentStability
