/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWPhysical
public import LeanPool.FiniteStrictKMSLocality.C113JacobiFlow

/-! Positive ordered minors for the physical thermal coefficient matrix. -/

@[expose] public section

open scoped Matrix
open NormedSpace

namespace C113
namespace JW

/-- Every ordered real minor is positive at strictly positive physical fields, bonds and
temperature parameter. -/
theorem physical_jacobi_exp_ordered_minor_pos {n p : ℕ} {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ}
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) {β : ℝ} (hβ : 0 < β)
    {I K : Fin p → Fin (2 * n + 1 + 1)} (hI : StrictMono I) (hK : StrictMono K) :
    0 < ((exp (jacobi (physicalGamma h J) β)).submatrix I K).det :=
  C113Jacobi.exp_ordered_minor_pos
    (fun _ _ => jacobi_entry_zero _ _)
    (fun _ _ => jacobi_entry_pos _ _ (physicalGamma_pos hh hJ) hβ) hI hK

/-- The physical Gibbs coefficient exponential has no zero ordered minor. -/
theorem physical_gibbs_exp_ordered_minor_ne_zero {n p : ℕ}
    {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ}
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) {β : ℝ} (hβ : 0 < β)
    {I K : Fin p → Fin (2 * n + 1 + 1)} (hI : StrictMono I) (hK : StrictMono K) :
    ((exp (skewJacobi (physicalGamma h J) β)).submatrix I K).det ≠ 0 :=
  gibbs_coefficient_minor_ne_zero _ _ I K
    (physical_jacobi_exp_ordered_minor_pos hh hJ hβ hI hK).ne'

end JW
end C113
