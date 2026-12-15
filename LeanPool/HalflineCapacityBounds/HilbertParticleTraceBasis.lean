/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertParticleTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Basis independence of the genuine extended positive particle trace.
The ambient complex Hilbert space and both basis index types are unrestricted.
The positive square root is derived from the installed continuous functional
calculus for the existing Loewner order; no factorization or desired trace
identity is assumed. Nonnegative double sums retain infinite values. -/

@[expose] public section

noncomputable section
open InnerProductSpace
open scoped ComplexOrder ENNReal
namespace C112.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

omit [CompleteSpace H] in
/-- Parseval as a real sum of squared coefficient norms in a genuine Hilbert
basis, derived from the installed complex inner-product HasSum theorem. -/
theorem hasSum_norm_sq_inner (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun k => ‖inner ℂ (b k) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  convert h using 1
  · ext k
    rw [← inner_conj_symm x (b k), RCLike.conj_mul]
    norm_cast
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

omit [CompleteSpace H] in
/-- Parseval in the nonnegative extended reals. Each individual vector has a
finite squared norm, while subsequent sums over vectors may be infinite. -/
theorem tsum_ofReal_norm_sq_inner (b : HilbertBasis ι ℂ H) (x : H) :
    (∑' k, ENNReal.ofReal (‖inner ℂ (b k) x‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h := hasSum_norm_sq_inner b x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) h.summable, h.tsum_eq]

/-- Genuine positivity supplies a positive selfadjoint bounded square root.
The bridge from `G.IsPositive` to the CFC order is proved by the installed
`ContinuousLinearMap.nonneg_iff_isPositive` for the same Loewner order. -/
theorem positive_sqrt_factorization (G : H →L[ℂ] H) (hG : G.IsPositive) :
    (CFC.sqrt G).IsPositive ∧ IsSelfAdjoint (CFC.sqrt G) ∧
      CFC.sqrt G * CFC.sqrt G = G := by
  have hnn : 0 ≤ G := ContinuousLinearMap.nonneg_iff_isPositive.mpr hG
  have hs : 0 ≤ CFC.sqrt G := CFC.sqrt_nonneg G
  exact ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hs, hs.isSelfAdjoint,
    CFC.sqrt_mul_sqrt_self G hnn⟩

/-- The actual diagonal expectation equals the squared norm of the derived
positive square root applied to the basis vector. -/
theorem particleDiagonal_eq_norm_sq_sqrt (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (k : ι) :
    particleDiagonal b G k = ‖CFC.sqrt G (b k)‖ ^ 2 := by
  have hf := positive_sqrt_factorization G hG
  have hs : ((CFC.sqrt G : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hf.2.1
  have hsym : inner ℂ (CFC.sqrt G (b k)) (CFC.sqrt G (b k)) =
      inner ℂ (b k) (CFC.sqrt G (CFC.sqrt G (b k))) :=
    hs (b k) (CFC.sqrt G (b k))
  calc
    particleDiagonal b G k =
        (inner ℂ (b k) ((CFC.sqrt G * CFC.sqrt G) (b k))).re := by
      rw [hf.2.2]
      rfl
    _ = (inner ℂ (b k) (CFC.sqrt G (CFC.sqrt G (b k)))).re := by
      rw [mul_apply_eq_comp]
    _ = (inner ℂ (CFC.sqrt G (b k)) (CFC.sqrt G (b k))).re := by rw [hsym]
    _ = ‖CFC.sqrt G (b k)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- For a selfadjoint bounded operator, the extended sum of squared image
norms is independent of the Hilbert basis. Parseval, symmetry and nonnegative
double-sum exchange prove the identity, including the infinite case. -/
theorem tsum_norm_sq_basis_independent_of_selfAdjoint
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (S : H →L[ℂ] H) (hs : IsSelfAdjoint S) :
    (∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2)) =
      ∑' j, ENNReal.ofReal (‖S (c j)‖ ^ 2) := by
  have hsym (x y : H) : inner ℂ (S x) y = inner ℂ x (S y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs x y
  calc
    (∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2)) =
        ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (c j) (S (b i))‖ ^ 2) := by
      apply tsum_congr
      intro i
      exact (tsum_ofReal_norm_sq_inner c (S (b i))).symm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (c j) (S (b i))‖ ^ 2) :=
      tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (S (c j))‖ ^ 2) := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro i
      rw [← hsym (c j) (b i), norm_inner_symm]
    _ = ∑' j, ENNReal.ofReal (‖S (c j)‖ ^ 2) := by
      apply tsum_congr
      intro j
      exact tsum_ofReal_norm_sq_inner b (S (c j))

/-- The genuine extended positive particle trace is independent of every
choice of Hilbert basis for every genuinely positive bounded operator.
No finite-dimensionality, separability, countability, trace finiteness, given
square root, factorization or basis identity is an assumption. -/
theorem positiveParticleTrace_basis_independent
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) :
    positiveParticleTrace b G = positiveParticleTrace c G := by
  unfold positiveParticleTrace
  simp_rw [particleDiagonal_eq_norm_sq_sqrt _ hG]
  exact tsum_norm_sq_basis_independent_of_selfAdjoint b c (CFC.sqrt G)
    (positive_sqrt_factorization G hG).2.1


end C112.Hilbert
