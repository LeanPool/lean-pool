/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Projection.PosSemidefSupport
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# Gap transfer through positive comparisons and support projections

Two positive operators which bound one another up to strictly positive
constants have the same kernel. Consequently a gap above the kernel, every
eigenvalue other than `0` being at least `γ`, transfers through the lower
comparison. A one-sided comparison `κ P ≤ m Q` transfers the gap as well once
the two kernels are known to agree
(`LinearMap.IsPositive.forall_hasEigenvalue_of_scaled_comparison`).

The Hermitian-matrix form compares the operator directly with a scalar multiple of its
support projection.

The kernel comparisons are moved from TNLean,
`TNLean/MPS/ParentHamiltonian/Martingale/PositiveComparisonGap.lean` at commit `414a18fb88`,
with no change to the statements. The gap transfer through a one-sided comparison is moved from
TNLean, `TNLean/MPS/ParentHamiltonian/Gap/Comparison/OpenRangeComparison.lean` at commit
`600676ccac`, without its unused hypothesis `0 < γ`.

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/Gap/Spectator/BoundedProjectionDeformation.lean`
at commit `021ba0bd19` (Apache-2.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace LinearMap.IsPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Order between positive operators reverses the inclusion of their kernels. -/
theorem ker_le_of_le {P Q : E →ₗ[ℂ] E} (hP : P.IsPositive) (hPQ : P ≤ Q) :
    LinearMap.ker Q ≤ LinearMap.ker P := by
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply hP.apply_eq_zero_of_re_inner_eq_zero
  have h := hPQ.re_inner_nonneg_left v
  have hv' := LinearMap.mem_ker.mp hv
  have hnonneg := hP.re_inner_nonneg_left v
  have hnonpos : RCLike.re ⟪P v, v⟫_ℂ ≤ 0 := by
    simpa only [LinearMap.sub_apply, hv', zero_sub, inner_neg_left, map_neg,
      neg_nonneg] using h
  exact le_antisymm hnonpos hnonneg

/-- Two-sided bounds by strictly positive multiples give equal kernels. -/
theorem ker_eq_of_smul_le_of_le_smul {P Q : E →ₗ[ℂ] E}
    (hP : P.IsPositive) (hQ : Q.IsPositive) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hLower : (a : ℂ) • P ≤ (b : ℂ) • Q)
    (hUpper : (b : ℂ) • Q ≤ (c : ℂ) • P) :
    LinearMap.ker P = LinearMap.ker Q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  apply le_antisymm
  · simpa only [LinearMap.ker_smul _ _ hc', LinearMap.ker_smul _ _ hb'] using
      (hQ.smul_of_nonneg (by exact_mod_cast hb.le)).ker_le_of_le hUpper
  · simpa only [LinearMap.ker_smul _ _ hb', LinearMap.ker_smul _ _ ha'] using
      (hP.smul_of_nonneg (by exact_mod_cast ha.le)).ker_le_of_le hLower

/-- **A gap transfers through a one-sided comparison.** A comparison `κ P ≤ m Q` of a positive
operator `P` with an operator `Q` of the same kernel transfers a gap `γ` above the kernel of
`P`, every eigenvalue of `P` other than `0` being at least `γ`, to the gap `κ γ / m` above the
kernel of `Q`. The positivity of `Q` follows from the comparison. -/
theorem forall_hasEigenvalue_of_scaled_comparison [FiniteDimensional ℂ E]
    {P Q : E →ₗ[ℂ] E} (hP : P.IsPositive) {κ γ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hOrder : (κ : ℂ) • P ≤ (m : ℂ) • Q) (hKer : LinearMap.ker P = LinearMap.ker Q)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue P μ → μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue Q μ → μ = 0 ∨ ((κ * γ / m : ℝ) : ℂ) ≤ μ := by
  have hmQ : ((m : ℂ) • Q).IsPositive := by
    simpa only [add_sub_cancel] using
      (hP.smul_of_nonneg (Complex.zero_le_real.mpr hκ.le)).add hOrder
  have hQ : Q.IsPositive := by
    simpa only [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hm.ne', Complex.ofReal_one,
      one_smul] using hmQ.smul_of_nonneg (Complex.zero_le_real.mpr (inv_pos.mpr hm).le)
  refine hQ.isSymmetric.forall_hasEigenvalue_of_re_inner fun v hv ↦ ?_
  have hPv := hP.isSymmetric.mul_norm_sq_le_re_inner_of_forall_hasEigenvalue hGap
    (by rwa [hKer])
  have hOv := hOrder.re_inner_nonneg_right v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, inner_smul_right,
    map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul, sub_nonneg] at hOv
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left hPv hκ.le]

/-- **A gap transfers through a two-sided positive comparison, eigenvalue form.** If
`a P ≤ b Q ≤ c P` for positive operators with `a, b, c > 0` and every eigenvalue of `P` other
than `0` is at least `γ`, then every eigenvalue of `Q` other than `0` is at least `a γ / b`. -/
theorem forall_hasEigenvalue_of_smul_le_of_le_smul [FiniteDimensional ℂ E]
    {P Q : E →ₗ[ℂ] E} (hP : P.IsPositive) (hQ : Q.IsPositive)
    {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hLower : (a : ℂ) • P ≤ (b : ℂ) • Q) (hUpper : (b : ℂ) • Q ≤ (c : ℂ) • P)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue P μ → μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue Q μ → μ = 0 ∨ ((a * γ / b : ℝ) : ℂ) ≤ μ :=
  hP.forall_hasEigenvalue_of_scaled_comparison ha hb hLower
    (hP.ker_eq_of_smul_le_of_le_smul hQ ha hb hc hLower hUpper) hGap

end LinearMap.IsPositive

section

open scoped BigOperators InnerProductSpace ComplexOrder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

namespace LinearEquiv

/-- A uniform forward bound and inverse bound transfer a gap of the
original projection sum to the canonical deformed constraint sum, with
explicit ratio \(\delta/(B^2C^2)\): if every eigenvalue of \(\sum_iP_i\) other than
`0` is at least `δ`, then every eigenvalue of \(\sum_iQ_i\) other than `0` is at least
\(\delta/(B^2C^2)\). -/
theorem forall_hasEigenvalue_sum_deformedConstraintProjection {ι : Type*} [Fintype ι]
    (e : E ≃ₗ[ℂ] F) (P : ι → F →ₗ[ℂ] F)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    {B C δ : ℝ} (hB : 0 < B) (hC : 0 < C) (hδ : 0 < δ)
    (hForward : ∀ v : E, ‖e v‖ ≤ B * ‖v‖)
    (hInverse : ∀ w : F, ‖e.symm w‖ ≤ C * ‖w‖)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, e.deformedConstraintProjection (P i)) μ →
      μ = 0 ∨ ((δ / (B ^ 2 * C ^ 2) : ℝ) : ℂ) ≤ μ := by
  have hsum : (∑ i, P i).IsPositive :=
    LinearMap.isPositive_sum Finset.univ fun i _ => (hP i).isPositive
  have hGGap := hsum.forall_hasEigenvalue_adjoint_congruence_of_inverse_bound
    e hδ.le hC hInverse hGap
  have hker : LinearMap.ker (e.toLinearMap.adjoint ∘ₗ (∑ i, P i) ∘ₗ e.toLinearMap) =
      LinearMap.ker (∑ i, e.deformedConstraintProjection (P i)) :=
    (e.ker_adjoint_congruence (∑ i, P i)).trans
      (e.ker_sum_deformedConstraintProjection P (fun i => (hP i).isPositive)).symm
  have hUpper : ((1 : ℝ) : ℂ) • (e.toLinearMap.adjoint ∘ₗ (∑ i, P i) ∘ₗ e.toLinearMap) ≤
      ((B ^ 2 : ℝ) : ℂ) • (∑ i, e.deformedConstraintProjection (P i)) := by
    rw [Complex.ofReal_one, one_smul]
    exact (e.sum_deformedConstraintProjection_comparison P hP hB hC hForward hInverse).2
  have h := (hsum.adjoint_conj e.toLinearMap).forall_hasEigenvalue_of_scaled_comparison one_pos
    (sq_pos_of_pos hB) hUpper hker hGGap
  have hratio : 1 * (δ / C ^ 2) / B ^ 2 = δ / (B ^ 2 * C ^ 2) := by
    rw [one_mul, div_div, mul_comm (C ^ 2)]
  rwa [hratio] at h

end LinearEquiv

end

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix.IsHermitian

/-- A real lower bound on the nonzero spectrum is an operator lower bound on the support. -/
theorem smul_supportProj_le_of_spectral_gap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {γ : ℝ}
    (hgap : ∀ e ∈ spectrum ℝ A, e = 0 ∨ γ ≤ e) :
    γ • hA.supportProj ≤ A := by
  let P := hA.supportProj
  have hP : P.IsHermitian := hA.supportProj_isHermitian
  have hPP : P * P = P := hA.supportProj_idem
  have hAP : A * P = A := hA.mul_supportProj_self
  have hPA : P * A = A := hA.supportProj_mul_self
  have hHerm : (A - γ • P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    rw [hA.eq, hP.eq, star_trivial]
  apply Matrix.le_iff.mpr
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 (P.mulVec x)
  have horth (z : EuclideanSpace ℂ n) (hz : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A z = 0) :
      ⟪z, w⟫_ℂ = 0 := by
    have hAz : A.mulVec z.ofLp = 0 := by
      have h := congrArg WithLp.ofLp hz
      exact h
    have hPz : P.mulVec z.ofLp = 0 := hA.supportProj_mulVec_eq_zero_of_mulVec_eq_zero _ hAz
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star z.ofLp ⬝ᵥ P.mulVec x = 0
    rw [← hP.star_mulVec_dotProduct, hPz, star_zero, zero_dotProduct]
  have h := hA.mul_norm_sq_le_re_inner_of_spectral_gap hgap w horth
  have hAx : A.mulVec (P.mulVec x) = A.mulVec x := by rw [mulVec_mulVec, hAP]
  have hPx : P.mulVec (P.mulVec x) = P.mulVec x := by rw [mulVec_mulVec, hPP]
  have hform :
      ⟪w, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A w⟫_ℂ = star x ⬝ᵥ A.mulVec x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (P.mulVec x) ⬝ᵥ A.mulVec (P.mulVec x) = star x ⬝ᵥ A.mulVec x
    rw [hAx, hP.star_mulVec_dotProduct, mulVec_mulVec, hPA]
  have hpNorm : (star x ⬝ᵥ P.mulVec x).re = ‖w‖ ^ 2 := by
    have he : star (P.mulVec x) ⬝ᵥ P.mulVec x = star x ⬝ᵥ P.mulVec x := by
      rw [hP.star_mulVec_dotProduct, hPx]
    rw [← he]
    exact Matrix.re_star_dotProduct_self_eq_norm_sq _
  rw [hform] at h
  change (star x ⬝ᵥ hA.supportProj.mulVec x).re = ‖w‖ ^ 2 at hpNorm
  refine Complex.nonneg_iff.mpr ⟨?_, (hHerm.im_star_dotProduct_mulVec_self x).symm⟩
  simpa only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, hpNorm, sub_nonneg] using h

end Matrix.IsHermitian
