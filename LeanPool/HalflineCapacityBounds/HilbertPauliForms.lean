/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.PauliTwoResources
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! Actual bounded-Hilbert two-eigenvector split on a common positive-form domain.
No continuity of the resource forms and no full extended form trace is assumed. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace Module
open scoped ComplexOrder ComplexConjugate
namespace C112
namespace Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A genuine sesquilinear resource form on its domain; the domain need not be closed. -/
structure PositiveForm (D : Submodule ℂ H) where
  /-- The resource pairing, conjugate-linear in its first argument and linear in the second. -/
  form : D →ₛₗ[starRingEnd ℂ] D →ₗ[ℂ] ℂ
  hermitian : ∀ x y, star (form x y) = form y x
  positive : ∀ x, 0 ≤ form x x

/-- Actual restriction of the form to the two specified domain vectors. -/
def formMatrix {D : Submodule ℂ H} (E : PositiveForm D) (f : Fin 2 → D) : H2 :=
  fun i j => E.form (f i) (f j)

theorem formMatrix_hermitian [_complete : CompleteSpace H] {D : Submodule ℂ H}
    (E : PositiveForm D) (f : Fin 2 → D) :
    (formMatrix E f).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact E.hermitian (f j) (f i)

/-- Finite-rank bounded operator made from actual Hilbert vectors. -/
def lift (f : Fin 2 → H) (M : H2) : H →L[ℂ] H :=
  ∑ i, ∑ j, M i j • rankOne ℂ (f i) (f j)

theorem lift_apply [_complete : CompleteSpace H] (f : Fin 2 → H) (M : H2) (x : H) :
    lift f M x = ∑ i, (∑ j, M i j * inner ℂ (f j) x) • f i := by
  simp [lift, rankOne_apply, smul_smul, add_smul]

theorem lift_add [_complete : CompleteSpace H] (f : Fin 2 → H) (M N : H2) :
    lift f (M + N) = lift f M + lift f N := by
  simp [lift, add_smul, Finset.sum_add_distrib]

theorem lift_sub [_complete : CompleteSpace H] (f : Fin 2 → H) (M N : H2) :
    lift f (M - N) = lift f M - lift f N := by
  simp [lift, sub_smul, Finset.sum_sub_distrib]

theorem lift_real_smul [_complete : CompleteSpace H] (f : Fin 2 → H) (r : ℝ) (M : H2) :
    lift f (r • M) = r • lift f M := by
  simp only [lift, Matrix.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_assoc r (M i j) (rankOne ℂ (f i) (f j))

variable [CompleteSpace H]

theorem lift_adjoint (f : Fin 2 → H) (M : H2) :
    (lift f M).adjoint = lift f M.conjTranspose := by
  simp only [lift, map_sum, map_smulₛₗ,
    InnerProductSpace.adjoint_rankOne, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  rfl

theorem lift_selfAdjoint (f : Fin 2 → H) {M : H2} (hM : M.IsHermitian) :
    IsSelfAdjoint (lift f M) := by
  change (lift f M).adjoint = lift f M
  rw [lift_adjoint, hM.eq]

theorem lift_inner (f : Fin 2 → H) (M : H2) (x : H) :
    inner ℂ x (lift f M x) = star (fun i => inner ℂ (f i) x) ⬝ᵥ
      M.mulVec (fun i => inner ℂ (f i) x) := by
  simp [lift_apply, inner_add_right, inner_smul_right, dotProduct, Matrix.mulVec,
    inner_conj_symm, mul_comm]

theorem lift_positive (f : Fin 2 → H) {M : H2} (hM : M.PosSemidef) :
    (lift f M).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff' _).2
  refine ⟨lift_selfAdjoint f hM.isHermitian, fun x => ?_⟩
  have hs := (lift_selfAdjoint f hM.isHermitian).isSymmetric x x
  change inner ℂ (lift f M x) x = inner ℂ x (lift f M x) at hs
  rw [hs, lift_inner]
  exact hM.dotProduct_mulVec_nonneg _

/-- The lifted range lies in the actual form domain, without a closedness assumption. -/
theorem lift_mem_domain {D : Submodule ℂ H} (f : Fin 2 → D) (M : H2) (x : H) :
    lift (fun i => (f i : H)) M x ∈ D := by
  rw [lift_apply]
  exact D.sum_mem fun i _ => D.smul_mem _ (f i).property

theorem lift_mem_span (f : Fin 2 → H) (M : H2) (x : H) :
    lift f M x ∈ Submodule.span ℂ (Set.range f) := by
  rw [lift_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem lift_on_vector {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) (k : Fin 2) :
    lift f M (f k) = ∑ i, M i k • f i := by
  rw [lift_apply]
  simp [orthonormal_iff_ite.mp hf]

theorem lift_entry {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) (i j : Fin 2) :
    inner ℂ (f i) (lift f M (f j)) = M i j := by
  rw [lift_on_vector hf]
  exact hf.inner_right_fintype _ i

theorem lift_injective {f : Fin 2 → H} (hf : Orthonormal ℂ f) :
    Function.Injective (lift f) := by
  intro M N h
  ext i j
  rw [← lift_entry hf M, ← lift_entry hf N, h]

theorem lift_ne_zero {f : Fin 2 → H} (hf : Orthonormal ℂ f) {M : H2} (hM : M ≠ 0) :
    lift f M ≠ 0 := by
  intro h
  apply hM
  apply lift_injective hf
  simpa [lift] using h

/-- This is the particle trace of the finite supported corner, not Mathlib's
ambient algebraic trace (which is zero by convention on infinite-dimensional H). -/
def numberIncrement (f : Fin 2 → H) (A : H →L[ℂ] H) : ℂ :=
  ∑ i, inner ℂ (f i) (A (f i))

theorem numberIncrement_lift {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) :
    numberIncrement f (lift f M) = Matrix.trace M := by
  simp [numberIncrement, lift_entry hf, Matrix.trace]

/-- The actual domain-valued output, to permit evaluation of an unbounded form. -/
def liftDomain {D : Submodule ℂ H} (f : Fin 2 → D) (M : H2) (x : H) : D :=
  ⟨lift (fun i => (f i : H)) M x, lift_mem_domain f M x⟩

/-- Genuine form pairing with the finite-rank perturbation. -/
def formIncrement {D : Submodule ℂ H} (E : PositiveForm D) (f : Fin 2 → D) (M : H2) : ℂ :=
  ∑ i, E.form (f i) (liftDomain f M (f i))

theorem liftDomain_on_vector {D : Submodule ℂ H} {f : Fin 2 → D}
    (hf : Orthonormal ℂ (fun i => (f i : H))) (M : H2) (k : Fin 2) :
    liftDomain f M (f k) = ∑ i, M i k • f i := by
  apply Subtype.ext
  simpa [liftDomain] using lift_on_vector hf M k

theorem formIncrement_lift {D : Submodule ℂ H} (E : PositiveForm D) {f : Fin 2 → D}
    (hf : Orthonormal ℂ (fun i => (f i : H))) (M : H2) :
    formIncrement E f M = Matrix.trace (formMatrix E f * M) := by
  simp [formIncrement, liftDomain_on_vector hf, map_smul, Matrix.trace,
    Matrix.mul_apply, formMatrix, mul_comm]

/-- Actual eigenvector equations and self-adjointness force complementary invariance. -/
theorem orthogonal_complement_invariant (G : H →L[ℂ] H) (hG : IsSelfAdjoint G)
    (f : Fin 2 → H) (occ : Fin 2 → ℝ) (heig : ∀ i, G (f i) = (occ i : ℂ) • f i)
    {x : H} (hx : ∀ i, inner ℂ (f i) x = 0) :
    ∀ i, inner ℂ (f i) (G x) = 0 := by
  intro i
  have hs := hG.isSymmetric (f i) x
  change inner ℂ (G (f i)) x = inner ℂ (f i) (G x) at hs
  rw [← hs, heig, inner_smul_left, hx i, mul_zero]


theorem formMatrix_positive {D : Submodule ℂ H} (E : PositiveForm D) (f : Fin 2 → D) :
    (formMatrix E f).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (formMatrix_hermitian E f)
  intro c
  convert E.positive (∑ i, c i • f i) using 1
  simp [formMatrix, dotProduct, Matrix.mulVec, map_add, map_smul, map_smulₛₗ,
    LinearMap.add_apply, LinearMap.smul_apply, Fin.sum_univ_two,
    mul_add, mul_comm, mul_left_comm]
  ring

/-- Lift the identity matrix along the pair, giving its span projection for an orthonormal pair. -/
def projection (f : Fin 2 → H) : H →L[ℂ] H := lift f 1

theorem projection_apply (f : Fin 2 → H) (x : H) :
    projection f x = ∑ i, inner ℂ (f i) x • f i := by
  simp [projection, lift_apply, Matrix.one_apply]

theorem projection_on_vector {f : Fin 2 → H} (hf : Orthonormal ℂ f) (i : Fin 2) :
    projection f (f i) = f i := by
  simp [projection, lift_on_vector hf, Matrix.one_apply]

theorem projection_idempotent {f : Fin 2 → H} (hf : Orthonormal ℂ f) :
    projection f * projection f = projection f := by
  ext x
  simp only [mul_apply_eq_comp, projection_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf.inner_right_fintype]

theorem projection_selfAdjoint (f : Fin 2 → H) : IsSelfAdjoint (projection f) :=
  lift_selfAdjoint f Matrix.isHermitian_one

theorem projection_orthogonal {f : Fin 2 → H} (hf : Orthonormal ℂ f) (x : H) :
    ∀ i, inner ℂ (f i) (x - projection f x) = 0 := by
  intro i
  rw [inner_sub_right, projection_apply, hf.inner_right_fintype, sub_self]

theorem lift_annihilates_orthogonal (f : Fin 2 → H) (M : H2) {x : H}
    (hx : ∀ i, inner ℂ (f i) x = 0) : lift f M x = 0 := by
  simp [lift_apply, hx]

/-- The eigenvector block is derived from the bounded operator, not postulated. -/
theorem operator_times_projection (G : H →L[ℂ] H) (f : Fin 2 → H)
    (occ : Fin 2 → ℝ) (heig : ∀ i, G (f i) = (occ i : ℂ) • f i) :
    G * projection f = lift f (Matrix.diagonal (fun i => (occ i : ℂ))) := by
  ext x
  change G (projection f x) = lift f (Matrix.diagonal (fun i => (occ i : ℂ))) x
  rw [projection_apply, map_sum, lift_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, heig, smul_smul]
  simp [Matrix.diagonal_apply, mul_comm]

theorem projection_times_operator (G : H →L[ℂ] H) (hG : IsSelfAdjoint G)
    (f : Fin 2 → H) (occ : Fin 2 → ℝ) (heig : ∀ i, G (f i) = (occ i : ℂ) • f i) :
    projection f * G = lift f (Matrix.diagonal (fun i => (occ i : ℂ))) := by
  have h := congrArg star (operator_times_projection G f occ heig)
  have hd : (Matrix.diagonal (fun i => (occ i : ℂ))).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [IsSelfAdjoint]
  simpa only [star_mul, hG.star_eq, (projection_selfAdjoint f).star_eq,
    (lift_selfAdjoint f hd).star_eq] using h

/-- Actual operator decomposition into the eigenvector block and a compressed positive tail. -/
theorem operator_decomposition (G : H →L[ℂ] H) (hG : IsSelfAdjoint G)
    {f : Fin 2 → H} (hf : Orthonormal ℂ f) (occ : Fin 2 → ℝ)
    (heig : ∀ i, G (f i) = (occ i : ℂ) • f i) :
    G = lift f (Matrix.diagonal (fun i => (occ i : ℂ))) +
      (1 - projection f) * G * (1 - projection f) := by
  have hgp := operator_times_projection G f occ heig
  have hpg := projection_times_operator G hG f occ heig
  have hpp := projection_idempotent hf
  have hpgp : projection f * G * projection f = G * projection f := by
    rw [hpg, ← hgp, mul_assoc, hpp]
  calc
    G = G * projection f + (1 - projection f) * G * (1 - projection f) := by
      have hdp : lift f (Matrix.diagonal (fun i => (occ i : ℂ))) * projection f =
          lift f (Matrix.diagonal (fun i => (occ i : ℂ))) := by
        rw [← hgp, mul_assoc, hpp]
      noncomm_ring [hpg, hgp, hdp]
    _ = _ := by rw [hgp]

theorem positive_tail (G : H →L[ℂ] H) (hG : G.IsPositive) (f : Fin 2 → H) :
    ((1 - projection f) * G * (1 - projection f)).IsPositive := by
  have hs : IsSelfAdjoint (1 - projection f) := (IsSelfAdjoint.one _).sub (projection_selfAdjoint f)
  have h := hG.conj_adjoint (1 - projection f)
  change ((1 - projection f) * G * (1 - projection f).adjoint).IsPositive at h
  change (1 - projection f).adjoint = 1 - projection f at hs
  rwa [hs] at h


/-- The actual finite-dimensional restriction of the bounded finite-rank operator. -/
def spanRestriction (f : Fin 2 → H) (M : H2) :
    Submodule.span ℂ (Set.range f) →ₗ[ℂ] Submodule.span ℂ (Set.range f) where
  toFun x := ⟨lift f M x, lift_mem_span f M x⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' a x := by apply Subtype.ext; simp

theorem spanRestriction_matrix {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) :
    LinearMap.toMatrix (Basis.span hf.linearIndependent) (Basis.span hf.linearIndependent)
      (spanRestriction f M) = M := by
  let b := Basis.span hf.linearIndependent
  change LinearMap.toMatrix b b (spanRestriction f M) = M
  ext i j
  rw [LinearMap.toMatrix_apply]
  have h : spanRestriction f M (b j) = ∑ k, M k j • b k := by
    apply Subtype.ext
    simpa [spanRestriction, b, Basis.span_apply] using lift_on_vector hf M j
  rw [h, map_sum]
  fin_cases i <;> simp

/-- Basis-independent algebraic trace on the actual finite supported span. -/
theorem spanRestriction_trace {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) :
    LinearMap.trace ℂ (Submodule.span ℂ (Set.range f)) (spanRestriction f M) = Matrix.trace M := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Basis.span hf.linearIndependent),
    spanRestriction_matrix hf]

theorem numberIncrement_eq_actual_trace {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) :
    numberIncrement f (lift f M) =
      LinearMap.trace ℂ (Submodule.span ℂ (Set.range f)) (spanRestriction f M) := by
  rw [numberIncrement_lift hf, spanRestriction_trace hf]

theorem lift_finite_rank {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) :
    FiniteDimensional ℂ (LinearMap.range (lift f M).toLinearMap) := by
  have h : LinearMap.range (lift f M).toLinearMap ≤ Submodule.span ℂ (Set.range f) := by
    rintro _ ⟨x, rfl⟩
    exact lift_mem_span f M x
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    Module.Finite.of_basis (Basis.span hf.linearIndependent)
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem lift_rank_at_most_two {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2) :
    Module.finrank ℂ (LinearMap.range (lift f M).toLinearMap) ≤ 2 := by
  have h : LinearMap.range (lift f M).toLinearMap ≤ Submodule.span ℂ (Set.range f) := by
    rintro _ ⟨x, rfl⟩
    exact lift_mem_span f M x
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    Module.Finite.of_basis (Basis.span hf.linearIndependent)
  have hdim := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective h)
  simpa [Module.finrank_eq_card_basis (Basis.span hf.linearIndependent)] using hdim

end Hilbert
end C112
