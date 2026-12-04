/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! Positive eigenfamilies from finite definite trial spaces. -/

@[expose] public section

open ComplexInnerProductSpace
open scoped BigOperators
open Module.End

namespace C112.PositiveModes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strictly positive trial space of greater dimension supplies another unit positive
eigenvector, orthogonal to a given finite collection of positive-part eigenvectors. -/
theorem exists_orthogonal_mode (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator ((posPart A : H →L[ℂ] H) : H → H)) {n : ℕ} (v : Fin n → H) (c : Fin
      n → ℝ)
    (hv : ∀ i, (posPart A) (v i) = (c i : ℂ) • v i)
    (f : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] H)
    (hf : ∀ x, x ≠ 0 → 0 < (⟪A (f x), f x⟫).re) :
    ∃ w : H, ∃ r : ℝ, ‖w‖ = 1 ∧ 0 < r ∧ (posPart A) w = (r : ℂ) • w ∧
      A w = (r : ℂ) • w ∧ (∀ i, ⟪v i, w⟫ = 0) := by
  classical
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hvW (i : Fin n) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have hWdim : Module.finrank ℂ W ≤ n := by
    change Set.finrank ℂ (Set.range v) ≤ n
    simpa only [Fintype.card_fin] using (finrank_range_le_card (R := ℂ) v)
  let p := (W.orthogonalProjectionOnto ∘L f).toLinearMap
  have hker : p.ker ≠ ⊥ := by
    intro h
    have hpdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_euclideanSpace_fin] at hpdim
    omega
  obtain ⟨z, hz, hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have horth : f z ∈ Wᗮ := by
    have hz' : f z ∈ W.orthogonalProjectionOnto.ker := hz
    rwa [W.ker_orthogonalProjectionOnto] at hz'
  have hP : (posPart A).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.posPart_nonneg A)
  have hN : (negPart A).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.negPart_nonneg A)
  have hW (y : H) (hy : y ∈ W) : (posPart A) y ∈ W := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨i, rfl⟩ := h
      rw [hv]
      exact W.smul_mem _ (hvW i)
    | zero => simp
    | add x y hx hy ihx ihy => simpa [map_add] using W.add_mem ihx ihy
    | smul a x hx ih => simpa [map_smul] using W.smul_mem a ih
  have hWi (x : H) (hx : x ∈ Wᗮ) : (posPart A) x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [hP.inner_left_eq_inner_right]
    exact (W.mem_orthogonal' x).mp hx _ (hW y hy)
  let R : Wᗮ →L[ℂ] Wᗮ := (posPart A).restrict hWi
  have hRc : IsCompactOperator R := hc.restrict' hWi
  have hRs : R.IsSymmetric := hP.isSymmetric.restrict_invariant hWi
  have hR0 : R ≠ 0 := by
    intro h0
    have hzero : R (⟨f z, horth⟩ : Wᗮ) = 0 := by simp [h0]
    have hzero' : (posPart A) (f z) = 0 := congrArg Subtype.val hzero
    have hsplit : A (f z) = (posPart A) (f z) - (negPart A) (f z) := by
      rw [← sub_apply, CFC.posPart_sub_negPart A hA]
    have hzpos := hf z hz₀
    rw [hsplit, hzero', zero_sub, inner_neg_left, Complex.neg_re] at hzpos
    exact (not_lt_of_ge (hN.re_inner_nonneg_left (f z))) (neg_pos.mp hzpos)
  obtain ⟨μ, hμ, hμ₀⟩ : ∃ μ, HasEigenvalue R.toLinearMap μ ∧ μ ≠ 0 := by
    by_contra! h
    exact hR0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hRc hRs).mp h)
  obtain ⟨y, hy, hy₀⟩ := hμ.exists_hasEigenvector
  have hey : (posPart A) (y : H) = μ • (y : H) := by
    exact congrArg Subtype.val (mem_eigenspace_iff.mp hy)
  have hyH₀ : (y : H) ≠ 0 := fun h => hy₀ (Subtype.ext h)
  have hreal : (μ.re : ℂ) = μ := RCLike.conj_eq_iff_re.mp (hRs.conj_eigenvalue_eq_self hμ)
  have hμre : 0 < μ.re := by
    have hdiag := hP.re_inner_nonneg_right (y : H)
    change 0 ≤ (⟪(y : H), (posPart A) (y : H)⟫).re at hdiag
    rw [hey, inner_smul_right, ← hreal, Complex.re_ofReal_mul] at hdiag
    have hself : (⟪(y : H), (y : H)⟫).re = ‖(y : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hself] at hdiag
    have hn : 0 < ‖(y : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyH₀)
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right hn).mp hdiag) (by
      intro h
      exact hμ₀ (by rw [← hreal, ← h]; simp))
  let q : ℂ := (‖(y : H)‖⁻¹ : ℝ)
  let w : H := q • (y : H)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hyH₀)]
  have hwe : (posPart A) w = μ • w := by
    change (posPart A) (q • (y : H)) = μ • q • (y : H)
    simp [hey, smul_smul, mul_comm q μ]
  have hNw : (negPart A) w = 0 := by
    have hzero : (negPart A) ((posPart A) w) = 0 := by
      exact DFunLike.congr_fun (CFC.negPart_mul_posPart A) w
    rw [hwe, map_smul, smul_eq_zero] at hzero
    exact hzero.resolve_left hμ₀
  have hAw : A w = μ • w := by
    rw [← CFC.posPart_sub_negPart A hA, sub_apply, hwe, hNw, sub_zero]
  refine ⟨w, μ.re, hw, hμre, hreal ▸ hwe, hreal ▸ hAw, fun i => ?_⟩
  rw [inner_smul_right, (W.mem_orthogonal (y : H)).mp y.property _ (hvW i), mul_zero]

/-- The actual positive part need only be compact to extract arbitrarily many
orthonormal positive eigenmodes of the original self-adjoint operator. -/
theorem exists_orthonormal_modes (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hc : IsCompactOperator ((posPart A : H →L[ℂ] H) : H → H))
    (htrial : ∀ n : ℕ, ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] H,
      ∀ x, x ≠ 0 → 0 < (⟪A (f x), f x⟫).re) :
    ∀ n : ℕ, ∃ v : Fin n → H, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      (∀ i, 0 < c i ∧ (posPart A) (v i) = (c i : ℂ) • v i ∧ A (v i) = (c i : ℂ) • v i) := by
  classical
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, orthonormal_iff_ite.mpr (fun i => i.elim0),
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v, c, hv, hc'⟩ := ih
    obtain ⟨f, hf⟩ := htrial (n + 1)
    obtain ⟨w, r, hw, hr, hwe, hAw, horth⟩ :=
      exists_orthogonal_mode A hA hc v c (fun i => (hc' i).2.1) f hf
    refine ⟨Fin.cons w v, Fin.cons r c, orthonormal_iff_ite.mpr ?_, ?_⟩
    · intro i j
      refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
        (fun i => Fin.cases ?_ (fun j => ?_) j) i
      · simp [inner_self_eq_norm_sq_to_K, hw]
      · simpa [Ne.symm (Fin.succ_ne_zero j)] using inner_eq_zero_symm.mp (horth j)
      · simpa using horth i
      · simpa using orthonormal_iff_ite.mp hv i j
    · exact Fin.cases (by simpa using And.intro hr (And.intro hwe hAw))
        (fun i => by simpa using hc' i)


end C112.PositiveModes
