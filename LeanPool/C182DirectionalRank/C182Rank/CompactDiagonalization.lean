/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! An actual compact self-adjoint defect has a full Hilbert eigenbasis,
including the possibly infinite-dimensional zero space. No input list of
eigenvalues or completeness-of-eigenvectors premise is used. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Module End Submodule Filter
open scoped InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compact_real_eigenbasis (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) : ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (x : ι → ℝ),
    ∀ i, T (b i) = (x i : ℂ) • b i := by
  classical
  let P (μ : ℂ) := eigenspace T.toLinearMap μ
  let (μ : ℂ) : CompleteSpace (P μ) := (T.isClosed_eigenspace μ).completeSpace_coe
  choose J b _hb using fun μ : ℂ => exists_hilbertBasis ℂ (P μ)
  let ι := Σ μ : ℂ, J μ
  let v (i : ι) : H := b i.1 i.2
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (b μ).orthonormal)
  let Q := span ℂ (Set.range v)
  have hsp : (⨆ μ : ℂ, P μ) ≤ Q.topologicalClosure := by
    refine iSup_le fun μ y hy => ?_
    let w : P μ := ⟨y,hy⟩
    have hsum := ((b μ).hasSum_repr w).mapL (P μ).subtypeL
    apply Q.isClosed_topologicalClosure.mem_of_tendsto hsum
    refine Eventually.of_forall fun s => ?_
    apply Q.topologicalClosure.sum_mem
    intro i hi
    apply Q.le_topologicalClosure
    change (b μ).repr w i • v ⟨μ, i⟩ ∈ Q
    exact Q.smul_mem _ (subset_span ⟨⟨μ, i⟩, rfl⟩)
  have horth : Qᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← Q.orthogonal_closure]
    exact (Submodule.orthogonal_le hsp).trans (T.orthogonalComplement_iSup_eigenspaces_eq_bot hc
        hs).le
  let B := HilbertBasis.mkOfOrthogonalEqBot hv horth
  have hcoe : ⇑B = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv horth
  refine ⟨ι, B, (fun i => i.1.re), ?_⟩
  intro i
  rw [show B i = v i from congrFun hcoe i]
  have he : T (v i) = i.1 • v i :=
    mem_eigenspace_iff.mp (b i.1 i.2).property
  have hne : v i ≠ 0 := hv.ne_zero i
  have hval : HasEigenvalue T.toLinearMap i.1 :=
    hasEigenvalue_of_hasEigenvector ⟨(b i.1 i.2).property, hne⟩
  have hr : (i.1.re : ℂ) = i.1 := Complex.conj_eq_iff_re.mp (hs.conj_eigenvalue_eq_self hval)
  simpa only [hr] using he

end C182Rank
