/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ExteriorFactor
public import LeanPool.C182DirectionalRank.C182Rank.CompactDiagonalization
public import LeanPool.C182DirectionalRank.C182Rank.SpectralCount

/-! Real bounded exterior synthesis, its Gram quadratic form, and a
complete spectral basis whenever the actual Gram minus identity is compact. -/

@[expose] public section

noncomputable section
namespace C182Rank
open U22V U22P ContinuousLinearMap WithLp
variable {I K F : Type*} [Fintype I] [Fintype K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

omit [CompleteSpace F] in
/-- The continuous linear map that attaches the coordinate vector `u` to a field. -/
def tagField (u : EuclideanSpace ℂ K) : F →L[ℂ] PiLp 2 (fun _ : K => F) :=
  LinearMap.mkContinuous
    ({ toFun := exteriorTagged u
       map_add' := by intro v w; ext j; simp [exteriorTagged, PiLp.add_apply, smul_add]
       map_smul' := by
         intro c v; ext j; simp [exteriorTagged, PiLp.smul_apply, smul_smul, mul_comm] } :
      F →ₗ[ℂ] PiLp 2 (fun _ : K => F))
    ‖u‖ (fun z => (exteriorTagged_norm u z).le)

/-- Apply each exterior map, attach its tag and sum the resulting fields. -/
def tagSynth (u : I → EuclideanSpace ℂ K) (W : ∀ i, H i →L[ℂ] F) :
    PiLp 2 H →L[ℂ] PiLp 2 (fun _ : K => F) :=
  ∑ i, (tagField (u i)).comp ((W i).comp (PiLp.proj 2 H i))

omit [CompleteSpace F] [∀ i, CompleteSpace (H i)] in
theorem tagSynth_apply (u : I → EuclideanSpace ℂ K) (W : ∀ i, H i →L[ℂ] F) (v : PiLp 2 H) :
    tagSynth u W v = ∑ i, exteriorTagged (u i) (W i (v i)) := by
  simp [tagSynth, sum_apply, tagField, PiLp.proj_apply]

section Gram
universe u
variable {X : Type u} {Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The positive Gram operator obtained by composing a map with its adjoint. -/
def gram (Z : X →L[ℂ] Y) := adjoint Z ∘L Z

theorem gram_symmetric (Z : X →L[ℂ] Y) : (gram Z).IsSymmetric := by
  intro v w
  change inner ℂ (adjoint Z (Z v)) w = inner ℂ v (adjoint Z (Z w))
  rw [adjoint_inner_left, adjoint_inner_right]

theorem gram_energy (Z : X →L[ℂ] Y) (v : X) : (inner ℂ v (gram Z v)).re = ‖Z v‖^2 :=
  (Z.apply_norm_sq_eq_inner_adjoint_right v).symm

theorem compact_gram_spectral_basis (Z : X →L[ℂ] Y)
    (hc : IsCompactOperator (gram Z - ContinuousLinearMap.id ℂ X)) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ X) (x : ι → ℝ),
      ∀ i, gram Z (b i) = (x i : ℂ) • b i := by
  let T := gram Z - ContinuousLinearMap.id ℂ X
  have hs : T.IsSymmetric := (gram_symmetric Z).sub LinearMap.IsSymmetric.id
  obtain ⟨ι, b, x, he⟩ := compact_real_eigenbasis T hc hs
  refine ⟨ι,b,fun i => x i + 1, ?_⟩
  intro i
  have ht : gram Z (b i) - b i = (x i : ℂ) • b i := he i
  simpa [add_smul] using sub_eq_iff_eq_add.mp ht

theorem gram_trial_count {ι : Type*} (Z : X →L[ℂ] Y) (b : HilbertBasis ι ℂ X) (x : ι → ℝ)
    (he : ∀ i, gram Z (b i) = (x i : ℂ) • b i) (V : Submodule ℂ X) (q : ℝ)
    (ht : ∀ v ∈ V, ‖Z v‖ ≤ q * ‖v‖) :
    ∃ s : Finset ι, s.card = Module.finrank ℂ V ∧ ∀ i ∈ s, x i ≤ q^2 := by
  apply minmax_eigenindex_count b (gram Z) (gram_symmetric Z) x he (q^2) V
  intro v hv
  rw [gram_energy, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht v hv) 2

end Gram
end C182Rank
