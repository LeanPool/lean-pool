/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.ExternalTensorH1Energy
public import LeanPool.AtiyahSinger.Analysis.ExternalTensorH1Global
public import LeanPool.AtiyahSinger.Analysis.HilbertTensorCompletion

/-!
# The two mixed tensor inclusions of geometric H1

Public module ID: M0613.

The exact product energy identity controls each mixed Hilbert tensor norm on
all finite sums of original smooth tensors. The natural H1-to-H0 inclusions
are contractions, so the common zeroth-order energy is bounded by either
mixed energy. Geometric H1 density then extends these literal tensor maps.
These are the bounded input maps for the two factorwise operator actions.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory UniformSpace
open scoped Manifold ContDiff TensorProduct SchwartzMap


variable {n m r s : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  {E : M → Type*} {F : N → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [∀ y, NormedAddCommGroup (F y)] [∀ y, NormedSpace ℂ (F y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [FiberBundle (EuclideanSpace ℂ (Fin s)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s)) F]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsSmoothComplexBundle (n := m) (r := s) F]

variable [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
  [CompactSpace M] [CompactSpace N]

private theorem tensor_mapL_norm_le_of_factorization
    {E F A B C D : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (P : E ⊗[ℂ] F →ₗ[ℂ] A ⊗[ℂ] B) (Q : E ⊗[ℂ] F →ₗ[ℂ] C ⊗[ℂ] D)
    (L : A →L[ℂ] C) (R : B →L[ℂ] D) (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (h : ∀ x y, TensorProduct.mapL L R (P (x ⊗ₜ[ℂ] y)) = Q (x ⊗ₜ[ℂ] y))
    (z : E ⊗[ℂ] F) : ‖Q z‖ ≤ ‖P z‖ := by
  let K := TensorProduct.mapL L R
  have hK : ‖K‖ ≤ 1 :=
    (TensorProduct.norm_mapL_le L R).trans (by
      simpa only [mul_one] using mul_le_mul hL hR (norm_nonneg R) zero_le_one)
  have hcomm : K (P z) = Q z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact h x y
    | add u v hu hv => simp only [map_add, hu, hv]
  exact (congrArg norm hcomm).symm.le.trans
    ((K.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hK))

private theorem exists_contracting_tensor_extensions
    {E F X A₀ A₁ B₀ B₁ : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀]
    [NormedAddCommGroup A₁] [InnerProductSpace ℂ A₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℂ B₀]
    [NormedAddCommGroup B₁] [InnerProductSpace ℂ B₁]
    (T : E ⊗[ℂ] F →ₗ[ℂ] X) (J₁ : E ⊗[ℂ] F →ₗ[ℂ] A₁ ⊗[ℂ] B₀)
    (J₂ : E ⊗[ℂ] F →ₗ[ℂ] A₀ ⊗[ℂ] B₁) (J₀ : E ⊗[ℂ] F →ₗ[ℂ] A₀ ⊗[ℂ] B₀)
    (I₁ : A₁ →L[ℂ] A₀) (I₂ : B₁ →L[ℂ] B₀) (hI₁ : ‖I₁‖ ≤ 1) (hI₂ : ‖I₂‖ ≤ 1)
    (h₁ : ∀ u v, TensorProduct.mapL I₁ (ContinuousLinearMap.id ℂ B₀) (J₁ (u ⊗ₜ[ℂ] v)) =
      J₀ (u ⊗ₜ[ℂ] v))
    (h₂ : ∀ u v, TensorProduct.mapL (ContinuousLinearMap.id ℂ A₀) I₂ (J₂ (u ⊗ₜ[ℂ] v)) =
      J₀ (u ⊗ₜ[ℂ] v))
    (h : ∀ u u' v v', inner ℂ (T (u ⊗ₜ[ℂ] v)) (T (u' ⊗ₜ[ℂ] v')) =
      inner ℂ (J₁ (u ⊗ₜ[ℂ] v)) (J₁ (u' ⊗ₜ[ℂ] v')) +
        inner ℂ (J₂ (u ⊗ₜ[ℂ] v)) (J₂ (u' ⊗ₜ[ℂ] v')) -
          inner ℂ (J₀ (u ⊗ₜ[ℂ] v)) (J₀ (u' ⊗ₜ[ℂ] v')))
    (hdense : DenseRange T) :
    ∃ L : X →L[ℂ] Completion (A₁ ⊗[ℂ] B₀), ∃ R : X →L[ℂ] Completion (A₀ ⊗[ℂ] B₁),
      ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧ (∀ z, L (T z) = ↑(J₁ z)) ∧ ∀ z, R (T z) = ↑(J₂ z) := by
  have h00left := tensor_mapL_norm_le_of_factorization J₁ J₀ I₁
    (ContinuousLinearMap.id ℂ B₀) hI₁ ContinuousLinearMap.norm_id_le h₁
  have h00right := tensor_mapL_norm_le_of_factorization J₂ J₀ (ContinuousLinearMap.id ℂ A₀)
    I₂ ContinuousLinearMap.norm_id_le hI₂ h₂
  have henergy := tensor_norm_sq_eq_of_pure_tensor T J₁ J₂ J₀ h
  have hleft (z : E ⊗[ℂ] F) : ‖J₁ z‖ ≤ ‖T z‖ := by
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h00right z)
    have he := henergy z
    nlinarith [norm_nonneg (T z), norm_nonneg (J₁ z)]
  have hright (z : E ⊗[ℂ] F) : ‖J₂ z‖ ≤ ‖T z‖ := by
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h00left z)
    have he := henergy z
    nlinarith [norm_nonneg (T z), norm_nonneg (J₂ z)]
  let L₀ := (Completion.toComplL (S := ℂ)).toLinearMap.comp J₁
  let R₀ := (Completion.toComplL (S := ℂ)).toLinearMap.comp J₂
  have hL₀ (z : E ⊗[ℂ] F) : ‖L₀ z‖ ≤ 1 * ‖T z‖ := by
    simpa only [L₀, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Completion.coe_toComplL, Completion.norm_coe, one_mul] using hleft z
  have hR₀ (z : E ⊗[ℂ] F) : ‖R₀ z‖ ≤ 1 * ‖T z‖ := by
    simpa only [R₀, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Completion.coe_toComplL, Completion.norm_coe, one_mul] using hright z
  exact ⟨L₀.extendOfNorm T, R₀.extendOfNorm T,
    L₀.opNorm_extendOfNorm_le hdense (by norm_num) hL₀,
    R₀.opNorm_extendOfNorm_le hdense (by norm_num) hR₀,
    L₀.extendOfNorm_eq hdense ⟨1, hL₀⟩, R₀.extendOfNorm_eq hdense ⟨1, hR₀⟩⟩

private theorem mapL_map_tmul_of_commuting_maps
    {E F U V X Y : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (A : U →L[ℂ] X) (B : V →L[ℂ] Y) (i : E →ₗ[ℂ] U) (j : F →ₗ[ℂ] V)
    (i' : E →ₗ[ℂ] X) (j' : F →ₗ[ℂ] Y)
    (hi : ∀ u, A (i u) = i' u) (hj : ∀ v, B (j v) = j' v) :
    ∀ u v, TensorProduct.mapL A B (TensorProduct.map i j (u ⊗ₜ[ℂ] v)) =
      TensorProduct.map i' j' (u ⊗ₜ[ℂ] v) := by
  intro u v
  simp only [TensorProduct.map_tmul, TensorProduct.mapL_tmul, hi, hj]

private theorem denseRange_of_dense_span_of_tmul {E F X : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    (T : E ⊗[ℂ] F →ₗ[ℂ] X) (f : E → F → X)
    (hT : ∀ u v, T (u ⊗ₜ[ℂ] v) = f u v)
    (h : Dense (Submodule.span ℂ (Set.range fun w : E × F ↦ f w.1 w.2) : Set X)) :
    DenseRange T := by
  have hspan : Submodule.span ℂ (Set.range fun w : E × F ↦ f w.1 w.2) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨u ⊗ₜ[ℂ] v, hT u v⟩
  exact h.mono hspan

private theorem tensorInner_eq_of_mixed_pure_values
    {E F X A₀ A₁ B₀ B₁ : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀]
    [NormedAddCommGroup A₁] [InnerProductSpace ℂ A₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℂ B₀]
    [NormedAddCommGroup B₁] [InnerProductSpace ℂ B₁]
    (T : E ⊗[ℂ] F → X) (L : E ⊗[ℂ] F → A₁ ⊗[ℂ] B₀)
    (R : E ⊗[ℂ] F → A₀ ⊗[ℂ] B₁) (C : E ⊗[ℂ] F → A₀ ⊗[ℂ] B₀)
    (p : E → F → X) (i₀ : E → A₀) (i₁ : E → A₁) (j₀ : F → B₀) (j₁ : F → B₁)
    (hT : ∀ u v, T (u ⊗ₜ[ℂ] v) = p u v)
    (hL : ∀ u v, L (u ⊗ₜ[ℂ] v) = i₁ u ⊗ₜ[ℂ] j₀ v)
    (hR : ∀ u v, R (u ⊗ₜ[ℂ] v) = i₀ u ⊗ₜ[ℂ] j₁ v)
    (hC : ∀ u v, C (u ⊗ₜ[ℂ] v) = i₀ u ⊗ₜ[ℂ] j₀ v)
    (h : ∀ u u' v v', inner ℂ (p u v) (p u' v') =
      inner ℂ (i₁ u) (i₁ u') * inner ℂ (j₀ v) (j₀ v') +
        inner ℂ (i₀ u) (i₀ u') * inner ℂ (j₁ v) (j₁ v') -
        inner ℂ (i₀ u) (i₀ u') * inner ℂ (j₀ v) (j₀ v')) :
    ∀ u u' v v', inner ℂ (T (u ⊗ₜ[ℂ] v)) (T (u' ⊗ₜ[ℂ] v')) =
      inner ℂ (L (u ⊗ₜ[ℂ] v)) (L (u' ⊗ₜ[ℂ] v')) +
        inner ℂ (R (u ⊗ₜ[ℂ] v)) (R (u' ⊗ₜ[ℂ] v')) -
        inner ℂ (C (u ⊗ₜ[ℂ] v)) (C (u' ⊗ₜ[ℂ] v')) := by
  simpa only [hT, hL, hR, hC, TensorProduct.inner_tmul] using h

/-- The two mixed tensor extensions are contractions and preserve the actual pure tensors. -/
abbrev HasMixedTensorExtensions
    {E F X A₀ A₁ B₀ B₁ : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀]
    [NormedAddCommGroup A₁] [InnerProductSpace ℂ A₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℂ B₀]
    [NormedAddCommGroup B₁] [InnerProductSpace ℂ B₁]
    (p : E → F → X) (i₀ : E →ₗ[ℂ] A₀) (i₁ : E →ₗ[ℂ] A₁)
    (j₀ : F →ₗ[ℂ] B₀) (j₁ : F →ₗ[ℂ] B₁) : Prop :=
  ∃ L : X →L[ℂ] Completion (A₁ ⊗[ℂ] B₀), ∃ R : X →L[ℂ] Completion (A₀ ⊗[ℂ] B₁),
    ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
      (∀ u v, L (p u v) = ↑(i₁ u ⊗ₜ[ℂ] j₀ v)) ∧
      ∀ u v, R (p u v) = ↑(i₀ u ⊗ₜ[ℂ] j₁ v)

private theorem exists_mixedTensorExtensions
    {E F X A₀ A₁ B₀ B₁ : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀]
    [NormedAddCommGroup A₁] [InnerProductSpace ℂ A₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℂ B₀]
    [NormedAddCommGroup B₁] [InnerProductSpace ℂ B₁]
    (p : E → F → X)
    (hlinearization : ∃ T : E ⊗[ℂ] F →ₗ[ℂ] X,
      DenseRange T ∧ ∀ u v, T (u ⊗ₜ[ℂ] v) = p u v)
    (i₀ : E →ₗ[ℂ] A₀) (i₁ : E →ₗ[ℂ] A₁) (j₀ : F →ₗ[ℂ] B₀) (j₁ : F →ₗ[ℂ] B₁)
    (I₁ : A₁ →L[ℂ] A₀) (I₂ : B₁ →L[ℂ] B₀) (hI₁ : ‖I₁‖ ≤ 1) (hI₂ : ‖I₂‖ ≤ 1)
    (hi : ∀ u, I₁ (i₁ u) = i₀ u) (hj : ∀ v, I₂ (j₁ v) = j₀ v)
    (h : ∀ u u' v v', inner ℂ (p u v) (p u' v') =
      inner ℂ (i₁ u) (i₁ u') * inner ℂ (j₀ v) (j₀ v') +
        inner ℂ (i₀ u) (i₀ u') * inner ℂ (j₁ v) (j₁ v') -
        inner ℂ (i₀ u) (i₀ u') * inner ℂ (j₀ v) (j₀ v')) :
    HasMixedTensorExtensions p i₀ i₁ j₀ j₁ := by
  obtain ⟨T, hdense, hT⟩ := hlinearization
  let left := TensorProduct.map i₁ j₀
  let right := TensorProduct.map i₀ j₁
  let zero := TensorProduct.map i₀ j₀
  have hleft := mapL_map_tmul_of_commuting_maps I₁ (ContinuousLinearMap.id ℂ B₀)
    i₁ j₀ i₀ j₀ hi (fun _ ↦ rfl)
  have hright := mapL_map_tmul_of_commuting_maps (ContinuousLinearMap.id ℂ A₀) I₂
    i₀ j₁ i₀ j₀ (fun _ ↦ rfl) hj
  have hpure := tensorInner_eq_of_mixed_pure_values T left right zero p i₀ i₁ j₀ j₁ hT
    (TensorProduct.map_tmul i₁ j₀) (TensorProduct.map_tmul i₀ j₁)
    (TensorProduct.map_tmul i₀ j₀) h
  obtain ⟨L, R, hL, hR, hLapply, hRapply⟩ := exists_contracting_tensor_extensions
    T left right zero I₁ I₂ hI₁ hI₂ hleft hright hpure hdense
  refine ⟨L, R, hL, hR, ?_, ?_⟩ <;> intro u v
  · simpa only [hT, left, TensorProduct.map_tmul] using hLapply (u ⊗ₜ[ℂ] v)
  · simpa only [hT, right, TensorProduct.map_tmul] using hRapply (u ⊗ₜ[ℂ] v)

/-- The actual smooth external tensor section, bilinear in its two factors. -/
def externalTensorSectionBilinear :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := externalTensorFiberNormedAddCommGroup (r := r) (s := s) E F
    letI := externalTensorFiberNormedSpace (r := r) (s := s) E F
    letI := externalTensorTopology (r := r) (s := s) E F
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s) E F
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s) E F
    smoothSections (n := n) (r := r) E →ₗ[ℂ] smoothSections (n := m) (r := s) F →ₗ[ℂ]
      smoothSections (n := n + m) (r := r * s) (externalTensorFiber E F) :=
  LinearMap.mk₂ ℂ (externalTensorSection E F)
    (by
      intro u v w
      apply Subtype.ext
      funext z
      exact TensorProduct.add_tmul _ _ _)
    (by
      intro c u v
      apply Subtype.ext
      funext z
      exact (TensorProduct.smul_tmul' _ _ _).symm)
    (by
      intro u v w
      apply Subtype.ext
      funext z
      exact TensorProduct.tmul_add _ _ _)
    (by
      intro c u v
      apply Subtype.ext
      funext z
      exact TensorProduct.tmul_smul _ _ _)

omit [SecondCountableTopology M] [SecondCountableTopology N] in
private theorem externalTensorH1_dense_core
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := m) (r := s) F) :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := externalTensorFiberNormedAddCommGroup (r := r) (s := s) E F
    letI := externalTensorFiberNormedSpace (r := r) (s := s) E F
    letI := externalTensorTopology (r := r) (s := s) E F
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s) E F
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s) E F
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r) (s := s) E F
    let C := externalTensorPresentation A B
    let SE := smoothSections (n := n) (r := r) E
    let SF := smoothSections (n := m) (r := s) F
    let p (u : SE) (v : SF) := C.smoothToSobolev 1 (externalTensorSection E F u v)
    (∃ T : SE ⊗[ℂ] SF →ₗ[ℂ] C.SobolevSpace 1, DenseRange T ∧
      ∀ u v, T (u ⊗ₜ[ℂ] v) = p u v) ∧
    ∀ u u' v v', inner ℂ (p u v) (p u' v') =
      inner ℂ (A.smoothToSobolev 1 u) (A.smoothToSobolev 1 u') *
          inner ℂ (B.smoothToSobolev 0 v) (B.smoothToSobolev 0 v') +
        inner ℂ (A.smoothToSobolev 0 u) (A.smoothToSobolev 0 u') *
          inner ℂ (B.smoothToSobolev 1 v) (B.smoothToSobolev 1 v') -
        inner ℂ (A.smoothToSobolev 0 u) (A.smoothToSobolev 0 u') *
          inner ℂ (B.smoothToSobolev 0 v) (B.smoothToSobolev 0 v') := by
  intro C SE SF p
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := externalTensorFiberNormedAddCommGroup (r := r) (s := s) E F
  let := externalTensorFiberNormedSpace (r := r) (s := s) E F
  let := externalTensorTopology (r := r) (s := s) E F
  let := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s) E F
  let := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s) E F
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r) (s := s) E F
  let bMap := externalTensorSectionBilinear (n := n) (m := m) (r := r) (s := s) (E := E) (F := F)
  let T : SE ⊗[ℂ] SF →ₗ[ℂ] C.SobolevSpace 1 :=
    (C.smoothToSobolev 1).comp (TensorProduct.lift bMap)
  have hT (u : SE) (v : SF) :
      T (u ⊗ₜ[ℂ] v) = p u v := rfl
  refine ⟨⟨T, denseRange_of_dense_span_of_tmul T _ hT
    (dense_span_externalTensorH1 (E := E) (F := F) C), hT⟩, ?_⟩
  exact inner_smoothToSobolev_one_externalTensor A B

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- Geometric product H1 maps contractively into each original mixed Sobolev tensor space. -/
theorem exists_externalTensorH1_mixed_maps
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := m) (r := s) F) :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := externalTensorFiberNormedAddCommGroup (r := r) (s := s) E F
    letI := externalTensorFiberNormedSpace (r := r) (s := s) E F
    letI := externalTensorTopology (r := r) (s := s) E F
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s) E F
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s) E F
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r) (s := s) E F
    let C := externalTensorPresentation A B
    let SE := smoothSections (n := n) (r := r) E
    let SF := smoothSections (n := m) (r := s) F
    let embed (u : SE) (v : SF) : C.SobolevSpace 1 :=
      C.smoothToSobolev 1 (externalTensorSection E F u v)
    let leftZero := A.smoothToSobolev 0
    let leftOne := A.smoothToSobolev 1
    let rightZero := B.smoothToSobolev 0
    let rightOne := B.smoothToSobolev 1
    HasMixedTensorExtensions embed leftZero leftOne rightZero rightOne := by
  intro C SE SF embed leftZero leftOne rightZero rightOne
  classical
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := externalTensorFiberNormedAddCommGroup (r := r) (s := s) E F
  let := externalTensorFiberNormedSpace (r := r) (s := s) E F
  let := externalTensorTopology (r := r) (s := s) E F
  let := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s) E F
  let := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s) E F
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r) (s := s) E F
  let core := externalTensorH1_dense_core A B
  let IL := A.sobolevInclusion 1 0 zero_le_one
  let IR := B.sobolevInclusion 1 0 zero_le_one
  have hIL : ‖IL‖ ≤ 1 := A.norm_sobolevInclusion_le 1 0 zero_le_one
  have hIR : ‖IR‖ ≤ 1 := B.norm_sobolevInclusion_le 1 0 zero_le_one
  have hL (u : SE) : IL (leftOne u) = leftZero u :=
    A.sobolevInclusion_smoothToSobolev 1 0 zero_le_one u
  have hR (v : SF) : IR (rightOne v) = rightZero v :=
    B.sobolevInclusion_smoothToSobolev 1 0 zero_le_one v
  have extension := exists_mixedTensorExtensions (X := C.SobolevSpace 1) embed
    core.1 leftZero leftOne rightZero rightOne IL IR hIL hIR hL hR core.2
  exact extension

end AtiyahSinger
