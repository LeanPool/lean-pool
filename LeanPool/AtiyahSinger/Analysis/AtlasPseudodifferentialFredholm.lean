/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasFullSymbolParametrix
public import LeanPool.AtiyahSinger.Analysis.AtlasPseudodifferentialSobolev

import LeanPool.AtiyahSinger.Analysis.AtlasSobolevEmbedding
import LeanPool.AtiyahSinger.Analysis.Fredholm

/-!
# Sobolev and Fredholm realizations on the original finite-rank atlases

Public module ID: M0285.

A10: every actual atlas PDO has its unique bounded extension between the
original real-order atlas Sobolev completions. If its principal class has a
specified elliptic homogeneous representative, it has a two-sided parametrix,
Fredholm realizations and the original smooth kernel/cokernel index.

The smooth maps and completions retain independent locally varying fiber
ranks. No new norm or globally constant rank is imposed on the original fibers.
The smoothing remainder may couple different components. Ellipticity of the
given homogeneous data is a hypothesis; Fredholmness, a parametrix and finite
kernel/cokernel are conclusions. This is not a new definition of ellipticity
for the larger class of arbitrary nonhomogeneous full symbols.

Sources: SG III.3.17, III.4.7 and III.5.2--5.3. The finite atlas adaptation
is a project supplement of the local estimates and regularity argument.
The bounded Sobolev realizations retain the original section actions. The elliptic
parametrix, Fredholm property, and natural kernel/cokernel comparisons are proved
using that same action and its all-order smoothing residuals.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory Set
open scoped Manifold ContDiff SchwartzMap


variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  {F : M → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {A : SmoothComplexBundleAtlas (n := n) E}
  {B : SmoothComplexBundleAtlas (n := n) F}

namespace AtlasPseudodifferentialOperator

variable {m : ℝ} (P : AtlasPseudodifferentialOperator A B m)
  (L : AtlasBundlePresentation A) (K : AtlasBundlePresentation B)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- An all-order atlas smoothing map has one actual smooth output on every Sobolev input. -/
private theorem exists_smooth_lift_of_isAtlasSmoothingOperator
    (R : A.smoothSections →ₗ[ℂ] B.smoothSections) (hR : IsAtlasSmoothingOperator A B R)
    (s t : ℝ) (T : L.SobolevSpace s →L[ℂ] K.SobolevSpace t)
    (hT : ∀ v : A.smoothSections,
      T (L.smoothToSobolev s v) = K.smoothToSobolev t (R v)) (u : L.SobolevSpace s) :
    ∃ w : B.smoothSections, K.smoothToSobolev t w = T u := by
  classical
  -- Forgetting higher derivatives is bounded for the same finite localization norm.
  let forget (k : ℕ) : K.CkSectionSpace k →ₗ[ℂ] K.CkSectionSpace 0 := {
    toFun := fun v ↦ ⟨v.val, fun i ↦ (v.property i).of_le (by simp)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hforget (k : ℕ) (v : K.CkSectionSpace k) : ‖forget k v‖ ≤ ‖v‖ := by
    change ‖K.ckDerivativeCoordinates 0 (forget k v)‖ ≤ ‖K.ckDerivativeCoordinates k v‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by ext; omega
    subst i
    exact (norm_le_pi_norm (K.ckDerivativeCoordinates k v j) ⟨0, Nat.zero_lt_succ k⟩).trans
      (norm_le_pi_norm (K.ckDerivativeCoordinates k v) j)
  let F (k : ℕ) : K.CkSectionSpace k →L[ℂ] K.CkSectionSpace 0 :=
    (forget k).mkContinuous 1 (by simpa using hforget k)
  -- All finite-order extensions agree as actual C0 sections by the dense smooth formula.
  let order (k : ℕ) : ℝ := (n : ℝ) / 2 + k + 1
  have horder (k : ℕ) : (n : ℝ) / 2 + k < order k := by dsimp [order]; linarith
  choose T' hT' using fun k : ℕ ↦ hR L K s (order k)
  let V (k : ℕ) : L.SobolevSpace s →L[ℂ] K.CkSectionSpace k :=
    (K.sobolevToCk k (order k) (horder k)).comp (T' k)
  have hV (k : ℕ) (v : A.smoothSections) :
      V k (L.smoothToSobolev s v) = K.smoothToCk k (R v) := by
    simp only [V, ContinuousLinearMap.comp_apply, hT', K.sobolevToCk_smoothToSobolev]
  have hsame (k : ℕ) : (F k).comp (V k) = V 0 := by
    apply DFunLike.coe_injective
    apply (L.denseRange_smoothToSobolev s).equalizer
      ((F k).comp (V k)).continuous (V 0).continuous
    funext v
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hV]
    rfl
  let w₀ := V 0 u
  have hvalues (k : ℕ) : (V k u).val = w₀.val := by
    have h := congrArg (fun S : L.SobolevSpace s →L[ℂ] K.CkSectionSpace 0 ↦ S u) (hsame k)
    exact congrArg Subtype.val h
  have hw : B.IsSmoothSection w₀.val := by
    intro i
    apply contMDiffOn_infty.mpr
    intro k
    rw [← hvalues k]
    exact (V k u).property i
  let w : B.smoothSections := ⟨w₀.val, hw⟩
  -- Compare at one target order high enough both for C0 embedding and for the specified t.
  let a : ℝ := max t (order 0)
  have ha0 : (n : ℝ) / 2 + (0 : ℕ) < a := (horder 0).trans_le (le_max_right _ _)
  obtain ⟨S, hS⟩ := hR L K s a
  let W := (K.sobolevToCk 0 a ha0).comp S
  have hW : W = V 0 := by
    apply DFunLike.coe_injective
    apply (L.denseRange_smoothToSobolev s).equalizer W.continuous (V 0).continuous
    funext v
    simp only [Function.comp_apply, W, ContinuousLinearMap.comp_apply, hS,
      K.sobolevToCk_smoothToSobolev, hV]
  have hwS : K.smoothToSobolev a w = S u := by
    apply K.sobolevToCk_injective 0 a ha0
    rw [K.sobolevToCk_smoothToSobolev]
    change K.smoothToCk 0 w = W u
    rw [hW]
    rfl
  have hST : (K.sobolevInclusion a t (le_max_left _ _)).comp S = T := by
    apply DFunLike.coe_injective
    apply (L.denseRange_smoothToSobolev s).equalizer
      ((K.sobolevInclusion a t (le_max_left _ _)).comp S).continuous T.continuous
    funext v
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hS, hT,
      K.sobolevInclusion_smoothToSobolev]
  refine ⟨w, ?_⟩
  have h := congrArg (fun S : L.SobolevSpace s →L[ℂ] K.SobolevSpace t ↦ S u) hST
  simpa only [ContinuousLinearMap.comp_apply, ← hwS, K.sobolevInclusion_smoothToSobolev] using h

variable (g : SmoothCotangentMetric (n := n) (M := M))
  (a : AtlasSymbolFunction (n := n) E F)
  (hs : IsSmoothOffZeroAtlasSymbol A B a) (hh : IsHomogeneousAtlasSymbol m a)
  (hP : P.principalSymbol = atlasGlobalPrincipalSymbolClass A B m
    (atlasRegularizedSymbol A B g m a hs hh))
  (hi : IsEllipticAtlasSymbol a)

include g a hs hh hP hi

/-- SG III.4.7: the specified elliptic principal data give an actual two-sided parametrix. -/
theorem exists_parametrix_of_homogeneous :
    ∃ Q : AtlasPseudodifferentialOperator B A (-m),
      IsAtlasSmoothingOperator A A (Q.toLinearMap.comp P.toLinearMap - LinearMap.id) ∧
      IsAtlasSmoothingOperator B B (P.toLinearMap.comp Q.toLinearMap - LinearMap.id) := by
  -- The prescribed homogeneous representative satisfies exactly the full-symbol inverse bounds.
  apply P.exists_parametrix_of_isElliptic
  refine ⟨atlasRegularizedSymbol A B g m a hs hh, hP, ?_⟩
  exact (isEllipticFullAtlasSymbol_atlasRegularizedSymbol_iff A B g m a hs hh).mpr hi

/-- Every real critical Sobolev realization of the given homogeneous elliptic PDO is Fredholm. -/
theorem isFredholm_sobolevExtension_of_homogeneous (s : ℝ) :
    (P.sobolevExtension L K s).IsFredholm := by
  -- The one return map below realizes the same parametrix at the original critical orders.
  obtain ⟨Q, hleft, hright⟩ := P.exists_parametrix_of_homogeneous g a hs hh hP hi
  have hreturn : ∃ S : K.SobolevSpace (s - m) →L[ℂ] L.SobolevSpace s,
      ∀ v : B.smoothSections,
        S (K.smoothToSobolev (s - m) v) = L.smoothToSobolev s (Q.toLinearMap v) := by
    have h := (Q.existsUnique_sobolevExtension K L (s - m)).exists
    rw [show (s - m) - (-m) = s by ring] at h
    exact h
  obtain ⟨S, hS⟩ := hreturn
  let T := P.sobolevExtension L K s
  -- Each actual residual factors through one higher order and the compact Sobolev inclusion.
  obtain ⟨R, hR⟩ := hleft L L s (s + 1)
  let J := L.sobolevInclusion (s + 1) s (by linarith)
  have hleft_eq : S.comp T - ContinuousLinearMap.id ℂ _ = J.comp R := by
    apply DFunLike.coe_injective
    apply (L.denseRange_smoothToSobolev s).equalizer
      (S.comp T - ContinuousLinearMap.id ℂ _).continuous (J.comp R).continuous
    funext u
    simp only [Function.comp_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, T,
      P.sobolevExtension_smoothToSobolev, hS, hR, J,
      L.sobolevInclusion_smoothToSobolev, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_sub]
  obtain ⟨R', hR'⟩ := hright K K (s - m) (s - m + 1)
  let J' := K.sobolevInclusion (s - m + 1) (s - m) (by linarith)
  have hright_eq : T.comp S - ContinuousLinearMap.id ℂ _ = J'.comp R' := by
    apply DFunLike.coe_injective
    apply (K.denseRange_smoothToSobolev (s - m)).equalizer
      (T.comp S - ContinuousLinearMap.id ℂ _).continuous (J'.comp R').continuous
    funext v
    simp only [Function.comp_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, T,
      hS, P.sobolevExtension_smoothToSobolev, hR', J',
      K.sobolevInclusion_smoothToSobolev, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_sub]
  apply (atkinson T).mpr
  refine ⟨S, ?_, ?_⟩
  · rw [hleft_eq]
    exact (L.isCompactOperator_sobolevInclusion (s + 1) s (by linarith)).comp_clm R
  · rw [hright_eq]
    exact (K.isCompactOperator_sobolevInclusion (s - m + 1) (s - m)
      (by linarith)).comp_clm R'

/-- The inclusion maps induce equivalences on the actual algebraic kernels and cokernels. -/
def KernelCokernelComparison {A₀ B₀ A₁ B₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup B₀] [Module ℂ B₀]
    [AddCommGroup A₁] [Module ℂ A₁] [AddCommGroup B₁] [Module ℂ B₁]
    (p : A₀ →ₗ[ℂ] B₀) (t : A₁ →ₗ[ℂ] B₁) (i : A₀ →ₗ[ℂ] A₁) (j : B₀ →ₗ[ℂ] B₁) : Prop :=
  ∃ e : p.ker ≃ₗ[ℂ] t.ker, ∃ c : (B₀ ⧸ p.range) ≃ₗ[ℂ] (B₁ ⧸ t.range),
    (∀ u : p.ker, (e u).val = i u.val) ∧ ∀ v : B₀, c (p.range.mkQ v) = t.range.mkQ (j v)

omit g a hs hh hP hi in
private theorem kernelCokernelComparison_of_lifting {A₀ B₀ A₁ B₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup B₀] [Module ℂ B₀]
    [AddCommGroup A₁] [Module ℂ A₁] [AddCommGroup B₁] [Module ℂ B₁]
    (p : A₀ →ₗ[ℂ] B₀) (t : A₁ →ₗ[ℂ] B₁) (i : A₀ →ₗ[ℂ] A₁) (j : B₀ →ₗ[ℂ] B₁)
    (hi : Function.Injective i) (hcomm : ∀ u, t (i u) = j (p u))
    (hlift : ∀ u v, t u = j v → ∃ w, i w = u ∧ p w = v)
    (hrepresent : ∀ y, ∃ v, t.range.mkQ (j v) = t.range.mkQ y) :
    KernelCokernelComparison p t i j := by
  let e : p.ker →ₗ[ℂ] t.ker := (i.comp p.ker.subtype).codRestrict _ (by
    intro u
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      hcomm, LinearMap.mem_ker.mp u.property, map_zero])
  have heinj : Function.Injective e := fun u v huv ↦
    Subtype.ext (hi (congrArg Subtype.val huv))
  have hesurj : Function.Surjective e := by
    intro u
    have hu : t u.val = j 0 := (LinearMap.mem_ker.mp u.property).trans j.map_zero.symm
    obtain ⟨w, hw, hpw⟩ := hlift u.val 0 hu
    exact ⟨⟨w, hpw⟩, Subtype.ext hw⟩
  have hrange : p.range ≤ t.range.comap j := by
    rintro v ⟨u, rfl⟩
    exact ⟨i u, hcomm u⟩
  let c : (B₀ ⧸ p.range) →ₗ[ℂ] (B₁ ⧸ t.range) := p.range.mapQ t.range j hrange
  have hcinj : Function.Injective c := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨v, rfl⟩ := p.range.mkQ_surjective z
    change t.range.mkQ (j v) = 0 at hz
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero t.range).mp hz
    obtain ⟨w, _, hpw⟩ := hlift u v hu
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, hpw⟩
  have hcsurj : Function.Surjective c := by
    intro z
    obtain ⟨y, rfl⟩ := t.range.mkQ_surjective z
    obtain ⟨v, hv⟩ := hrepresent y
    exact ⟨p.range.mkQ v, hv⟩
  exact ⟨LinearEquiv.ofBijective e ⟨heinj, hesurj⟩,
    LinearEquiv.ofBijective c ⟨hcinj, hcsurj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit g a hs hh hP hi in
private theorem cokernel_representative_of_residual {V W Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (t : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V) (r : W →ₗ[ℂ] W) (j : Z →ₗ[ℂ] W)
    (hres : ∀ u, t (s u) - u = r u) (hlift : ∀ u, ∃ w, j w = r u) :
    ∀ u, ∃ w, t.range.mkQ (j w) = t.range.mkQ u := by
  intro u
  obtain ⟨w, hw⟩ := hlift u
  refine ⟨-w, ?_⟩
  have hzero : t.range.mkQ (t (s u)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨s u, rfl⟩
  rw [map_neg, hw, ← hres, map_neg, map_sub, hzero, zero_sub, neg_neg]

/-- Elliptic regularity identifies the actual smooth and Sobolev kernels and cokernels. -/
theorem exists_kernel_cokernel_sobolevEquiv_of_homogeneous (s : ℝ) :
    let T := P.sobolevExtension L K s
    KernelCokernelComparison P.toLinearMap T.toLinearMap
      (L.smoothToSobolev s) (K.smoothToSobolev (s - m)) := by
  classical
  intro T
  obtain ⟨Q, hleft, hright⟩ := P.exists_parametrix_of_homogeneous g a hs hh hP hi
  have hreturn : ∃ S : K.SobolevSpace (s - m) →L[ℂ] L.SobolevSpace s,
      ∀ v : B.smoothSections,
        S (K.smoothToSobolev (s - m) v) = L.smoothToSobolev s (Q.toLinearMap v) := by
    have h := (Q.existsUnique_sobolevExtension K L (s - m)).exists
    rw [show (s - m) - (-m) = s by ring] at h
    exact h
  obtain ⟨S, hS⟩ := hreturn
  obtain ⟨R, hR⟩ := hleft L L s s
  obtain ⟨R', hR'⟩ := hright K K (s - m) (s - m)
  have hleftLift := exists_smooth_lift_of_isAtlasSmoothingOperator L L
    (Q.toLinearMap.comp P.toLinearMap - LinearMap.id) hleft s s R hR
  have hrightLift := exists_smooth_lift_of_isAtlasSmoothingOperator K K
    (P.toLinearMap.comp Q.toLinearMap - LinearMap.id) hright (s - m) (s - m) R' hR'
  -- Extend the two identities for these exact maps from the dense smooth sections.
  have hleft_eq : S.comp T - ContinuousLinearMap.id ℂ _ = R := by
    apply DFunLike.coe_injective
    apply (L.denseRange_smoothToSobolev s).equalizer
      (S.comp T - ContinuousLinearMap.id ℂ _).continuous R.continuous
    funext u
    simp only [Function.comp_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, T,
      P.sobolevExtension_smoothToSobolev, hS, hR, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_sub]
  have hright_eq : T.comp S - ContinuousLinearMap.id ℂ _ = R' := by
    apply DFunLike.coe_injective
    apply (K.denseRange_smoothToSobolev (s - m)).equalizer
      (T.comp S - ContinuousLinearMap.id ℂ _).continuous R'.continuous
    funext v
    simp only [Function.comp_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, T,
      hS, P.sobolevExtension_smoothToSobolev, hR', LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_sub]
  -- The left residual gives a smooth preimage whenever the image is already smooth.
  have hlift (u : L.SobolevSpace s) (v : B.smoothSections)
      (hu : T u = K.smoothToSobolev (s - m) v) :
      ∃ w : A.smoothSections, L.smoothToSobolev s w = u ∧ P.toLinearMap w = v := by
    obtain ⟨z, hz⟩ := hleftLift u
    let w := Q.toLinearMap v - z
    have hres : S (T u) - u = R u := DFunLike.congr_fun hleft_eq u
    rw [hu, hS] at hres
    have hw : L.smoothToSobolev s w = u := by
      change L.smoothToSobolev s (Q.toLinearMap v - z) = u
      rw [map_sub, hz]
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hres).trans (add_comm _ _))
    refine ⟨w, hw, ?_⟩
    apply K.smoothToSobolev_injective (s - m)
    rw [← P.sobolevExtension_smoothToSobolev, hw]
    exact hu
  -- The right residual represents each completed cokernel class by an actual smooth section.
  have hrepresent := cokernel_representative_of_residual T.toLinearMap S.toLinearMap
    R'.toLinearMap (K.smoothToSobolev (s - m)) (DFunLike.congr_fun hright_eq) hrightLift
  exact kernelCokernelComparison_of_lifting P.toLinearMap T.toLinearMap
    (L.smoothToSobolev s) (K.smoothToSobolev (s - m))
    (L.smoothToSobolev_injective s) (P.sobolevExtension_smoothToSobolev L K s) hlift hrepresent

/-- The Fredholm index is the original finite smooth-kernel minus smooth-cokernel index. -/
theorem index_sobolevExtension_of_homogeneous (s : ℝ) :
    FiniteDimensional ℂ P.toLinearMap.ker ∧
      FiniteDimensional ℂ (B.smoothSections ⧸ P.toLinearMap.range) ∧
      (P.sobolevExtension L K s).index = P.toLinearMap.index := by
  -- Finiteness is established in the completed spaces and transported by the natural maps.
  have hFred := P.isFredholm_sobolevExtension_of_homogeneous L K g a hs hh hP hi s
  obtain ⟨e, c, _, _⟩ :=
    P.exists_kernel_cokernel_sobolevEquiv_of_homogeneous L K g a hs hh hP hi s
  let : FiniteDimensional ℂ (P.sobolevExtension L K s).ker := hFred.finite_ker
  let : FiniteDimensional ℂ
      (K.SobolevSpace (s - m) ⧸ (P.sobolevExtension L K s).range) := hFred.finite_coker
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
    FiniteDimensional.of_injective c.toLinearMap c.injective, ?_⟩
  -- Both dimensions refer to the same smooth and Sobolev actions fixed above.
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    ← e.finrank_eq, ← c.finrank_eq]

end AtlasPseudodifferentialOperator

end AtiyahSinger
