/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.ThetaGroup.ComplexComparison

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre.
The form here holds over any valuation ring of the complex numbers (not noetherian, any rank), but
only for maps of complex tori that multiply a theta polarisation, whose kernel is killed by a unit
of the ring, by an integer. The map and the identity of bundle classes extend together, and points
extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990), 1.2/8 and
4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L. Moret-Bailly,
Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

This file: Polarisation-multiplying isogenies of complex tori extend to abelian schemes over
valuation rings. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over Category LineBundle PointFn
variable {V ι κ O} [FinComplexSpace V] [CommRing O] [ValuativeArc O] {A A' :
  Over (Spec ⟨O⟩)} [AddObj A'] {s' : V →+ (_ ⟶ A')} [Finite κ] [IsAbelianScheme A] [Finite ι] (u :
  Uniformisation A V) {N : LineBundle _ ι} {B χ θ} (h : HasThetaCoords u.L (atGeneric
  u.expMap) N B χ θ) [IsPosRiemann B] (k₀ : ∀ l ∈ u.L, s' l = 0) {n : ℕ} (hn : IsUnit (n : O)) (H :
  ∀ a ∈ B.dualLattice, n • a ∈ u.L ∧ ∃ Φ, IsTranslationLift N (u.expMap a) Φ) [IsProper A'.hom] {M :
  LineBundle _ κ} (hM : M.IsProjEmbedding A'.hom)
include h k₀ hn H hM
attribute [local simp ←] comp_left Pic.pull_picClass Pic.pull_comp

attribute [local simp] IsSection IsLinearSystem IsRegularOn landsIn_iInf pow in
/-- Let the homomorphism π: A' → A carry s' (zero on L) to u; N and the embedding M have one
positive theta type; ν*π*N ⊗ M^{n²} ≅ ν*M ⊗ π*N^{n²} (ν = n, a unit); nL^∨ ⊂ L; translations
by u(L^∨) fix N. Then π has a section e with e∘u = s', e*M ≅ N. -/
lemma exists_section_of_hasThetaCoords π [IsAdditive π] {f ν m} (m0 : n ^ 2 = m) (F : ∀ z, s' z ≫
  π = u.expMap z) (t : HasThetaCoords _ (atGeneric s') M B χ f) (g : (n • 𝟙 A').left = ν) (hw :
  (((N.pull π.left).pull ν).mul (M.pow m)).picClass =
  ((M.pull ν).mul ((N.pull π.left).pow m)).picClass) :
  ∃ e, (∀ z, u.expMap z ≫ e = s' z) ∧ (M.pull e.left).picClass = N.picClass ∧ e ≫ π = 𝟙 A := by
  have hν (z : V) : atGeneric s' ((n : V →L[ℂ] V) z) = atGeneric s' z ≫ ν := by
    simp [atGeneric, ← g]
  have F' (z : V) : atGeneric u.expMap z = atGeneric s' z ≫ π.left := by
    simp [atGeneric, F]
  have degreeNonzero : m ≠ 0 := m0.symm.trans_ne (pow_ne_zero 2 fun hz ↦ by simp [hz] at hn)
  obtain ⟨w, hw⟩ := picClass_eq_iff.1 hw
  obtain ⟨Γ, p, P, _, hP, D⟩ := exists_reduced_closure (atGeneric s')
  have d := isSeparatingFamily_atGeneric u.surjective
  have v := h.pull 1 F' fun _ ↦ id
  have surjective : AlgebraicGeometry.Surjective (p ≫ π.left) :=
    d.2.surjective (p ≫ π.left) P (by grind)
  obtain ⟨γ, γ0, r, e, Z⟩ := exists_sections_of_translation_stable (N := ⊤) u h hn
    (by simp_all) (by
        simp) t.mem_thetaSpace _ (ne_of_apply_ne (· 0) (t.hasFieldCoords 0).ne_zero.choose_spec)
  obtain ⟨_, _, multiplier, G⟩ := ((v.pull _ hν).mul (t.pow _)).riemannForm_eq_of_isFrame
    ((t.pull _ hν).mul (v.pow _)) hw (t.holomorphicAt hM)
  have nonzeroSection (i : ι) (K : Type) [Field K] (ζ : Spec (.of K) ⟶ Γ)
      (o : LandsIn (ζ ≫ p ≫ π.left) (N.opens i)) :
      ∃ j : _, (r j).val.val i (.of K) (ζ ≫ p ≫ π.left) ≠ 0 := by
    by_contra noSection
    have vanishes (j : _) : (r j).val.val i (.of K) (ζ ≫ p ≫ π.left) = 0 :=
      not_ne_iff.mp (fun hn ↦ noSection ⟨j, hn⟩)
    refine Z K (ζ ≫ p ≫ π.left) fun z₀ hz j a ↦ ?_
    by_cases ha : LandsIn ((ζ ≫ p ≫ π.left) ≫ (translation (u.expMap z₀)).left) (N.opens a)
    · have ⟨T, E, shift, C⟩ : ∃ T, T ≫ ν = ν ∧
          (∀ x, atGeneric s' x ≫ T = atGeneric s' (x + z₀)) ∧
          π.left ≫ (translation (u.expMap z₀)).left = T ≫ π.left :=
        ⟨(translation (s' z₀)).left, by simp [atGeneric, ← g, ← comp_nsmul _, ← map_nsmul, *, -g]⟩
      let Q := M.mul (N.pull π.left)
      obtain ⟨⟨b, b₁, b', i'⟩, cover⟩ :=
        (M.mul ((M.pull T).mul (Q.pull ν))).exists_landsIn (ζ ≫ p)
      have unit (x) := hw.2 x (.of K)
      obtain ⟨linearSystem, Y, J, X'⟩ := t
      let frameBundle :=
        (((N.pull π.left).pull ν).mul (M.pow m)).mul ((M.pull ν).mul ((N.pull π.left).pow m)).inv
      have wRegular x := hw.1.1 x
      have rRegular j a := (r j).val.property.1.1 a
      have transitionRegular b j := (linearSystem.1 b j).1
      obtain ⟨coverLeft, coverRight, coverScale, coverPull⟩ :
          LandsIn (ζ ≫ p) (M.opens b) ∧ LandsIn (ζ ≫ p ≫ T) (M.opens b₁) ∧
          LandsIn (ζ ≫ p ≫ ν) (M.opens b') ∧ LandsIn (ζ ≫ p ≫ ν ≫ π.left) (N.opens i') := by
        simpa [Q] using cover
      have haT : LandsIn (ζ ≫ p ≫ T ≫ π.left) (N.opens a) := by
        simpa only [Category.assoc, C] using ha
      have frameUnit : IsUnit (w ((i', fun _ ↦ b₁), b', fun _ ↦ a) (.of K) (ζ ≫ p ≫ T)) :=
        unit _ _ (by
          simpa [Q, E, reassoc_of% E, C] using
            And.intro ⟨coverPull, fun _ : Fin m ↦ coverRight⟩
              ⟨coverScale, fun _ : Fin m ↦ haT⟩)
      let φ b i j := w ((i', fun _ ↦ b), b', fun _ ↦ i) * ((r j).val.val i ^ m).pull π.left
      have key :
          ((φ b i b * (M.transition b₁ j ^ m).pull T).pull p) (.of K) ζ =
            ((φ b₁ a j).pull (p ≫ T)) (.of K) ζ := by
        simp [IsHomogCoords, C, Q] at hw Y J X' ha o cover
        refine D.pointFn_ext
          (U := p ⁻¹ᵁ (Q.opens (b, i) ⊓ T ⁻¹ᵁ Q.opens (b₁, a) ⊓ ν ⁻¹ᵁ Q.opens (b', i')))
          ?_ ?_ ?_ _ ζ ?_
        · simp only [Q, φ, IsRegularOn, mul_opens, pull_opens, landsIn_preimage, landsIn_inf,
            assoc, PointFn.pull, Pi.mul_apply,
            Pi.pow_apply, map_mul, map_pow, and_imp]
          intro A B f point hm hn hmt hnt hmv hnv
          have chart : LandsIn (point ≫ p)
              (frameBundle.opens ((i', fun _ ↦ b), b', fun _ ↦ i)) := by
            simpa [frameBundle, Q] using And.intro ⟨hnv, fun _ : Fin m ↦ hm⟩
              ⟨hmv, fun _ : Fin m ↦ hn⟩
          rw [wRegular _ f (point ≫ p) chart, rRegular b i f (point ≫ p ≫ π.left) hn,
            transitionRegular b₁ j f (point ≫ p ≫ T) hmt]
        · simp only [Q, φ, IsRegularOn, mul_opens, pull_opens, landsIn_preimage, landsIn_inf,
            assoc, PointFn.pull, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, and_imp]
          intro A B f point hm hn hmt hnt hmv hnv
          have chart : LandsIn (point ≫ p ≫ T)
              (frameBundle.opens ((i', fun _ ↦ b₁), b', fun _ ↦ a)) := by
            simpa [frameBundle, Q, reassoc_of% E, E] using
              And.intro ⟨hnv, fun _ : Fin m ↦ hmt⟩ ⟨hmv, fun _ : Fin m ↦ hnt⟩
          rw [wRegular _ f (point ≫ p ≫ T) chart, rRegular j a f (point ≫ p ≫ T ≫ π.left) hnt]
        · simp +contextual [Q, φ, G, e, ← assoc, hP, shift, ← hν, h.hasFieldCoords .., X', ← F',
            (h.mem_thetaSpace _).2,
            (J _).2, H _ hz, Y.ne_zero, mul_pow, div_pow, field]
        · simp [Q, ha, o, cover]
      simpa [φ, unit, vanishes, ha, cover, o, degreeNonzero, C, E, reassoc_of% E, Q,
        frameUnit.ne_zero] using key
    · exact (r j).val.property.2 a _ _ ha
  obtain ⟨W, c, I⟩ := exists_picClass_eq_pull_hyperplane (p ≫ π.left)
      (r · |>.val.property.1) nonzeroSection
  have coordinates (z : V) :
      ((ProjSpace.hyperplaneBundle κ).pull W).IsHomogCoords (atGeneric u.expMap z) (f z) := by
    obtain ⟨i, hi⟩ := (h.hasFieldCoords z).ne_zero
    simpa [IsHomogCoords, e, γ0, hi, field] using I i _ _ ((h.hasFieldCoords z i).1.2 hi.isUnit)
  obtain ⟨e, hCoordinates, hClass⟩ :=
    d.exists_map_of_coords (ProjSpace.isLinearSystem_hyperplaneBundle.pull W) hM coordinates
        t.hasFieldCoords
  have atPoint (z : V) : u.expMap z ≫ e = s' z := bijective_restrict_genericPt.1 (hCoordinates z)
  refine ⟨e, atPoint, hClass ▸ c.symm, d.hom_ext ?_⟩
  intro z
  rw [Category.assoc, ← Category.assoc (u.expMap z), atPoint, F, Category.comp_id]

attribute [-simp] lift_left
attribute [local simp ←] fst_left snd_left

/-- Let A = V/Λ over O and s': V → A'(O) additive killing Λ, with embeddings N, M obeying the
parallelogram law and theta coordinates of positive type (B, χ), resp. (μB, χ^μ). If Λ^∨ maps into
K(N) and nΛ^∨ ⊂ Λ, n a unit, then s' comes from a homomorphism ψ with ψ^*[M] = μ[N].

Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre. -/
lemma exists_hom_of_hasThetaCoords (hN : N.IsProjEmbedding A.hom) (c : N.picClass.ParallelogramLaw)
  (c' : M.picClass.ParallelogramLaw) {μ θ'} (h' : HasThetaCoords _ (atGeneric s') M
  (μ • B) (χ ^ μ) θ') : ∃ ψ, IsAdditive ψ ∧ (∀ z, u.expMap z ≫ ψ = s' z) ∧ M.picClass.pull ψ.left =
  μ • N.picClass := by
  have ⟨k, hm⟩ : ∃ k, IsUnit (↑(μ + .succ k) : O) := by
    by_contra! H; simpa using (IsLocalRing.maximalIdeal O).sub_mem (H μ.succ) (H μ)
  let m := k.succ
  have hm0 : m ≠ 0 := Nat.succ_ne_zero k
  let : NeZero (μ + m) := ⟨Nat.ne_of_gt (Nat.succ_pos k |>.trans_le (Nat.le_add_left ..))⟩
  let S := AddMonoidHom.mk' (fun z ↦ lift (u.expMap z) (s' z)) (by bound)
  let Q := (M.pull (snd A A').left).mul ((N.pow m).pull (fst A A').left)
  have embedding : Q.IsProjEmbedding ((fst A A').left ≫ A.hom) :=
    (hM.of_isPullback (.flip (.of_hasPullback ..))).mul (hN.pow hm0)
  have thetaCoordinates : HasThetaCoords u.L (atGeneric S) Q ((μ + m) • B) (χ ^ (μ + m))
      fun z i ↦ θ' z i.1 * ∏ a, θ z (i.2 a) := by
    rw [add_smul, pow_add]
    exact (h'.pull 1 (by simp [atGeneric, S, ← comp_left, -snd_left]) fun _ ↦ id).mul
      ((h.pow m).pull 1 (by simp [atGeneric, S, ← comp_left, -fst_left]) fun _ ↦ id)
  have vanishes (l : V) (hl : l ∈ u.L) : S l = 0 := by
    ext1 <;> simp [S, k₀ l hl, (u.eq_zero_iff l).1 hl]
  have dual : ∀ a ∈ RealComplexForm.dualLattice ((μ + m) • B),
      ((μ + m) * n) • a ∈ u.L ∧ ∃ Φ, IsTranslationLift (N.pow (μ + m)) (u.expMap a) Φ := by
    clear * - H c
    simp_all [exists_isTranslationLift_iff, mem_dualLattice_nsmul, mul_nsmul, c.nsmul_class_pairing,
      ← comp_nsmul, ← map_nsmul]
  let N' := (N.pow (μ + m)).pull (fst A A').left
  let multiplication (d : ℕ) := (d • 𝟙 (MonoidalCategoryStruct.tensorObj A A')).left
  have lineClasses (d : ℕ) :
      ((N'.pull (multiplication d)).mul (Q.pow (d ^ 2))).picClass =
        ((Q.pull (multiplication d)).mul (N'.pow (d ^ 2))).picClass := by
    have squareN := congrArg (·.pull (fst A A').left) (pull_nsmul_eq_sq_smul c d)
    have squareM := congrArg (·.pull (snd A A').left) (pull_nsmul_eq_sq_smul c' d)
    linear_combination (norm := (simp [Q, N', multiplication, ← Pic.pull_picClass, ← Pic.pull_comp,
      ← comp_left, nsmul_comp, comp_nsmul, sub_eq_zero, -fst_left, -snd_left]; module))
      μ • squareN - squareM
  obtain ⟨e, equation, pullback, projection⟩ :=
    exists_section_of_hasThetaCoords u (h.pow _) vanishes (mod_cast hm.mul hn) dual embedding
      (fst ..) rfl (by simp [S]) thetaCoordinates rfl (lineClasses _)
  have atPoint (z : V) : u.expMap z ≫ e ≫ snd A A' = s' z := by simp [reassoc_of% equation, S]
  have smoothProd : Smooth (MonoidalCategoryStruct.tensorObj A A).hom := by
    rw [tensorObj_hom]
    infer_instance
  refine ⟨e ≫ snd .., isAdditive_of_universal ?_, atPoint, by
    simpa [Q, add_smul, projection, ← Pic.pull_picClass, ← Pic.pull_comp, ← comp_left, -snd_left,
      -fst_left] using pullback⟩
  refine (isSeparatingFamily_atGeneric
    (homEquivToProd.symm.surjective.comp (u.surjective.prodMap u.surjective))).hom_ext ?_
  simp [reassoc_of% comp_add, ← comp_add _, ← map_add, reassoc_of% equation, S, comp_add]

end GRH
