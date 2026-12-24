/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SphereHodgeRepresentation

/-!
# The actual equivariant de Rham index of the sphere

Public module ID: M1008.

The index is the difference of the actual smooth kernel and quotient-cokernel
representations of the round even-to-odd de Rham operator. Each finite coordinate
presentation is required to intertwine the original inverse-pullback action on
that same kernel and that same smooth range quotient. It includes joint continuity.
The index is not defined to be the cohomological Euler sum; Hodge theory proves
that equality and then computes it as one plus the signed determinant class.

SG III.9 Definition 9.3 and the de Rham example on p.212 specify this intrinsic
analytic index. SG III.13.7 p.253 uses the sphere but incorrectly describes the
top action in even dimensions and makes an invalid cancellation in R(O(r)).
Here the top action is det in every positive dimension, and no cancellation is
used. ASI p.524 independently states the complex-cohomology index and its O(1)
example. The rank-zero sphere has two independent points and index two.

This is the smooth differential operator's analytic index in the source sense.
Comparison with the separately presented PDO or K-symbol index requires
identifying the same operator and actions.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped DirectSum Manifold ContDiff

attribute [local instance] orthogonalSphereOddFormsAddCommGroup
  orthogonalSphereEvenFormsAddCommGroup

private theorem finiteRepresentationClass_eq_zero_of_dimension_eq_zero {G : Type*}
    [Group G] [TopologicalSpace G]
    (τ : FiniteContinuousRepresentation G) (hτ : τ.dimension = 0) :
    finiteRepresentationClass τ = 0 := by
  have : Subsingleton (Fin τ.dimension → ℂ) := by
    rw [hτ]
    infer_instance
  have : Subsingleton (Fin (τ.directSum τ).dimension → ℂ) := by
    change Subsingleton (Fin (τ.dimension + τ.dimension) → ℂ)
    rw [hτ, Nat.zero_add]
    infer_instance
  have heq : (τ.directSum τ).IsEquivalent τ := by
    refine ⟨ContRepresentation.Equiv.mk
      ((LinearEquiv.ofSubsingleton (R := ℂ) _ _).toContinuousLinearEquiv) ?_⟩
    intro A
    exact Subsingleton.elim _ _
  have hsum := finiteRepresentationClass_directSum τ τ
  rw [finiteRepresentationClass_eq_of_isEquivalent _ _ heq] at hsum
  exact add_eq_left.mp hsum.symm

private abbrev SphereTotalHarmonicForms (r : ℕ) :=
  LinearMap.ker (totalFormHodgeLaplacian (orthogonalSphereRoundMetric r))

private structure SphereHarmonicCoordinates (r : ℕ) where
  equiv : SphereTotalHarmonicForms r ≃ₗ[ℂ] (ℂ × ℂ)
  even_iff : ∀ u, u.val ∈ evenSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ↔
    (Odd r → (equiv u).2 = 0)
  odd_iff : ∀ u, u.val ∈ oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ↔
    (equiv u).1 = 0 ∧ (Even r → (equiv u).2 = 0)
  action : ∀ (A : Matrix.orthogonalGroup (Fin r) ℝ) u, ∃ v,
    v.val = orthogonalSphereTotalFormAction r A u.val ∧
    equiv v = ((equiv u).1, (A.val.det : ℂ) * (equiv u).2)

private def evenSphereHarmonicInclusion (r : ℕ) :
    evenHarmonicForms (orthogonalSphereRoundMetric r) →ₗ[ℂ] SphereTotalHarmonicForms r where
  toFun u := ⟨u.val.val, u.property⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def oddSphereHarmonicInclusion (r : ℕ) :
    oddHarmonicForms (orthogonalSphereRoundMetric r) →ₗ[ℂ] SphereTotalHarmonicForms r where
  toFun u := ⟨u.val.val, u.property⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem evenSphereHarmonicInclusion_injective (r : ℕ) :
    Function.Injective (evenSphereHarmonicInclusion r) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w : SphereTotalHarmonicForms r ↦ w.val) h

private theorem oddSphereHarmonicInclusion_injective (r : ℕ) :
    Function.Injective (oddSphereHarmonicInclusion r) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w : SphereTotalHarmonicForms r ↦ w.val) h

private theorem evenSphereHarmonicCoordinates_action (r : ℕ) (T : SphereHarmonicCoordinates r)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) (u v : evenHarmonicForms (orthogonalSphereRoundMetric r))
    (h : T.equiv (evenSphereHarmonicInclusion r v) =
      ((T.equiv (evenSphereHarmonicInclusion r u)).1,
        (A.val.det : ℂ) * (T.equiv (evenSphereHarmonicInclusion r u)).2)) :
    v.val = orthogonalSphereEvenFormRepresentation r A u.val := by
  obtain ⟨w, hw, hTw⟩ := T.action A (evenSphereHarmonicInclusion r u)
  have heq := T.equiv.injective (h.trans hTw.symm)
  exact Subtype.ext ((congrArg Subtype.val heq).trans hw)

private theorem oddSphereHarmonicCoordinates_action (r : ℕ) (T : SphereHarmonicCoordinates r)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) (u v : oddHarmonicForms (orthogonalSphereRoundMetric r))
    (h : T.equiv (oddSphereHarmonicInclusion r v) =
      ((T.equiv (oddSphereHarmonicInclusion r u)).1,
        (A.val.det : ℂ) * (T.equiv (oddSphereHarmonicInclusion r u)).2)) :
    v.val = orthogonalSphereOddFormRepresentation r A u.val := by
  obtain ⟨w, hw, hTw⟩ := T.action A (oddSphereHarmonicInclusion r u)
  have heq := T.equiv.injective (h.trans hTw.symm)
  exact Subtype.ext ((congrArg Subtype.val heq).trans hw)

private theorem orthogonalSphereDeRhamIndex_even (r : ℕ) (hrEven : Even r)
    (comparison : SphereHarmonicCoordinates r) :
    orthogonalSphereDeRhamIndex r =
      1 + (-1) ^ r * finiteRepresentationClass (orthogonalDeterminantRepresentation r) := by
  classical
  let S := OrthogonalSphere r
  let g := orthogonalSphereRoundMetric r
  let G := Matrix.orthogonalGroup (Fin r) ℝ
  let T := comparison.equiv
  let iE := evenSphereHarmonicInclusion r
  let iO := oddSphereHarmonicInclusion r
  let TE := T.toLinearMap.comp iE
  let TO := T.toLinearMap.comp iO
  have hEi : Function.Injective TE := T.injective.comp (evenSphereHarmonicInclusion_injective r)
  have hOi : Function.Injective TO := T.injective.comp (oddSphereHarmonicInclusion_injective r)
  let oneRep := FiniteContinuousRepresentation.trivial (G := G)
  let detRep := orthogonalDeterminantRepresentation r
  have hTE : Function.Surjective TE := by
    intro z
    let u := T.symm z
    have he : u.val ∈ evenSmoothDifferentialForms (n := r) (M := S) :=
      (comparison.even_iff u).mpr (fun ho ↦ False.elim ((Nat.not_odd_iff_even.mpr hrEven) ho))
    exact ⟨⟨⟨u.val, he⟩, u.property⟩, T.apply_symm_apply z⟩
  let E := LinearEquiv.ofBijective TE ⟨hEi, hTE⟩
  have hOzero (u : oddHarmonicForms g) : TO u = 0 := by
    have h := (comparison.odd_iff (iO u)).mp u.val.property
    exact Prod.ext h.1 (h.2 hrEven)
  let : Subsingleton (oddHarmonicForms g) :=
    ⟨fun u v ↦ hOi ((hOzero u).trans (hOzero v).symm)⟩
  let : Subsingleton (PositiveHodgeCokernel g) :=
    ⟨fun u v ↦ (oddHarmonicCokernelEquiv g).symm.injective (Subsingleton.elim _ _)⟩
  let ρ := oneRep.directSum detRep
  let τ : FiniteContinuousRepresentation G := {
    dimension := 0
    representation := ContRepresentation.trivial ℂ G (Fin 0 → ℂ)
    continuous_action := continuous_snd }
  let pairCoordinate := LinearEquiv.finTwoArrow ℂ ℂ
  let e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] LinearMap.ker (positiveHodgeDirac g) :=
    pairCoordinate.trans (E.symm.trans (evenHarmonicKernelEquiv g))
  let f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ] PositiveHodgeCokernel g :=
    LinearEquiv.ofSubsingleton (R := ℂ) _ _
  have hρ (A : G) (v : Fin ρ.dimension → ℂ) :
      pairCoordinate (ρ.representation A v) =
        ((pairCoordinate v).1, (A.val.det : ℂ) * (pairCoordinate v).2) := by
    rfl
  have he (A : G) (v : Fin ρ.dimension → ℂ) :
      (e (ρ.representation A v)).val = orthogonalSphereEvenFormRepresentation r A (e v).val := by
    change (E.symm (pairCoordinate (ρ.representation A v))).val =
      orthogonalSphereEvenFormRepresentation r A (E.symm (pairCoordinate v)).val
    apply evenSphereHarmonicCoordinates_action r comparison
    exact (E.apply_symm_apply _).trans ((hρ A v).trans
      (congrArg (fun w : ℂ × ℂ ↦ (w.1, (A.val.det : ℂ) * w.2))
        (E.apply_symm_apply (pairCoordinate v))).symm)
  have hf (A : G) (v : oddSmoothDifferentialForms (n := r) (M := S)) :
      f (τ.representation A (f.symm ((positiveHodgeDirac g).range.mkQ v))) =
        (positiveHodgeDirac g).range.mkQ (orthogonalSphereOddFormRepresentation r A v) :=
    Subsingleton.elim _ _
  have hindex := orthogonalSphereDeRhamIndex_eq r ρ τ e f he hf
  have hzero := finiteRepresentationClass_eq_zero_of_dimension_eq_zero τ rfl
  rw [hindex, hzero, sub_zero, finiteRepresentationClass_directSum,
    hrEven.neg_one_pow, one_mul]
  rfl

private theorem orthogonalSphereDeRhamIndex_odd (r : ℕ) (hrEven : ¬ Even r)
    (comparison : SphereHarmonicCoordinates r) :
    orthogonalSphereDeRhamIndex r =
      1 + (-1) ^ r * finiteRepresentationClass (orthogonalDeterminantRepresentation r) := by
  classical
  let S := OrthogonalSphere r
  let g := orthogonalSphereRoundMetric r
  let G := Matrix.orthogonalGroup (Fin r) ℝ
  let T := comparison.equiv
  let iE := evenSphereHarmonicInclusion r
  let iO := oddSphereHarmonicInclusion r
  let TE := T.toLinearMap.comp iE
  let TO := T.toLinearMap.comp iO
  have hEi : Function.Injective TE := T.injective.comp (evenSphereHarmonicInclusion_injective r)
  have hOi : Function.Injective TO := T.injective.comp (oddSphereHarmonicInclusion_injective r)
  let oneRep := FiniteContinuousRepresentation.trivial (G := G)
  let detRep := orthogonalDeterminantRepresentation r
  let oneCoordinate := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  have hrOdd : Odd r := Nat.not_even_iff_odd.mp hrEven
  have hEtop (u : evenHarmonicForms g) : (TE u).2 = 0 :=
    (comparison.even_iff (iE u)).mp u.val.property hrOdd
  have hOzero (u : oddHarmonicForms g) : (TO u).1 = 0 :=
    ((comparison.odd_iff (iO u)).mp u.val.property).1
  let PE := (LinearMap.fst ℂ ℂ ℂ).comp TE
  let PO := (LinearMap.snd ℂ ℂ ℂ).comp TO
  have hPE : Function.Bijective PE := by
    constructor
    · intro u v h
      exact hEi (Prod.ext h ((hEtop u).trans (hEtop v).symm))
    · intro z
      let u := T.symm (z, 0)
      have he : u.val ∈ evenSmoothDifferentialForms (n := r) (M := S) := by
        apply (comparison.even_iff u).mpr
        intro _
        exact congrArg Prod.snd (T.apply_symm_apply (z, 0))
      refine ⟨⟨⟨u.val, he⟩, u.property⟩, ?_⟩
      exact congrArg Prod.fst (T.apply_symm_apply (z, 0))
  have hPO : Function.Bijective PO := by
    constructor
    · intro u v h
      exact hOi (Prod.ext ((hOzero u).trans (hOzero v).symm) h)
    · intro z
      let u := T.symm (0, z)
      have ho : u.val ∈ oddSmoothDifferentialForms (n := r) (M := S) :=
        (comparison.odd_iff u).mpr ⟨congrArg Prod.fst (T.apply_symm_apply (0, z)),
          fun he ↦ False.elim (hrEven he)⟩
      refine ⟨⟨⟨u.val, ho⟩, u.property⟩, ?_⟩
      exact congrArg Prod.snd (T.apply_symm_apply (0, z))
  let E := LinearEquiv.ofBijective PE hPE
  let O := LinearEquiv.ofBijective PO hPO
  let e : (Fin oneRep.dimension → ℂ) ≃ₗ[ℂ] LinearMap.ker (positiveHodgeDirac g) :=
    oneCoordinate.trans (E.symm.trans (evenHarmonicKernelEquiv g))
  let f : (Fin detRep.dimension → ℂ) ≃ₗ[ℂ] PositiveHodgeCokernel g :=
    oneCoordinate.trans (O.symm.trans (oddHarmonicCokernelEquiv g))
  have he (A : G) (v : Fin oneRep.dimension → ℂ) :
      (e (oneRep.representation A v)).val =
        orthogonalSphereEvenFormRepresentation r A (e v).val := by
    change (E.symm (oneCoordinate v)).val =
      orthogonalSphereEvenFormRepresentation r A (E.symm (oneCoordinate v)).val
    apply evenSphereHarmonicCoordinates_action r comparison
    apply Prod.ext
    · rfl
    · exact (hEtop (E.symm (oneCoordinate v))).trans
        ((mul_eq_zero_of_right _ (hEtop (E.symm (oneCoordinate v)))).symm)
  have hodd (A : G) (v : Fin detRep.dimension → ℂ) :
      (O.symm (oneCoordinate (detRep.representation A v))).val =
        orthogonalSphereOddFormRepresentation r A (O.symm (oneCoordinate v)).val := by
    apply oddSphereHarmonicCoordinates_action r comparison
    apply Prod.ext
    · exact (hOzero _).trans (hOzero _).symm
    · change O (O.symm (oneCoordinate (detRep.representation A v))) =
        (A.val.det : ℂ) * O (O.symm (oneCoordinate v))
      rw [O.apply_symm_apply, O.apply_symm_apply]
      rfl
  have hf (A : G) (v : oddSmoothDifferentialForms (n := r) (M := S)) :
      f (detRep.representation A
        (f.symm ((positiveHodgeDirac g).range.mkQ v))) =
      (positiveHodgeDirac g).range.mkQ (orthogonalSphereOddFormRepresentation r A v) := by
    let w := f.symm ((positiveHodgeDirac g).range.mkQ v)
    have hrep : (positiveHodgeDirac g).range.mkQ (O.symm (oneCoordinate w)).val =
        (positiveHodgeDirac g).range.mkQ v := f.apply_symm_apply _
    -- The original range is invariant, so its quotient action uses these same representatives.
    have hRange : (positiveHodgeDirac g).range ≤
        (positiveHodgeDirac g).range.comap (orthogonalSphereOddFormRepresentation r A) := by
      intro a ha
      obtain ⟨b, rfl⟩ := ha
      exact ⟨orthogonalSphereEvenFormRepresentation r A b,
        LinearMap.congr_fun (positiveHodgeDirac_orthogonalSphere_equivariant r A) b⟩
    let qmap := Submodule.mapQ (positiveHodgeDirac g).range (positiveHodgeDirac g).range
      (orthogonalSphereOddFormRepresentation r A) hRange
    change (positiveHodgeDirac g).range.mkQ
      (O.symm (oneCoordinate (detRep.representation A w))).val = _
    rw [hodd]
    exact congrArg qmap hrep
  have hindex := orthogonalSphereDeRhamIndex_eq r oneRep detRep e f he hf
  rw [hindex, hrOdd.neg_one_pow, neg_one_mul]
  rfl

-- Compare the actual parity harmonic spaces through the same total-form coordinates.
-- Human-verified.
-- - De Rham cohomology of spheres and the action of the orthogonal group. The review covers the
--   theorem statement and its documented mathematical correspondence.
/-- The full orthogonal de Rham index in positive dimension is one plus signed determinant. -/
theorem orthogonalSphereDeRhamIndex_eq_one_add_det (r : ℕ) (hr : 0 < r) :
    orthogonalSphereDeRhamIndex r =
      1 + (-1) ^ r * finiteRepresentationClass (orthogonalDeterminantRepresentation r) := by
  let coordinates := exists_sphereTotalHarmonicCoordinates r hr
  let comparison : SphereHarmonicCoordinates r :=
    ⟨coordinates.choose, coordinates.choose_spec.1,
      coordinates.choose_spec.2.1, coordinates.choose_spec.2.2⟩
  by_cases hrEven : Even r
  · exact orthogonalSphereDeRhamIndex_even r hrEven comparison
  · exact orthogonalSphereDeRhamIndex_odd r hrEven comparison

-- Human-verified.
-- - De Rham cohomology of spheres and the action of the orthogonal group. The review covers the
--   theorem statement and its documented mathematical correspondence.
/-- The zero-sphere has two actual degree-zero classes and de Rham index two. -/
theorem orthogonalSphereDeRhamIndex_zero : orthogonalSphereDeRhamIndex 0 = 2 := by
  /- The original S0 is the disjoint pair of north and south points. All
  positive-degree forms vanish, so the positive operator has the two-dimensional
  space of zero-forms as kernel and the zero space as quotient-cokernel.
  O(0) fixes each point separately. Evaluation on the two points gives two
  trivial lines; the representation direct-sum relation yields two units.
  No connectedness assumption identifies these two independent values. -/
  classical
  let X := OrthogonalSphere 0
  let g := orthogonalSphereRoundMetric 0
  let G := Matrix.orthogonalGroup (Fin 0) ℝ
  let F := SmoothDifferentialForm (n := 0) X
  let L (p : ℕ) := DirectSum.lof ℂ ℕ F p
  -- Every positive-degree tensor is zero on the actual zero-dimensional tangent space.
  have hhigh (p : ℕ) (hp : p ≠ 0) (u : F p) : u = 0 := by
    let i : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    apply (u.val x).map_coord_zero i
    exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) (v i) 0
  have hcomponent (u : evenHarmonicForms g) :
      smoothFormHodgeLaplacian g 0 (u.val.val 0) = 0 := by
    let proj := DirectSum.component ℂ ℕ F 0
    have hmap : proj.comp (totalFormHodgeLaplacian g) =
        (smoothFormHodgeLaplacian g 0).comp proj := by
      apply DirectSum.linearMap_ext
      intro q
      apply LinearMap.ext
      intro v
      by_cases hq : q = 0
      · subst q
        simp [proj, F, totalFormHodgeLaplacian]
      · simp [proj, F, totalFormHodgeLaplacian, DirectSum.component.of, hq]
    have h := LinearMap.congr_fun hmap u.val.val
    have hu : totalFormHodgeLaplacian g u.val.val = 0 := u.property
    rw [LinearMap.comp_apply, hu, map_zero] at h
    exact h.symm
  -- Projection onto degree zero is a genuine equivalence, without replacing the total carrier.
  let T : evenHarmonicForms g →ₗ[ℂ] harmonicForms g 0 := {
    toFun u := ⟨u.val.val 0, hcomponent u⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hT : Function.Bijective T := by
    constructor
    · intro u v h
      apply Subtype.ext
      apply Subtype.ext
      apply DFinsupp.ext
      intro p
      by_cases hp : p = 0
      · subst p
        exact congrArg (fun a : harmonicForms g 0 ↦ a.val) h
      · rw [hhigh p hp (u.val.val p), hhigh p hp (v.val.val p)]
    · intro u
      have heven : L 0 u.val ∈ evenSmoothDifferentialForms (n := 0) (M := X) := by
        intro p hp
        have hp0 : p ≠ 0 := by
          intro h
          subst p
          simp at hp
        simp [L, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hp0]
      have hharmonic : totalFormHodgeLaplacian g (L 0 u.val) = 0 := by
        simp [L, F, X, totalFormHodgeLaplacian,
          show smoothFormHodgeLaplacian g 0 u.val = 0 from u.property]
      refine ⟨⟨⟨L 0 u.val, heven⟩, hharmonic⟩, ?_⟩
      apply Subtype.ext
      change (L 0 u.val) 0 = u.val
      simp [L]
  obtain ⟨e₀⟩ := nonempty_deRhamCohomology_zeroSphere_equiv
  let eK : LinearMap.ker (positiveHodgeDirac g) ≃ₗ[ℂ] ℂ × ℂ :=
    (evenHarmonicKernelEquiv g).symm.trans
      ((LinearEquiv.ofBijective T hT).trans ((harmonicDeRhamEquiv g 0).trans e₀))
  -- All odd components vanish, so the exact smooth-range quotient is the zero space.
  have : Subsingleton (oddSmoothDifferentialForms (n := 0) (M := X)) := by
    constructor
    intro u v
    apply Subtype.ext
    apply DFinsupp.ext
    intro p
    by_cases hp : p = 0
    · subst p
      rw [u.property 0 (by decide), v.property 0 (by decide)]
    · rw [hhigh p hp (u.val p), hhigh p hp (v.val p)]
  have : Subsingleton (PositiveHodgeCokernel g) := inferInstance
  let oneRep := FiniteContinuousRepresentation.trivial (G := G)
  let ρ := oneRep.directSum oneRep
  let τ : FiniteContinuousRepresentation G := {
    dimension := 0
    representation := ContRepresentation.trivial ℂ G (Fin 0 → ℂ)
    continuous_action := continuous_snd }
  let e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] LinearMap.ker (positiveHodgeDirac g) :=
    (LinearEquiv.finTwoArrow ℂ ℂ).trans eK.symm
  let f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ] PositiveHodgeCokernel g :=
    LinearEquiv.ofSubsingleton (R := ℂ) _ _
  have hgroup (A : G) : A = 1 := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  have hindex : orthogonalSphereDeRhamIndex 0 =
      finiteRepresentationClass ρ - finiteRepresentationClass τ := by
    apply orthogonalSphereDeRhamIndex_eq 0 ρ τ e f
    · intro A v
      rw [hgroup A]
      simp
    · intro A v
      rw [hgroup A]
      simp
  -- The zero representation has class zero by the original direct-sum relation.
  have hzero := finiteRepresentationClass_eq_zero_of_dimension_eq_zero τ rfl
  rw [hindex, hzero, sub_zero]
  change finiteRepresentationClass (oneRep.directSum oneRep) = 2
  rw [finiteRepresentationClass_directSum]
  change (1 : RepresentationGrothendieckGroup G) + 1 = 2
  norm_num

end AtiyahSinger
