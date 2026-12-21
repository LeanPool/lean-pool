/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.OrthogonalComplexification
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeIndex
public import LeanPool.AtiyahSinger.Geometry.OrthogonalGroupManifold
public import LeanPool.AtiyahSinger.Topology.AntipodalCircleHomotopy
public import LeanPool.AtiyahSinger.Topology.EquivariantBottRepresentation
public import LeanPool.AtiyahSinger.Topology.EquivariantBundleHomotopy
public import LeanPool.AtiyahSinger.Topology.EquivariantProperHomotopy
public import LeanPool.AtiyahSinger.Topology.EquivariantRepresentationNaturality
public import LeanPool.AtiyahSinger.Topology.EquivariantRepresentationNormalForm
public import LeanPool.AtiyahSinger.Topology.OrthogonalLineRepresentationModels
public import LeanPool.AtiyahSinger.Topology.OrthogonalPlaneConjugationHomotopy

/-!
# Complex conjugation on the low-dimensional equivariant Bott groups

Public module ID: M1756.

AL01: the original real matrix action on W extends complex linearly to its
complexification, presented on `EuclideanSpace ℂ (Fin r)`. Coordinatewise
conjugation is an actual proper equivariant map of this space. Its action on
the existing equivariant support group is the previously constructed proper
pullback, not a newly specified endomorphism with the desired value.

For O(1), conjugation sends every class a to minus the determinant line times a.
For SO(2), it fixes every class on the complexification of the real plane. This
space has complex dimension two; it is not the one-dimensional complex rotation
character. Both conclusions quantify over the whole original support quotient.

Source: Atiyah--Singer I, Lemma (2.8), printed p.496. The line proof uses radial
representatives on the original fixed representation bundles and contracts
their conjugate-plus-determinant boundary by the explicit paired path. No Bott
generation or identification with a different exterior carrier is presumed.
The plane calculation uses the proper equivariant real-linear homotopy
u + i v ↦ u + i R(πt)v. Its uniformly compact control is essential for pullback
with compact supports. The original native SO(2) action is the restriction of
the same O(2) matrix action.

The sphere-index module supplies only the existing actual determinant
representation. No sphere index calculation, P07 or final index theorem is
used in either conjugation argument. Both formulas retain the original support
quotient, its actual pullback and coefficient action, and their specified bundle models.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped TensorProduct unitInterval

attribute [local instance] trivialTopology isFiniteRank_trivial sumTopology isFiniteRank_sum
  tensorTopology isFiniteRank_tensor isFiniteRank_pullback

/-- Pullback by actual coordinatewise conjugation on the original O(r) complexification. -/
def orthogonalComplexificationConjugationPullback (r : ℕ) :
    EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (EuclideanSpace ℂ (Fin r)) →+
      EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (EuclideanSpace ℂ (Fin r)) :=
  equivariantSupportTripleKZeroPullback (orthogonalComplexificationConjugation r)
    (orthogonalComplexificationConjugation_equivariant r)
    (orthogonalComplexificationConjugation_isProperMap r)

/-- The same conjugation pullback with the original matrix action restricted to SO(r). -/
def specialOrthogonalComplexificationConjugationPullback (r : ℕ) :
    EquivariantSupportTripleKZero (Matrix.specialOrthogonalGroup (Fin r) ℝ)
        (EuclideanSpace ℂ (Fin r)) →+
      EquivariantSupportTripleKZero (Matrix.specialOrthogonalGroup (Fin r) ℝ)
        (EuclideanSpace ℂ (Fin r)) :=
  equivariantSupportTripleKZeroPullback (orthogonalComplexificationConjugation r)
    (fun A z ↦ orthogonalComplexificationConjugation_equivariant r
      (specialOrthogonalGroupInclusion r A) z)
    (orthogonalComplexificationConjugation_isProperMap r)

-- The two ordinary trivial coordinates give the original double-bundle total topology.
private def orthogonalLineDoubleModel (Y : Type) [TopologicalSpace Y] (k : ℕ) :
    TotalSpace Unit ((Bundle.Trivial Y (Fin k → ℂ)) ×ᵇ
      (Bundle.Trivial Y (Fin k → ℂ))) ≃ₜ Y × ((Fin k → ℂ) × (Fin k → ℂ)) :=
  { toFun z := (z.proj, z.snd)
    invFun z := ⟨z.1, z.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by
      have hc : Continuous (fun z : TotalSpace Unit (Bundle.Trivial Y (Fin k → ℂ)) ↦
          (z.proj, z.snd)) := continuous_induced_dom
      have h₁ := hc.comp (continuous_sum_fst (E := Bundle.Trivial Y (Fin k → ℂ))
        (F := Bundle.Trivial Y (Fin k → ℂ)))
      have h₂ := hc.comp (continuous_sum_snd (E := Bundle.Trivial Y (Fin k → ℂ))
        (F := Bundle.Trivial Y (Fin k → ℂ)))
      exact h₁.fst.prodMk (h₁.snd.prodMk h₂.snd)
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      exact (continuous_induced_rng.mpr
        (continuous_fst.prodMk continuous_snd.fst)).prodMk
        (continuous_induced_rng.mpr (continuous_fst.prodMk continuous_snd.snd)) }

private def orthogonalLineDoublePullback {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y, Z)) (k : ℕ) :
    Iso (p *ᵖ ((Bundle.Trivial Z (Fin k → ℂ)) ×ᵇ (Bundle.Trivial Z (Fin k → ℂ))))
      ((Bundle.Trivial Y (Fin k → ℂ)) ×ᵇ (Bundle.Trivial Y (Fin k → ℂ))) :=
  { linearEquiv _ := LinearEquiv.refl ℂ _
    continuous_total := by
      let D := (Bundle.Trivial Z (Fin k → ℂ)) ×ᵇ (Bundle.Trivial Z (Fin k → ℂ))
      have hb := Pullback.continuous_proj Unit D p
      have hv := ((orthogonalLineDoubleModel Z k).continuous.comp
        (Pullback.continuous_lift Unit D p)).snd
      exact (orthogonalLineDoubleModel Y k).symm.continuous.comp (hb.prodMk hv)
    continuous_symm := by
      let D := (Bundle.Trivial Z (Fin k → ℂ)) ×ᵇ (Bundle.Trivial Z (Fin k → ℂ))
      apply (inducing_pullbackTotalSpaceEmbedding Unit D p).continuous_iff.mpr
      have hy := (orthogonalLineDoubleModel Y k).continuous
      exact hy.fst.prodMk ((orthogonalLineDoubleModel Z k).symm.continuous.comp
        ((p.continuous.comp hy.fst).prodMk hy.snd)) }

private def pullbackTrivialCompIso {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (inc : C(Y, Z)) (q : C(X, Y)) (k : ℕ) :
    Iso (q *ᵖ (inc *ᵖ (Bundle.Trivial Z (Fin k → ℂ)))) (Bundle.Trivial X (Fin k → ℂ)) :=
  (pullbackCompIso (E := Bundle.Trivial Z (Fin k → ℂ)) inc q).trans
    (pullbackTrivialIso (inc.comp q) k)

private theorem pullbackTrivialCompIso_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (inc : C(Y, Z)) (q : C(X, Y))
    (k : ℕ) (x : X) (v : Fin k → ℂ) : (pullbackTrivialCompIso inc q k).linearEquiv x v = v :=
  (pullbackTrivialIso_apply (inc.comp q) k x _).trans
    (pullbackCompIso_apply (E := Bundle.Trivial Z (Fin k → ℂ)) inc q x v)

private def orthogonalLineDoubleIso (V : Type) [TopologicalSpace V] {r s : ℕ}
    (L : ((Fin r → ℂ) × (Fin r → ℂ)) ≃ₗ[ℂ] ((Fin s → ℂ) × (Fin s → ℂ))) :
    Iso (Bundle.Trivial V (Fin r → ℂ) ×ᵇ Bundle.Trivial V (Fin r → ℂ))
      (Bundle.Trivial V (Fin s → ℂ) ×ᵇ Bundle.Trivial V (Fin s → ℂ)) where
  linearEquiv _ := L
  continuous_total := (orthogonalLineDoubleModel V s).symm.continuous.comp
    ((orthogonalLineDoubleModel V r).continuous.fst.prodMk
      (L.continuous_of_finiteDimensional.comp (orthogonalLineDoubleModel V r).continuous.snd))
  continuous_symm := (orthogonalLineDoubleModel V r).symm.continuous.comp
    ((orthogonalLineDoubleModel V s).continuous.fst.prodMk
      (L.symm.continuous_of_finiteDimensional.comp (orthogonalLineDoubleModel V s).continuous.snd))

private theorem kZeroClass_eq_zero_of_homotopy_to_iso {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X]
    (S T : FiniteBundle X) (σS : EquivariantStructure G S.Fiber)
    (σT : EquivariantStructure G T.Fiber) (d : CompactSupportTriple S.Fiber T.Fiber)
    (hd : d.IsEquivariant σS σT) (L : Iso S.Fiber T.Fiber) (hL : L.IsEquivariant σS σT)
    (h : d.EquivariantlyHomotopic (CompactSupportTriple.ofIso L) σS σT) :
    (EquivariantSupportBundleTriple.ofBoundary S T d σS σT hd).kZeroClass = 0 := by
  let dend := CompactSupportTriple.ofIso L
  have hend : dend.IsEquivariant σS σT := by
    refine ⟨?_, ?_⟩
    · intro R x
      simp [dend, CompactSupportTriple.ofIso]
    · intro R x v
      exact hL R x.val v
  let endpoint := EquivariantSupportBundleTriple.ofBoundary S T dend σS σT hend
  have hiso : endpoint.IsIsomorphic (EquivariantSupportBundleTriple.identity T σT) := by
    refine ⟨∅, isCompact_empty, ?_, Set.Subset.refl _, Set.Subset.refl _,
      L, Iso.refl T.Fiber, hL, ?_, ?_⟩
    · intro R x
      simp
    · intro R x v
      rfl
    · intro x v
      have hleft : (endpoint.1.datum.enlarge ∅ isCompact_empty
          (Set.Subset.refl _)).boundary.linearEquiv x v = L.linearEquiv x.val v :=
        endpoint.1.datum.enlarge_apply ∅ isCompact_empty (Set.Subset.refl _) x v
      have hright : ((EquivariantSupportBundleTriple.identity T σT).1.datum.enlarge
          ∅ isCompact_empty (Set.Subset.refl _)).boundary.linearEquiv x
            (L.linearEquiv x.val v) = L.linearEquiv x.val v :=
        (EquivariantSupportBundleTriple.identity T σT).1.datum.enlarge_apply
          ∅ isCompact_empty (Set.Subset.refl _) x (L.linearEquiv x.val v)
      exact hleft.trans hright.symm
  exact (equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic S T σS σT d dend hd hend h).trans
    ((equivariantSupportTripleKZero_generator_relations.1 _ _ hiso).trans
      (equivariantSupportTripleKZero_generator_relations.2.2 T σT))

private theorem pullback_kZeroClass_eq_neg_of_sum_zero {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (f : C(X, X)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hp : IsProperMap f)
    (ρ : FiniteContinuousRepresentation G) (a : EquivariantSupportBundleTriple G X)
    (h : (a.pullback f hf hp).kZeroClass + (a.tensorRepresentation ρ).kZeroClass = 0) :
    equivariantSupportTripleKZeroPullback f hf hp a.kZeroClass =
      -(finiteRepresentationClass ρ • a.kZeroClass) := by
  rw [equivariantSupportTripleKZeroPullback_apply]
  exact (eq_neg_of_add_eq_zero_left h).trans
    (congrArg Neg.neg (equivariantSupportRepresentationAction_finiteClass ρ a).symm)

local notation "LineGroup" => Matrix.orthogonalGroup (Fin 1) ℝ
local notation "LineSpace" => EuclideanSpace ℂ (Fin 1)

private theorem orthogonalLine_eq_one_or_neg_one (A : LineGroup) : A = 1 ∨ A = -1 := by
  have h := congrArg Matrix.det
    ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp A.property)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.mp h with hA | hA
  · left
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    change A.val 0 0 = 1
    simpa only [Matrix.det_fin_one] using hA
  · right
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    change A.val 0 0 = -1
    simpa only [Matrix.det_fin_one] using hA

private theorem orthogonalLine_smul_eq_det_smul (A : LineGroup) (z : LineSpace) :
    orthogonalComplexificationRepresentation 1 A z = (A.val.det : ℂ) • z := by
  ext k
  fin_cases k
  change (∑ j : Fin 1, (A.val 0 j : ℂ) * z j) = (A.val.det : ℂ) * z 0
  simp only [Fin.sum_univ_one, Matrix.det_fin_one]

private theorem orthogonalLine_det_neg_one : (((-1 : LineGroup).val.det : ℝ) : ℂ) = -1 := by
  rw [Matrix.det_fin_one]
  change ((-1 : ℝ) : ℂ) = -1
  norm_num

private theorem orthogonalLine_neg_one_smul (z : LineSpace) :
    orthogonalComplexificationRepresentation 1 (-1 : LineGroup) z = -z := by
  rw [orthogonalLine_smul_eq_det_smul, orthogonalLine_det_neg_one, neg_one_smul]

private theorem orthogonalLine_representation_neg_one_involutive
    (ρ₀ : FiniteContinuousRepresentation LineGroup) :
    Function.Involutive (ρ₀.representation (-1 : LineGroup)) := by
  intro v
  have hmul : (-1 : LineGroup) * (-1 : LineGroup) = 1 := by
    apply Subtype.ext
    change (-1 : Matrix (Fin 1) (Fin 1) ℝ) * (-1) = 1
    simp
  have h := congrArg
    (fun R : (Fin ρ₀.dimension → ℂ) →L[ℂ] (Fin ρ₀.dimension → ℂ) ↦ R v)
    (map_mul ρ₀.representation (-1 : LineGroup) (-1 : LineGroup))
  simpa only [hmul, map_one, one_apply_eq_self,
    mul_apply_eq_comp] using h.symm

private def orthogonalLine_reflection (ρ : FiniteContinuousRepresentation LineGroup) :
    (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Fin ρ.dimension → ℂ) where
  toFun := ρ.representation (-1 : LineGroup)
  invFun := ρ.representation (-1 : LineGroup)
  left_inv := orthogonalLine_representation_neg_one_involutive ρ
  right_inv := orthogonalLine_representation_neg_one_involutive ρ
  map_add' := map_add _
  map_smul' := map_smul _

private theorem pullback_intertwines_of_one_or_reflection {G X U V : Type*} [Group G]
    (r : G) (hr : ∀ g : G, g = 1 ∨ g = r) (x : X) (orbit : G → X)
    (reflect : X → X) (F : X → U → V) (source : G → U → U) (target : G → V → V)
    (sourceReflection : U → U) (targetReflection : V → V)
    (hone : orbit 1 = x) (hreflect : orbit r = reflect x)
    (hSourceOne : ∀ v, source 1 v = v) (hTargetOne : ∀ v, target 1 v = v)
    (hSourceReflect : ∀ v, source r v = sourceReflection v)
    (hTargetReflect : ∀ v, target r v = targetReflection v)
    (hF : ∀ v, F (reflect x) (sourceReflection v) = targetReflection (F x v))
    (g : G) (v : U) : F (orbit g) (source g v) = target g (F x v) := by
  rcases hr g with rfl | rfl
  · rw [hone, hSourceOne, hTargetOne]
  · rw [hreflect, hSourceReflect, hTargetReflect]
    exact hF v

private theorem exists_orthogonalLine_radialIso
    (ρ τ : FiniteContinuousRepresentation LineGroup)
    (d : CompactSupportTriple (FiniteBundle.trivial LineSpace ρ.dimension).Fiber
      (FiniteBundle.trivial LineSpace τ.dimension).Fiber)
    (hd : d.IsEquivariant (.ofFiniteRepresentation ρ) (.ofFiniteRepresentation τ))
    (hd0 : d.control = {0})
    (hradial : ∀ (x : LineSpace) (t : ℝ), 0 < t →
      ∀ (hx : x ∈ d.controlᶜ) (htx : (t : ℂ) • x ∈ d.controlᶜ),
        d.boundary.linearEquiv ⟨(t : ℂ) • x, htx⟩ = d.boundary.linearEquiv ⟨x, hx⟩) :
    let C₀ := {z : ℂ // z ≠ 0}
    let U := Fin ρ.dimension → ℂ
    let W := Fin τ.dimension → ℂ
    ∃ q : C(C₀, (d.controlᶜ : Set LineSpace)),
      (∀ (z : C₀) k, (q z).val k = z.val) ∧
      ∃ a : Iso (Bundle.Trivial C₀ U) (Bundle.Trivial C₀ W),
        (∀ (z : C₀) (v : U), a.linearEquiv z v = d.boundary.linearEquiv (q z) v) ∧
        (∀ (t : ℝ) (ht : 0 < t) (z : C₀) (v : U),
          a.linearEquiv ⟨t • z.val, smul_ne_zero ht.ne' z.property⟩ v = a.linearEquiv z v) ∧
        ∀ (z : C₀) (v : U),
          a.linearEquiv ⟨-z.val, neg_ne_zero.mpr z.property⟩ (orthogonalLine_reflection ρ v) =
            orthogonalLine_reflection τ (a.linearEquiv z v) := by
  let G := LineGroup
  let V := LineSpace
  intro C₀ U W
  have hnegAction (z : V) : (-1 : G) • z = -z := orthogonalLine_neg_one_smul z
  let A := orthogonalLine_reflection ρ
  let B := orthogonalLine_reflection τ
  -- Evaluate the original boundary on the actual nonzero complex coordinate.
  let embed : C(ℂ, V) := ⟨fun z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z),
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℂ)).comp (continuous_pi fun _ ↦ continuous_id)⟩
  have hembed0 (z : C₀) : embed z.val ∈ d.controlᶜ := by
    rw [hd0]
    intro hz
    apply z.property
    have hv := congrArg (fun v : V ↦ v 0) (Set.mem_singleton_iff.mp hz)
    exact hv
  let q : C(C₀, (d.controlᶜ : Set V)) :=
    ⟨fun z ↦ ⟨embed z.val, hembed0 z⟩,
      (embed.continuous.comp continuous_subtype_val).subtype_mk hembed0⟩
  let inc : C((d.controlᶜ : Set V), V) := ⟨Subtype.val, continuous_subtype_val⟩
  let flat := pullbackTrivialCompIso inc q
  have hflat := pullbackTrivialCompIso_apply inc q
  let aC : Iso (Bundle.Trivial C₀ U) (Bundle.Trivial C₀ W) :=
    (flat ρ.dimension).symm.trans ((Iso.pullback q d.boundary).trans (flat τ.dimension))
  have haC (z : C₀) (v : U) : aC.linearEquiv z v = d.boundary.linearEquiv (q z) v := by
    have hfi : ((flat ρ.dimension).linearEquiv z).symm v = v := by
      apply ((flat ρ.dimension).linearEquiv z).injective
      exact (((flat ρ.dimension).linearEquiv z).apply_symm_apply v).trans
        (hflat ρ.dimension z v).symm
    exact (hflat τ.dimension z _).trans (congrArg (d.boundary.linearEquiv (q z)) hfi)
  have haCradial (t : ℝ) (ht : 0 < t) (z : C₀) (v : U) :
      aC.linearEquiv ⟨t • z.val, smul_ne_zero ht.ne' z.property⟩ v = aC.linearEquiv z v := by
    let tz : C₀ := ⟨t • z.val, smul_ne_zero ht.ne' z.property⟩
    have hqval : (q tz).val = (t : ℂ) • (q z).val := by
      ext k
      rfl
    have hqnonzero : (q z).val ≠ 0 := by
      have exterior : (q z).val ∉ d.control := (q z).property
      have singleton := congrArg (fun K : Set V ↦ (q z).val ∉ K) hd0
      exact fun h ↦ (Eq.mp singleton exterior) (Set.mem_singleton_iff.mpr h)
    have htx : (t : ℂ) • (q z).val ∈ d.controlᶜ := by
      have singleton := congrArg (fun K : Set V ↦ (t : ℂ) • (q z).val ∉ K) hd0
      exact Eq.mpr singleton (fun h ↦
        smul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hqnonzero (Set.mem_singleton_iff.mp h))
    have hq : q tz = ⟨(t : ℂ) • (q z).val, htx⟩ := Subtype.ext hqval
    have hradial := congrArg (fun L : U ≃ₗ[ℂ] W ↦ L v)
      (hradial (q z).val t ht (q z).property htx)
    exact (haC tz v).trans ((congrArg (fun x ↦ d.boundary.linearEquiv x v) hq).trans
      (hradial.trans (haC z v).symm))
  have haCanti (z : C₀) (v : U) :
      aC.linearEquiv ⟨-z.val, neg_ne_zero.mpr z.property⟩ (A v) = B (aC.linearEquiv z v) := by
    rw [haC, haC]
    have hq : q ⟨-z.val, neg_ne_zero.mpr z.property⟩ =
        ⟨(-1 : G) • (q z).val,
          fun hz ↦ (q z).property ((hd.invariant_control (-1 : G) (q z).val).mp hz)⟩ := by
      apply Subtype.ext
      change embed (-z.val) = (-1 : G) • embed z.val
      rw [hnegAction]
      ext k
      rfl
    rw [hq]
    exact hd.boundary_intertwines (-1 : G) (q z) v
  exact ⟨q, (fun _ _ ↦ rfl), aC, haC, haCradial, haCanti⟩

private theorem exists_orthogonalLine_doubleCylinderPullback
    {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y] {r s : ℕ}
    (incK : C(X, V)) (coordinate : C(X, Y))
    (H : Iso (Bundle.Trivial (I × Y) (Fin r → ℂ) ×ᵇ Bundle.Trivial (I × Y) (Fin r → ℂ))
      (Bundle.Trivial (I × Y) (Fin s → ℂ) ×ᵇ Bundle.Trivial (I × Y) (Fin s → ℂ))) :
    let pr : C(I × X, X) := ⟨Prod.snd, continuous_snd⟩
    let double (k : ℕ) := Bundle.Trivial V (Fin k → ℂ) ×ᵇ Bundle.Trivial V (Fin k → ℂ)
    ∃ HH : Iso (pr *ᵖ (incK *ᵖ (double r))) (pr *ᵖ (incK *ᵖ (double s))),
      ∀ (t : I) (x : X) (v : (Fin r → ℂ) × (Fin r → ℂ)),
        HH.linearEquiv (t, x) v = H.linearEquiv (t, coordinate x) v := by
  let Q : C(I × X, I × Y) :=
    ⟨fun p ↦ (p.1, coordinate p.2), continuous_fst.prodMk
      (coordinate.continuous.comp continuous_snd)⟩
  intro pr
  let originalFlat (k : ℕ) :=
    (pullbackCompIso (E := (Bundle.Trivial V (Fin k → ℂ)) ×ᵇ
      (Bundle.Trivial V (Fin k → ℂ))) incK pr).trans (orthogonalLineDoublePullback (incK.comp pr) k)
  let HH := (originalFlat r).trans ((orthogonalLineDoublePullback Q r).symm.trans
    ((Iso.pullback Q H).trans ((orthogonalLineDoublePullback Q s).trans
      (originalFlat s).symm)))
  have hHH (t : I) (x : X) (v : (Fin r → ℂ) × (Fin r → ℂ)) :
      HH.linearEquiv (t, x) v = H.linearEquiv (t, coordinate x) v := by
    change ((originalFlat s).linearEquiv (t, x)).symm
      (H.linearEquiv (t, coordinate x) ((originalFlat r).linearEquiv (t, x) v)) = _
    have hfirst (k : ℕ) (w : (Fin k → ℂ) × (Fin k → ℂ)) :
        (originalFlat k).linearEquiv (t, x) w = w := by
      change (orthogonalLineDoublePullback (incK.comp pr) k).linearEquiv (t, x)
        ((pullbackCompIso (E := (Bundle.Trivial V (Fin k → ℂ)) ×ᵇ
          (Bundle.Trivial V (Fin k → ℂ))) incK pr).linearEquiv (t, x) w) = w
      rw [pullbackCompIso_apply]
      rfl
    apply ((originalFlat s).linearEquiv (t, x)).injective
    rw [LinearEquiv.apply_symm_apply, hfirst, hfirst]
  exact ⟨HH, hHH⟩

private theorem orthogonalLine_conjugation_preimage_zero :
    orthogonalComplexificationConjugation 1 ⁻¹' ({0} : Set LineSpace) = {0} := by
  let f := orthogonalComplexificationConjugation 1
  have hfinvol : Function.Involutive f := by
    intro z
    ext k
    exact star_star (z k)
  have hf0 : f (0 : LineSpace) = 0 := by
    ext k
    exact star_zero _
  ext z
  change f z ∈ ({0} : Set LineSpace) ↔ z ∈ ({0} : Set LineSpace)
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hz
    exact hfinvol.injective (hz.trans hf0.symm)
  · rintro rfl
    exact hf0

private theorem orthogonalLine_zero_of_pairedHomotopy {r s : ℕ}
    (A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) (B : (Fin s → ℂ) ≃ₗ[ℂ] (Fin s → ℂ)) :
    let G := LineGroup
    let V := LineSpace
    let C₀ := {z : ℂ // z ≠ 0}
    let U := Fin r → ℂ
    let W := Fin s → ℂ
    let S := (FiniteBundle.trivial V r).sum (FiniteBundle.trivial V r)
    let T := (FiniteBundle.trivial V s).sum (FiniteBundle.trivial V s)
    ∀ (σS : EquivariantStructure G S.Fiber) (σT : EquivariantStructure G T.Fiber)
      (dsum : CompactSupportTriple S.Fiber T.Fiber) (hsum : dsum.IsEquivariant σS σT)
      (coordinate : C((dsum.controlᶜ : Set V), C₀))
      (H : Iso (Bundle.Trivial (I × C₀) U ×ᵇ Bundle.Trivial (I × C₀) U)
        (Bundle.Trivial (I × C₀) W ×ᵇ Bundle.Trivial (I × C₀) W))
      (L : (U × U) ≃ₗ[ℂ] (W × W)),
      (∀ (x : V) (v : U × U), σS.linearMap 1 x v = v) →
      (∀ (x : V) (v : W × W), σT.linearMap 1 x v = v) →
      (∀ (x : V) (v : U × U), σS.linearMap (-1 : G) x v = (A v.1, -A v.2)) →
      (∀ (x : V) (v : W × W), σT.linearMap (-1 : G) x v = (B v.1, -B v.2)) →
      (∀ x, (coordinate x).val = x.val 0) →
      (∀ x (v : U × U), H.linearEquiv (0, coordinate x) v = dsum.boundary.linearEquiv x v) →
      (∀ (z : C₀) (v : U × U), H.linearEquiv (1, z) v = L v) →
      (∀ (t : I) (z : C₀) (v : U × U),
        H.linearEquiv (t, ⟨-z.val, neg_ne_zero.mpr z.property⟩) (A v.1, -A v.2) =
          (B (H.linearEquiv (t, z) v).1, -B (H.linearEquiv (t, z) v).2)) →
      (∀ (v : U × U), L (A v.1, -A v.2) = (B (L v).1, -B (L v).2)) →
      letI := compactSpace_orthogonalGroup 1
      (EquivariantSupportBundleTriple.ofBoundary S T dsum σS σT hsum).kZeroClass = 0 := by
  intro G V C₀ U W S T σS σT dsum hsum coordinate H L hSone hTone hnegS hnegT hcoordinate
    hH0 hH1 hHanti hLanti
  let := compactSpace_orthogonalGroup 1
  let K := dsum.control
  have hK : IsCompact K := dsum.isCompact_control
  have hKInv (g : G) (x : V) : g • x ∈ K ↔ x ∈ K := hsum.invariant_control g x
  have hnegAction (z : V) : (-1 : G) • z = -z := orthogonalLine_neg_one_smul z
  let incK : C((Kᶜ : Set V), V) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨HH, hHH⟩ := exists_orthogonalLine_doubleCylinderPullback incK coordinate H
  let globalL : Iso S.Fiber T.Fiber := orthogonalLineDoubleIso V L
  have hglobal : globalL.IsEquivariant σS σT := by
    intro R x v
    change L (σS.linearMap R x v) = σT.linearMap R x (L v)
    rcases orthogonalLine_eq_one_or_neg_one R with rfl | rfl
    · rw [hSone, hTone]
    · rw [hnegS, hnegT]
      exact hLanti v
  let dend := CompactSupportTriple.ofIso globalL
  have hendK : dend.control ⊆ K := by
    change (∅ : Set V) ⊆ K
    exact Set.empty_subset K
  have hhom : dsum.EquivariantlyHomotopic dend σS σT := by
    refine ⟨{ control := K
              isCompact_control := hK
              invariant_control := hKInv
              left_control := Set.Subset.refl _
              right_control := hendK
              homotopy := { iso := HH, map_zero := ?_, map_one := ?_ }
              intertwines := ?_ }⟩
    · intro x v
      change U × U at v
      have hstart := (hHH 0 x v).trans (hH0 x v)
      have hboundary := dsum.enlarge_apply K hK (Set.Subset.refl _) x v
      exact hstart.trans hboundary.symm
    · intro x v
      change U × U at v
      have hfinish := (hHH 1 x v).trans (hH1 (coordinate x) v)
      have hboundary : (dend.enlarge K hK hendK).boundary.linearEquiv x v = L v :=
        dend.enlarge_apply K hK hendK x v
      exact hfinish.trans hboundary.symm
    · intro t R x v
      change U × U at v
      let moved (g : G) : (Kᶜ : Set V) :=
        ⟨g • x.val, fun hx ↦ x.property ((hKInv g x.val).mp hx)⟩
      let reflect (z : C₀) : C₀ := ⟨-z.val, neg_ne_zero.mpr z.property⟩
      change HH.linearEquiv (t, moved R) (σS.linearMap R x.val v) =
        σT.linearMap R x.val (HH.linearEquiv (t, x) v)
      have hleft := hHH t (moved R) (σS.linearMap R x.val v)
      have hright := congrArg (fun w : W × W ↦ σT.linearMap R x.val w) (hHH t x v)
      have hcoordOne : coordinate (moved 1) = coordinate x := by
        apply Subtype.ext
        rw [hcoordinate, hcoordinate]
        change ((1 : G) • x.val) 0 = x.val 0
        rw [one_smul]
      have hcoordReflect : coordinate (moved (-1)) = reflect (coordinate x) := by
        apply Subtype.ext
        rw [hcoordinate]
        change ((-1 : G) • x.val) 0 = -((coordinate x).val)
        rw [hcoordinate, hnegAction]
        rfl
      have hmiddle := pullback_intertwines_of_one_or_reflection (-1 : G)
        orthogonalLine_eq_one_or_neg_one (coordinate x) (fun g ↦ coordinate (moved g))
        reflect (fun z w ↦ H.linearEquiv (t, z) w)
        (fun g w ↦ σS.linearMap g x.val w) (fun g w ↦ σT.linearMap g x.val w)
        (fun w ↦ (A w.1, -A w.2)) (fun w ↦ (B w.1, -B w.2)) hcoordOne hcoordReflect
        (hSone x.val) (hTone x.val) (hnegS x.val) (hnegT x.val) (hHanti t (coordinate x)) R v
      exact hleft.trans (hmiddle.trans hright.symm)
  exact kZeroClass_eq_zero_of_homotopy_to_iso S T σS σT dsum hsum globalL hglobal hhom

/-- Conjugation on the complexified real sign line acts by minus the determinant character. -/
theorem orthogonalLineConjugationPullback_eq_neg_det_smul
    (a : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin 1) ℝ)
      (EuclideanSpace ℂ (Fin 1))) :
    orthogonalComplexificationConjugationPullback 1 a =
      -(finiteRepresentationClass (orthogonalDeterminantRepresentation 1) • a) := by
  classical
  let G := Matrix.orthogonalGroup (Fin 1) ℝ
  let V := EuclideanSpace ℂ (Fin 1)
  let C₀ := {z : ℂ // z ≠ 0}
  let := compactSpace_orthogonalGroup 1
  -- Fix one representative of the supplied original class and its two actual representations.
  obtain ⟨ρ, τ, d, hd, hd0, hdradial, hdclass⟩ :=
    exists_equivariant_representation_radial_representative
      (orthogonalComplexification_unitary 1) a
  let U := Fin ρ.dimension → ℂ
  let W := Fin τ.dimension → ℂ
  let E := FiniteBundle.trivial V ρ.dimension
  let F := FiniteBundle.trivial V τ.dimension
  let ρE : EquivariantStructure G E.Fiber := .ofFiniteRepresentation ρ
  let τF : EquivariantStructure G F.Fiber := .ofFiniteRepresentation τ
  let a₀ := EquivariantSupportBundleTriple.ofBoundary E F d ρE τF hd
  let δ := orthogonalDeterminantRepresentation 1
  let ρ' := orthogonalLineDeterminantTwist ρ
  let τ' := orthogonalLineDeterminantTwist τ
  let f := orthogonalComplexificationConjugation 1
  let b := a₀.pullback f (orthogonalComplexificationConjugation_equivariant 1)
    (orthogonalComplexificationConjugation_isProperMap 1)
  let c := a₀.tensorRepresentation δ
  let s := b.sum c
  let S := E.sum E
  let T := F.sum F
  let σS : EquivariantStructure G S.Fiber :=
    ρE.sum (EquivariantStructure.ofFiniteRepresentation ρ')
  let σT : EquivariantStructure G T.Fiber :=
    τF.sum (EquivariantStructure.ofFiniteRepresentation τ')
  let A := orthogonalLine_reflection ρ
  let B := orthogonalLine_reflection τ
  have hnegS (x : V) (v : U × U) : σS.linearMap (-1 : G) x v = (A v.1, -A v.2) := by
    change (ρ.representation (-1 : G) v.1,
      (((-1 : G).val.det : ℝ) : ℂ) • ρ.representation (-1 : G) v.2) = _
    rw [orthogonalLine_det_neg_one, neg_one_smul]
    rfl
  have hnegT (x : V) (v : W × W) : σT.linearMap (-1 : G) x v = (B v.1, -B v.2) := by
    change (τ.representation (-1 : G) v.1,
      (((-1 : G).val.det : ℝ) : ℂ) • τ.representation (-1 : G) v.2) = _
    rw [orthogonalLine_det_neg_one, neg_one_smul]
    rfl
  -- Use each determinant tensor isomorphism once, for these same two fixed representations.
  obtain ⟨eρ, heρ, heρval, _⟩ := exists_orthogonalLineDeterminant_tensor_iso (X := V) ρ
  obtain ⟨eτ, heτ, heτval, _⟩ := exists_orthogonalLineDeterminant_tensor_iso (X := V) τ
  let e := (pullbackTrivialIso f ρ.dimension).sum eρ
  let g := (pullbackTrivialIso f τ.dimension).sum eτ
  have he : e.IsEquivariant s.2.sourceAction σS := by
    intro Q x v
    apply Prod.ext
    · change (pullbackTrivialIso f ρ.dimension).linearEquiv (Q • x)
        (ρ.representation Q v.1) =
          ρ.representation Q ((pullbackTrivialIso f ρ.dimension).linearEquiv x v.1)
      exact (pullbackTrivialIso_apply f ρ.dimension (Q • x) _).trans
        (congrArg (ρ.representation Q) (pullbackTrivialIso_apply f ρ.dimension x v.1).symm)
    · exact heρ Q x v.2
  have hg : g.IsEquivariant s.2.targetAction σT := by
    intro Q x v
    apply Prod.ext
    · change (pullbackTrivialIso f τ.dimension).linearEquiv (Q • x)
        (τ.representation Q v.1) =
          τ.representation Q ((pullbackTrivialIso f τ.dimension).linearEquiv x v.1)
      exact (pullbackTrivialIso_apply f τ.dimension (Q • x) _).trans
        (congrArg (τ.representation Q) (pullbackTrivialIso_apply f τ.dimension x v.1).symm)
    · exact heτ Q x v.2
  let dsum := s.1.datum.congr e g
  obtain ⟨hsum, hsumclass⟩ := exists_equivariantSupportTransport s S T σS σT e g he hg
  have hb0 : b.1.datum.control = ({0} : Set V) := by
    change f ⁻¹' d.control = _
    rw [hd0]
    exact orthogonalLine_conjugation_preimage_zero
  have hsum0 : dsum.control = ({0} : Set V) := by
    change b.1.datum.control ∪ c.1.datum.control = _
    rw [hb0]
    change ({0} : Set V) ∪ d.control = _
    rw [hd0, Set.union_self]
  let K := dsum.control
  obtain ⟨q, hqCoordinate, aC, haC, haCradial, haCanti⟩ :=
    exists_orthogonalLine_radialIso ρ τ d hd hd0 hdradial
  obtain ⟨H, L, hH0, hH1, hHanti, hLanti⟩ :=
    exists_antipodal_paired_homotopy_of_radial_iso A B
      (orthogonalLine_representation_neg_one_involutive ρ)
      (orthogonalLine_representation_neg_one_involutive τ)
      aC haCradial haCanti
  have hcoordNe (x : (Kᶜ : Set V)) : x.val 0 ≠ 0 := by
    intro hz
    apply x.property
    change x.val ∈ dsum.control
    rw [hsum0]
    apply Set.mem_singleton_iff.mpr
    ext k
    fin_cases k
    exact hz
  let coordinate : C((Kᶜ : Set V), C₀) :=
    ⟨fun x ↦ ⟨x.val 0, hcoordNe x⟩,
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℂ) 0).comp
        continuous_subtype_val).subtype_mk hcoordNe⟩
  -- The transported sum has exactly the two boundary blocks to which the circle theorem applies.
  have hsumval (x : (Kᶜ : Set V)) (v : U × U) :
      dsum.boundary.linearEquiv x v =
        (aC.linearEquiv ⟨star (coordinate x).val, star_ne_zero.mpr (coordinate x).property⟩ v.1,
          aC.linearEquiv (coordinate x) v.2) := by
    let xb : (b.1.datum.controlᶜ : Set V) :=
      ⟨x.val, fun hx ↦ x.property (Set.mem_union_left _ hx)⟩
    let xc : (c.1.datum.controlᶜ : Set V) :=
      ⟨x.val, fun hx ↦ x.property (Set.mem_union_right _ hx)⟩
    let xf : (d.controlᶜ : Set V) := ⟨f x.val, xb.property⟩
    let xd : (d.controlᶜ : Set V) := ⟨x.val, xc.property⟩
    have hpre : (e.linearEquiv x.val).symm v = (v.1, (1 : Fin 1 → ℂ) ⊗ₜ[ℂ] v.2) := by
      apply (e.linearEquiv x.val).injective
      rw [LinearEquiv.apply_symm_apply]
      change v = ((pullbackTrivialIso f ρ.dimension).linearEquiv x.val v.1,
        eρ.linearEquiv x.val ((1 : Fin 1 → ℂ) ⊗ₜ[ℂ] v.2))
      rw [pullbackTrivialIso_apply, heρval]
      simp only [Pi.one_apply, one_smul]
      exact Prod.ext rfl rfl
    have hqstar :
        q ⟨star (coordinate x).val, star_ne_zero.mpr (coordinate x).property⟩ = xf := by
      apply Subtype.ext
      ext k
      fin_cases k
      exact hqCoordinate _ _
    have hqcoord : q (coordinate x) = xd := by
      apply Subtype.ext
      ext k
      fin_cases k
      exact hqCoordinate _ _
    let w := (v.1, (1 : Fin 1 → ℂ) ⊗ₜ[ℂ] v.2)
    let boundary := s.1.datum.boundary.linearEquiv x
    let exit := g.linearEquiv x.val
    have hstart : dsum.boundary.linearEquiv x v = exit (boundary w) :=
      congrArg (fun y ↦ exit (boundary y)) hpre
    let hcompact := b.1.datum.isCompact_control.union c.1.datum.isCompact_control
    let enlargedB := b.1.datum.enlarge _ hcompact Set.subset_union_left
    let enlargedC := c.1.datum.enlarge _ hcompact Set.subset_union_right
    have hsumBlock := RelativeTriple.sum_apply enlargedB.boundary enlargedC.boundary x w
    have hbval := (b.1.datum.enlarge_apply _
      (b.1.datum.isCompact_control.union c.1.datum.isCompact_control)
      Set.subset_union_left x v.1).trans
        (RelativeTriple.pullback_apply d.boundary f xb v.1)
    have hcval := (c.1.datum.enlarge_apply _
      (b.1.datum.isCompact_control.union c.1.datum.isCompact_control)
      Set.subset_union_right x w.2).trans
        (RelativeTriple.tensorLeft_tmul (FiniteBundle.trivial V 1).Fiber
          d.boundary xd (1 : Fin 1 → ℂ) v.2)
    have hblocks : exit (boundary w) =
        (d.boundary.linearEquiv xf v.1, d.boundary.linearEquiv xd v.2) := by
      change exit ((RelativeTriple.sum enlargedB.boundary enlargedC.boundary).linearEquiv x w) = _
      rw [hsumBlock]
      apply Prod.ext
      · exact (congrArg ((pullbackTrivialIso f τ.dimension).linearEquiv x.val) hbval).trans
          (pullbackTrivialIso_apply f τ.dimension x.val _)
      · exact (congrArg (eτ.linearEquiv x.val) hcval).trans
          ((heτval x.val (1 : Fin 1 → ℂ) (d.boundary.linearEquiv xd v.2)).trans
            (show (1 : ℂ) • d.boundary.linearEquiv xd v.2 = _ from one_smul _ _))
    let xstar : C₀ := ⟨star (coordinate x).val, star_ne_zero.mpr (coordinate x).property⟩
    have hfirst := (haC xstar v.1).trans
      (congrArg (fun y ↦ d.boundary.linearEquiv y v.1) hqstar)
    have hsecond := (haC (coordinate x) v.2).trans
      (congrArg (fun y ↦ d.boundary.linearEquiv y v.2) hqcoord)
    exact hstart.trans (hblocks.trans (Prod.ext hfirst.symm hsecond.symm))
  have hSone (x : V) (v : U × U) : σS.linearMap 1 x v = v := by
    change (ρ.representation 1 v.1, ρ'.representation 1 v.2) = v
    simp only [map_one, one_apply_eq_self]
    exact Prod.ext rfl rfl
  have hTone (x : V) (v : W × W) : σT.linearMap 1 x v = v := by
    change (τ.representation 1 v.1, τ'.representation 1 v.2) = v
    simp only [map_one, one_apply_eq_self]
    exact Prod.ext rfl rfl
  have hsumzero : s.kZeroClass = 0 := hsumclass.symm.trans
    (orthogonalLine_zero_of_pairedHomotopy A B σS σT dsum hsum coordinate H L
      hSone hTone hnegS hnegT (fun _ ↦ rfl)
      (fun x v ↦ (hH0 (coordinate x) v).trans (hsumval x v).symm)
      hH1 hHanti hLanti)
  have hadd : b.kZeroClass + c.kZeroClass = 0 :=
    (equivariantSupportTripleKZero_generator_relations.2.1 b c).symm.trans hsumzero
  have hresult := pullback_kZeroClass_eq_neg_of_sum_zero f
    (orthogonalComplexificationConjugation_equivariant 1)
    (orthogonalComplexificationConjugation_isProperMap 1) δ a₀ hadd
  change a₀.kZeroClass = a at hdclass
  change orthogonalComplexificationConjugationPullback 1 a₀.kZeroClass =
    -(finiteRepresentationClass δ • a₀.kZeroClass) at hresult
  exact (congrArg (orthogonalComplexificationConjugationPullback 1) hdclass).symm.trans
    (hresult.trans (congrArg (fun x ↦ -(finiteRepresentationClass δ • x)) hdclass))

/-- Conjugation fixes every equivariant support class on the complexified real rotation plane. -/
theorem specialOrthogonalPlaneConjugationPullback_eq
    (a : EquivariantSupportTripleKZero (Matrix.specialOrthogonalGroup (Fin 2) ℝ)
      (EuclideanSpace ℂ (Fin 2))) :
    specialOrthogonalComplexificationConjugationPullback 2 a = a := by
  /- Use the established homotopy H(t,u+i*v)=u+i*R(pi*t)v on the
  original complexified real plane. It joins identity to coordinate
  conjugation and intertwines the native SO(2) action. Norm preservation
  provides properness of the whole compact-parameter homotopy.
  Apply the existing equivariant proper-homotopy pullback theorem to
  this H and the displayed original endpoint witnesses. That theorem
  retains one compact control and fixed-action bundle transport on
  the cylinder. Rewrite identity pullback, then evaluate the resulting
  homomorphism equality on a and reverse it to the stated direction. -/
  let := compactSpace_orthogonalGroup 2
  have hc : IsCompact (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    isCompact_iff_compactSpace.mpr inferInstance
  have hd : IsClosed {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hs : IsCompact (Matrix.specialOrthogonalGroup (Fin 2) ℝ :
      Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    hc.inter_right hd
  let : CompactSpace (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    isCompact_iff_compactSpace.mp hs
  obtain ⟨H, hp, he⟩ := exists_proper_specialOrthogonalPlaneConjugation_homotopy
  -- Apply proper homotopy invariance to the exact native action and coordinate conjugation.
  have h := equivariantSupportTripleKZeroPullback_eq_of_proper_homotopy
    (ContinuousMap.id (EuclideanSpace ℂ (Fin 2))) (orthogonalComplexificationConjugation 2)
    (fun _ _ ↦ rfl)
    (fun A z ↦ orthogonalComplexificationConjugation_equivariant 2
      (specialOrthogonalGroupInclusion 2 A) z)
    isProperMap_id (orthogonalComplexificationConjugation_isProperMap 2) H he hp
  rw [equivariantSupportTripleKZeroPullback_id] at h
  exact (DFunLike.congr_fun h a).symm

end AtiyahSinger
