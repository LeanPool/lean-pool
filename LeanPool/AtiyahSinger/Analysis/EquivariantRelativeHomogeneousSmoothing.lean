/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CotangentBoundarySmoothness
public import LeanPool.AtiyahSinger.Analysis.EllipticSymbolTriple
public import LeanPool.AtiyahSinger.Analysis.OpenOperatorCoordinates
public import LeanPool.AtiyahSinger.Geometry.CotangentEuclideanModel
public import LeanPool.AtiyahSinger.Geometry.EquivariantRelativeBundleSmoothing
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantPullback
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapPullback
public import LeanPool.AtiyahSinger.Topology.RealBundleSupport

/-!
# Equivariant relative homogeneous smoothing

Public module ID: M0563.

Smooth the actual homogeneous boundary using its original group actions and
one prescribed invariant cutoff. The radial homotopy fixes the prescribed
exterior at every time and intertwines the original pulled fiber actions.

This is the equivariant relative refinement of SG III.13.3, using invariant
metrics and fine approximation. The base need not be compact or have finite
CW type. The buffer and invariant cutoff remain explicit data.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology


private theorem modelTopology_iterated_pullback_eq
    {X Y Z H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Z → Type*) [TopologicalSpace (TotalSpace H D)] (p : Y → Z) (q : X → Y) :
    modelTopology H (q *ᵖ (p *ᵖ D)) =
      @Pullback.TotalSpace.topologicalSpace Y Unit (p *ᵖ D) X q _
        (@Pullback.TotalSpace.topologicalSpace Z Unit D Y p _ (modelTopology H D)) :=
  (modelTopology_pullback_eq (p *ᵖ D) q).trans
    (congrArg (@Pullback.TotalSpace.topologicalSpace Y Unit (p *ᵖ D) X q _)
      (modelTopology_pullback_eq D p))

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  isFiniteRank_pullback

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G] [hGC : CompactSpace G] [hGT : T2Space G]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

@[instance_reducible]
private def restrictOpenMulAction
    {K Y : Type*} [Monoid K] [TopologicalSpace Y] [MulAction K Y]
    (W : Opens Y) (h : ∀ (g : K) (w : W), g • w.val ∈ (W : Set Y)) : MulAction K W where
  smul g w := ⟨g • w.val, h g w⟩
  one_smul w := Subtype.ext (one_smul K w.val)
  mul_smul g k w := Subtype.ext (mul_smul g k w.val)

private theorem continuousSMul_restrictOpen
    {K Y : Type*} [Monoid K] [TopologicalSpace K] [TopologicalSpace Y]
    [MulAction K Y] [ContinuousSMul K Y] (W : Opens Y)
    (h : ∀ (g : K) (w : W), g • w.val ∈ (W : Set Y)) :
    letI := restrictOpenMulAction W h
    ContinuousSMul K W := by
  let := restrictOpenMulAction W h
  exact ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

omit [IsTopologicalGroup G] hG hGC hGT in
private theorem contMDiffSMul_restrictOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] [ChartedSpace X Y] [MulAction G Y]
    [ContMDiffSMul IG 𝓘(ℝ, X) ∞ G Y] (W : Opens Y)
    (h : ∀ (g : G) (w : W), g • w.val ∈ (W : Set Y)) :
    letI := restrictOpenMulAction W h
    ContMDiffSMul IG 𝓘(ℝ, X) ∞ G W := by
  let := restrictOpenMulAction W h
  constructor
  exact (ContMDiff.subtypeVal_comp_iff W (fun p : G × W ↦ p.1 • p.2)).mp
    (contMDiff_fst.smul (contMDiff_subtype_val.comp contMDiff_snd))

private def isoWithEqualTopologies {X : Type*} {E F : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    {e e' : TopologicalSpace (TotalSpace Unit E)} {f f' : TopologicalSpace (TotalSpace Unit F)}
    (he : e = e') (hf : f = f') (a : @Iso X E F _ _ _ _ e f) :
    @Iso X E F _ _ _ _ e' f' where
  linearEquiv := @Iso.linearEquiv X E F _ _ _ _ e f a
  continuous_total := by
    cases he
    cases hf
    exact a.continuous_total
  continuous_symm := by
    cases he
    cases hf
    exact a.continuous_symm

private def isoHomotopyWithEqualTopologies {X : Type*} [TopologicalSpace X] {E F : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    {e e' : TopologicalSpace (TotalSpace Unit E)} {f f' : TopologicalSpace (TotalSpace Unit F)}
    (he : e = e') (hf : f = f')
    {a b : @Iso X E F _ _ _ _ e f} {a' : @Iso X E F _ _ _ _ e' f'}
    (H : @IsoHomotopy X _ E _ _ e F _ _ f a b)
    (ha : ∀ x v, @Iso.linearEquiv X E F _ _ _ _ e f a x v =
      @Iso.linearEquiv X E F _ _ _ _ e' f' a' x v) :
    @IsoHomotopy X _ E _ _ e' F _ _ f' a' (isoWithEqualTopologies he hf b) where
  iso := isoWithEqualTopologies
    (congrArg (fun t ↦ @Pullback.TotalSpace.topologicalSpace X Unit E
      (unitInterval × X) Prod.snd _ t) he)
    (congrArg (fun t ↦ @Pullback.TotalSpace.topologicalSpace X Unit F
      (unitInterval × X) Prod.snd _ t) hf)
    (@IsoHomotopy.iso X _ E _ _ e F _ _ f a b H)
  map_zero x v := (@IsoHomotopy.map_zero X _ E _ _ e F _ _ f a b H x v).trans (ha x v)
  map_one := @IsoHomotopy.map_one X _ E _ _ e F _ _ f a b H

omit hSC hE hF hG hGC hGT in
private theorem exists_radial_homogeneous_realization
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = h.length x ξ)
    (L : Set M) (c : ∀ x, E x →L[ℂ] F x)
    (α β : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ)
    (hα : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0)
      (t : ℝ) (ht : 0 < t) (v : E x),
      α.linearEquiv ⟨⟨x, t • ξ⟩, smul_ne_zero ht.ne' hξ⟩ v =
        α.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v)
    (Hβ : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      IsoHomotopy α β)
    (hExterior : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (z : (cotangentZeroSetᶜ : Set (CotangentTotalSpace (n := n) (M := M)))),
        z.val.proj ∉ L → ∀ v : E z.val.proj, α.linearEquiv z v = c z.val.proj v)
    (hHβ : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (t : unitInterval) (z : (cotangentZeroSetᶜ : Set (CotangentTotalSpace (n := n) (M := M)))),
        z.val.proj ∉ L → ∀ v : E z.val.proj, Hβ.iso.linearEquiv (t, z) v = α.linearEquiv z v)
    (hHβEq : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      ∀ (t : unitInterval) (g : G)
        (z : (cotangentZeroSetᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
        (hgz : (g • z.val).snd ≠ 0) (v : E z.val.proj),
        Hβ.iso.linearEquiv (t, ⟨g • z.val, hgz⟩) (σE.linearMap g z.val.proj v) =
          σF.linearMap g z.val.proj (Hβ.iso.linearEquiv (t, z) v))
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
    (hi : IsEllipticGlobalSymbol E F s.val)
    (hs : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) (v : E x),
        s.val x ξ v = β.linearEquiv ⟨⟨x, h.normalize x ξ⟩, h.normalize_ne_zero x ξ hξ⟩ v) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
      IsEllipticGlobalSymbol E F s.val ∧
      (∀ (x : M), x ∉ L → ∀ ξ : CotangentFiber (n := n) x, s.val x ξ = c x) ∧
      ∃ β : RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ,
        (∀ (z : (cotangentZeroSetᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
          (v : E z.val.proj), β.linearEquiv z v = s.val z.val.proj z.val.snd v) ∧
        ∃ H : IsoHomotopy α β,
          (∀ (t : unitInterval) (z : (cotangentZeroSetᶜ :
              Set (CotangentTotalSpace (n := n) (M := M)))), z.val.proj ∉ L →
            ∀ v : E z.val.proj, H.iso.linearEquiv (t, z) v = c z.val.proj v) ∧
          (∀ (t : unitInterval) (g : G) (z : CotangentTotalSpace (n := n) (M := M))
            (hz : z.snd ≠ 0) (hgz : (g • z).snd ≠ 0) (v : E z.proj),
            H.iso.linearEquiv (t, ⟨g • z, hgz⟩) (σE.linearMap g z.proj v) =
              σF.linearMap g z.proj (H.iso.linearEquiv (t, ⟨z, hz⟩) v)) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let CT := CotangentTotalSpace (n := n) (M := M)
  let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
  have hzero (g : G) (z : CT) : (g • z).snd = 0 ↔ z.snd = 0 := by
    rw [← h.length_eq_zero_iff (g • z).proj (g • z).snd,
      ← h.length_eq_zero_iff z.proj z.snd]
    exact congrArg (fun r ↦ r = 0) (hInv g z.proj z.snd) ▸ Iff.rfl
  let s' := homogeneousGlobalSymbolSpace.withZeroValue s c
  have hs' (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) :
      s'.val x ξ = s.val x ξ :=
    homogeneousGlobalSymbolSpace.withZeroValue_of_ne_zero s c x ξ hξ
  have hi' : IsEllipticGlobalSymbol E F s'.val := by
    intro x ξ hξ
    rw [hs' x ξ hξ]
    exact hi x ξ hξ
  have hext (x : M) (hx : x ∉ L) (ξ : CotangentFiber (n := n) x) :
      s'.val x ξ = c x := by
    by_cases hξ : ξ = 0
    · subst ξ
      exact homogeneousGlobalSymbolSpace.withZeroValue_zero s c x
    · rw [hs' x ξ hξ]
      ext v
      rw [hs x ξ hξ]
      let z : W := ⟨⟨x, h.normalize x ξ⟩, h.normalize_ne_zero x ξ hξ⟩
      exact (Hβ.map_one z v).symm.trans
        ((hHβ 1 z hx v).trans (hExterior z hx v))
  let j : W → W := fun z ↦ h.cosphereInclusion (h.radial z)
  let J := radialCotangentCylinderIso (E := E) (F := F) h Hβ.iso
  let γ := ellipticSymbolBoundary s.val s.property.1.continuous hi
  have hγ (z : W) (v : E z.val.proj) : γ.linearEquiv z v =
      s'.val z.val.proj z.val.snd v :=
    (ellipticSymbolBoundary_apply s.val s.property.1.continuous hi z v).trans
      (DFunLike.congr_fun (hs' _ _ z.property) v).symm
  have hJzero (z : W) (v : E z.val.proj) : J.linearEquiv (0, z) v = α.linearEquiv z v := by
    change Hβ.iso.linearEquiv (0, j z) v = _
    exact (Hβ.map_zero (j z) v).trans
      (hα z.val.proj z.val.snd z.property (h.length z.val.proj z.val.snd)⁻¹
        (inv_pos.mpr (h.length_pos _ _ z.property)) v)
  have hJone (z : W) (v : E z.val.proj) : J.linearEquiv (1, z) v = γ.linearEquiv z v := by
    change Hβ.iso.linearEquiv (1, j z) v = _
    exact (Hβ.map_one (j z) v).trans
      (((ellipticSymbolBoundary_apply s.val s.property.1.continuous hi z v).trans
        (hs _ _ z.property v)).symm)
  let H : IsoHomotopy α γ :=
    { iso := J
      map_zero := hJzero
      map_one := hJone }
  refine ⟨s', hi', hext, γ, hγ, H, ?_, ?_⟩
  · intro t z hz v
    change Hβ.iso.linearEquiv (t, j z) v = _
    exact (hHβ t (j z) hz v).trans (hExterior (j z) hz v)
  · -- Invariant length makes the full radial cylinder equivariant.
    intro t g z hz hgz v
    have hnorm : h.normalize (g • z).proj (g • z).snd =
        (g • (⟨z.proj, h.normalize z.proj z.snd⟩ : CT)).snd := by
      have hlen : h.length (g • z).proj (g • z).snd = h.length z.proj z.snd :=
        hInv g z.proj z.snd
      simp only [SmoothCotangentMetric.normalize, hlen]
      rfl
    have hsame (x : M) (ξ η : CotangentFiber (n := n) x)
        (hξ : ξ ≠ 0) (hη : η ≠ 0) (heq : ξ = η) (u : E x) :
        Hβ.iso.linearEquiv (t, ⟨⟨x, ξ⟩, hξ⟩) u =
          Hβ.iso.linearEquiv (t, ⟨⟨x, η⟩, hη⟩) u := by
      subst η
      rfl
    have hgne : (g • (⟨z.proj, h.normalize z.proj z.snd⟩ : CT)).snd ≠ 0 :=
      fun hzero' ↦ h.normalize_ne_zero z.proj z.snd hz
        ((hzero g ⟨z.proj, h.normalize z.proj z.snd⟩).mp hzero')
    change Hβ.iso.linearEquiv (t, j ⟨g • z, hgz⟩) (σE.linearMap g z.proj v) =
      σF.linearMap g z.proj (Hβ.iso.linearEquiv (t, j ⟨z, hz⟩) v)
    exact (hsame (g • z).proj _ _ (h.normalize_ne_zero _ _ hgz) hgne hnorm
      (σE.linearMap g z.proj v)).trans (hHβEq t g (j ⟨z, hz⟩) hgne v)

/-- A relative smoothing on the fixed punctured cotangent bundle with its realized symbol. -/
def HasEquivariantRelativeHomogeneousSmoothing
    (L : Set M) (c : ∀ x, E x →L[ℂ] F x)
    (α : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ) : Prop :=
    let := modelTopology (EuclideanSpace ℂ (Fin r)) E
    let := modelTopology (EuclideanSpace ℂ (Fin q)) F
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
      IsEllipticGlobalSymbol E F s.val ∧
      (∀ (x : M), x ∉ L → ∀ ξ : CotangentFiber (n := n) x, s.val x ξ = c x) ∧
      ∃ β : RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ,
        (∀ (z : (cotangentZeroSetᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
          (v : E z.val.proj), β.linearEquiv z v = s.val z.val.proj z.val.snd v) ∧
        ∃ H : IsoHomotopy α β,
          (∀ (t : unitInterval) (z : (cotangentZeroSetᶜ :
              Set (CotangentTotalSpace (n := n) (M := M)))), z.val.proj ∉ L →
            ∀ v : E z.val.proj, H.iso.linearEquiv (t, z) v = c z.val.proj v) ∧
          (∀ (t : unitInterval) (g : G) (z : CotangentTotalSpace (n := n) (M := M))
            (hz : z.snd ≠ 0) (hgz : (g • z).snd ≠ 0) (v : E z.proj),
            H.iso.linearEquiv (t, ⟨g • z, hgz⟩) (σE.linearMap g z.proj v) =
              σF.linearMap g z.proj (H.iso.linearEquiv (t, ⟨z, hz⟩) v))

private def HasEquivariantPuncturedSmoothing
    (L : Set M)
    (α : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ) : Prop :=
    let := modelTopology (EuclideanSpace ℂ (Fin r)) E
    let := modelTopology (EuclideanSpace ℂ (Fin q)) F
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    let CT := CotangentTotalSpace (n := n) (M := M)
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let p : C(CT, M) := cotangentProjection (n := n) (M := M)
    let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let incl : C(W, CT) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ β : RelativeTriple (p *ᵖ E) (p *ᵖ F) cotangentZeroSetᶜ,
      IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W)
        (E := incl *ᵖ (p *ᵖ E)) (F := incl *ᵖ (p *ᵖ F))
        (fun z ↦ (β.linearEquiv z).toLinearMap) ∧
      ∃ H : IsoHomotopy α β,
        (∀ (t : unitInterval) (z : W), z.val.proj ∉ L →
          ∀ v : E z.val.proj, H.iso.linearEquiv (t, z) v = α.linearEquiv z v) ∧
        (∀ (t : unitInterval) (g : G) (z : W) (hgz : (g • z.val).snd ≠ 0) (v : E z.val.proj),
          H.iso.linearEquiv (t, ⟨g • z.val, hgz⟩) (σE.linearMap g z.val.proj v) =
            σF.linearMap g z.val.proj (H.iso.linearEquiv (t, z) v))

include hM hT hSC hE hF hG hGC hAction hσE hσF

omit hGT in
private theorem exists_equivariant_punctured_smoothing
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = h.length x ξ)
    (K L : Set M) (hK : IsCompact K)
    (c : ∀ x, E x →L[ℂ] F x)
    (hc : IsSmoothBundleMap (n := n) (r := r) (q := q) (fun x ↦ (c x).toLinearMap))
    (α : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ)
    (hαc : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M), x ∉ K → ∀ (ξ : CotangentFiber (n := n) x)
      (hξ : ξ ≠ 0) (v : E x), α.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = c x v)
    (hαEq : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := M))
        (hz : z.snd ≠ 0) (hgz : (g • z).snd ≠ 0) (v : E z.proj),
        α.linearEquiv ⟨g • z, hgz⟩ (σE.linearMap g z.proj v) =
          σF.linearMap g z.proj (α.linearEquiv ⟨z, hz⟩ v))
    (χ : M → ℝ)
    (hχsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχK : tsupport χ ⊆ Kᶜ) (hχL : ∀ x ∉ L, χ x = 1)
    (hχbounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχinv : ∀ (g : G) (x : M), χ (g • x) = χ x) :
    HasEquivariantPuncturedSmoothing (n := n) (r := r) (q := q) IG σE σF L α := by
  unfold HasEquivariantPuncturedSmoothing
  classical
  intro _ _ _ CT p W incl
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  -- The original total topology is second countable without a compact base.
  let : RealBundle.IsFiniteRank (CotangentModel n) (CotangentFiber (n := n) (M := M)) :=
    RealBundle.isFiniteRank_of_vectorBundle _ _
  let : SecondCountableTopology CT :=
    RealBundle.secondCountableTopology_totalSpace (CotangentModel n) (CotangentFiber (M := M))
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  have hπ := contMDiff_cotangentProjection_euclidean (n := n) (M := M)
  let := contMDiffSMul_cotangentEuclidean (n := n) (G := G) (M := M) IG
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let hE' : IsSmoothComplexBundle (n := n + n) (r := r) E' :=
    isSmoothComplexBundle_pullback E p hπ
  let hF' : IsSmoothComplexBundle (n := n + n) (r := q) F' :=
    isSmoothComplexBundle_pullback F p hπ
  have hzero (g : G) (z : CT) : (g • z).snd = 0 ↔ z.snd = 0 :=
    (h.length_eq_zero_iff (g • z).proj (g • z).snd).symm.trans
      ((congrArg (fun r : ℝ ↦ r = 0) (hInv g z.proj z.snd)).to_iff.trans
        (h.length_eq_zero_iff z.proj z.snd))
  have hW (g : G) (z : W) : g • z.val ∈ (W : Set CT) :=
    fun hz ↦ z.property ((hzero g z.val).mp hz)
  let := restrictOpenMulAction W hW
  let := continuousSMul_restrictOpen W hW
  let := contMDiffSMul_restrictOpen (X := EuclideanSpace ℝ (Fin (n + n))) IG W hW
  let RE := (incl : W → CT) *ᵖ E'
  let RF := (incl : W → CT) *ᵖ F'
  let hRE : IsSmoothComplexBundle (n := n + n) (r := r) RE :=
    isSmoothComplexBundle_pullback E' incl contMDiff_subtype_val
  let hRF : IsSmoothComplexBundle (n := n + n) (r := q) RF :=
    isSmoothComplexBundle_pullback F' incl contMDiff_subtype_val
  let proj : C(W, M) := p.comp incl
  let A : Set W := proj ⁻¹' Lᶜ
  let U : Opens W := ⟨proj ⁻¹' Kᶜ, hK.isClosed.isOpen_compl.preimage proj.continuous⟩
  let χW : W → ℝ := fun z ↦ χ (proj z)
  have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ proj := hπ.comp contMDiff_subtype_val
  have hχW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) 𝓘(ℝ, ℝ) ∞ χW :=
    hχsmooth.comp hproj
  have hχWU : tsupport χW ⊆ (U : Set W) := by
    apply (tsupport_comp_subset_preimage _ proj.continuous).trans
    exact Set.preimage_mono hχK
  let tRE : TopologicalSpace (TotalSpace Unit RE) :=
    @Pullback.TotalSpace.topologicalSpace CT Unit E' W (incl : W → CT) _
      (@Pullback.TotalSpace.topologicalSpace M Unit E CT (p : CT → M) _
        (modelTopology (EuclideanSpace ℂ (Fin r)) E))
  let tRF : TopologicalSpace (TotalSpace Unit RF) :=
    @Pullback.TotalSpace.topologicalSpace CT Unit F' W (incl : W → CT) _
      (@Pullback.TotalSpace.topologicalSpace M Unit F CT (p : CT → M) _
        (modelTopology (EuclideanSpace ℂ (Fin q)) F))
  have hREtop : modelTopology (EuclideanSpace ℂ (Fin r)) RE = tRE :=
    modelTopology_iterated_pullback_eq E (p : CT → M) (incl : W → CT)
  have hRFtop : modelTopology (EuclideanSpace ℂ (Fin q)) RF = tRF :=
    modelTopology_iterated_pullback_eq F (p : CT → M) (incl : W → CT)
  -- Pulling back the exterior map proves smoothness in the same three nested native atlases.
  let inclusion : C(U, W) := ContinuousMap.subtypeVal (U : Set W)
  let model := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
  have smoothInclusion : ContMDiff model model ∞ inclusion := contMDiff_subtype_val
  have smoothPunctured : ContMDiff model model ∞ incl := contMDiff_subtype_val
  have hrestricted := hc.pullback_three_congr (m := n + n) (k := n + n) (l := n + n)
    p incl inclusion hπ smoothPunctured smoothInclusion
    (fun z ↦ (α.linearEquiv z.val).toLinearMap)
    (fun z v ↦ hαc z.val.val.proj z.property z.val.val.snd z.val.property v)
  -- The native modeled pullbacks preserve the original moving-fiber maps.
  let ρE := σE.modelPullback p (fun _ _ ↦ rfl)
  let ρF := σF.modelPullback p (fun _ _ ↦ rfl)
  let ρRE := ρE.modelPullback incl (fun _ _ ↦ rfl)
  let ρRF := ρF.modelPullback incl (fun _ _ ↦ rfl)
  have hρE := σE.modelPullback_isSmooth IG hσE p (fun _ _ ↦ rfl) hπ
  have hρF := σF.modelPullback_isSmooth IG hσF p (fun _ _ ↦ rfl) hπ
  have hρRE :=
    ρE.modelPullback_isSmooth IG hρE incl (fun _ _ ↦ rfl) contMDiff_subtype_val
  have hρRF :=
    ρF.modelPullback_isSmooth IG hρF incl (fun _ _ ↦ rfl) contMDiff_subtype_val
  let : TopologicalSpace (TotalSpace Unit RE) := modelTopology (EuclideanSpace ℂ (Fin r)) RE
  let : TopologicalSpace (TotalSpace Unit RF) := modelTopology (EuclideanSpace ℂ (Fin q)) RF
  let αm : Iso RE RF := isoWithEqualTopologies hREtop.symm hRFtop.symm α
  have hαm (g : G) (z : W) (v : RE z) :=
    hαEq g z.val z.property (g • z).property v
  let := FiberBundle.pullback (F := EuclideanSpace ℂ (Fin r)) (E := E) p
  let := VectorBundle.pullback (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin r)) (E := E) p
  let := FiberBundle.pullback (F := EuclideanSpace ℂ (Fin q)) (E := F) p
  let := VectorBundle.pullback (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin q)) (E := F) p
  let sourceBundle : FiberBundle (EuclideanSpace ℂ (Fin r)) RE :=
    FiberBundle.pullback (F := EuclideanSpace ℂ (Fin r)) (E := E') incl
  let sourceVectorBundle : VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) RE :=
    VectorBundle.pullback (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin r)) (E := E') incl
  let targetBundle : FiberBundle (EuclideanSpace ℂ (Fin q)) RF :=
    FiberBundle.pullback (F := EuclideanSpace ℂ (Fin q)) (E := F') incl
  let targetVectorBundle : VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) RF :=
    VectorBundle.pullback (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin q)) (E := F') incl
  obtain ⟨βm, hβsmooth, _, Hm, hHmEq, hHmFixed⟩ :=
    @Iso.exists_equivariant_smooth_homotopy_relative (n + n) r q W _ _
    RE RF _ _ _ sourceBundle sourceVectorBundle _ _ _ targetBundle targetVectorBundle
    _ _ _ hRE hRF V HG G _ _ _ IG _ _ _ _ _ _ _ _ _
    ρRE ρRF hρRE hρRF αm hαm A U χW hχW hχWU
    (fun z hz ↦ hχL (proj z) hz) (fun z ↦ hχbounds (proj z))
    (fun g z ↦ hχinv g (proj z)) hrestricted
  -- Restore the original restriction topology without changing any fiber map.
  let : TopologicalSpace (TotalSpace Unit RE) := tRE
  let : TopologicalSpace (TotalSpace Unit RF) := tRF
  let β : RelativeTriple E' F' cotangentZeroSetᶜ :=
    isoWithEqualTopologies hREtop hRFtop βm
  let Hβ : IsoHomotopy α β :=
    isoHomotopyWithEqualTopologies hREtop hRFtop Hm (fun _ _ ↦ rfl)
  exact ⟨β, hβsmooth, Hβ, (fun t z hz v ↦ hHmFixed t z hz v),
    (fun t g z _ v ↦ hHmEq t g z v)⟩

-- The native model comparison retains three dependent pullback atlases and one fixed cylinder.
omit hGT in
/-- Relative homogeneous smoothing retains the same exterior map and an actual fixed homotopy. -/
theorem exists_equivariant_smooth_homogeneous_boundary_relative
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = h.length x ξ)
    (K L : Set M) (hK : IsCompact K) (hKL : K ⊆ interior L)
    (c : ∀ x, E x →L[ℂ] F x)
    (hc : IsSmoothBundleMap (n := n) (r := r) (q := q) (fun x ↦ (c x).toLinearMap))
    (α : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      RelativeTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        cotangentZeroSetᶜ)
    (hα : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0)
      (t : ℝ) (ht : 0 < t) (v : E x),
      α.linearEquiv ⟨⟨x, t • ξ⟩, smul_ne_zero ht.ne' hξ⟩ v =
        α.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v)
    (hαc : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M), x ∉ K → ∀ (ξ : CotangentFiber (n := n) x)
      (hξ : ξ ≠ 0) (v : E x), α.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = c x v)
    (hαEq : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := M))
        (hz : z.snd ≠ 0) (hgz : (g • z).snd ≠ 0) (v : E z.proj),
        α.linearEquiv ⟨g • z, hgz⟩ (σE.linearMap g z.proj v) =
          σF.linearMap g z.proj (α.linearEquiv ⟨z, hz⟩ v))
    (χ : M → ℝ)
    (hχsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχK : tsupport χ ⊆ Kᶜ) (hχL : ∀ x ∉ L, χ x = 1)
    (hχbounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχinv : ∀ (g : G) (x : M), χ (g • x) = χ x) :
    HasEquivariantRelativeHomogeneousSmoothing (n := n) (r := r) (q := q)
      IG σE σF L c α := by
  unfold HasEquivariantRelativeHomogeneousSmoothing
  classical
  intro _ _ _
  obtain ⟨β, hβsmooth, Hβ, hHβ, hHβEq⟩ :=
    exists_equivariant_punctured_smoothing IG σE σF hσE hσF h hInv K L hK c hc α hαc hαEq
      χ hχsmooth hχK hχL hχbounds hχinv
  let (x : M) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let (x : M) : FiniteDimensional ℂ (F x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  obtain ⟨symbol, hsymbolElliptic, hsymbolBoundary⟩ := exists_elliptic_homogeneousSymbol_of_boundary
    (r := r) (q := q) h β.linearEquiv hβsmooth
  exact exists_radial_homogeneous_realization IG σE σF h hInv L c α β hα Hβ
    (fun z hz v ↦ hαc z.val.proj (fun hin ↦ hz (interior_subset (hKL hin))) _ z.property v)
    hHβ hHβEq
    symbol hsymbolElliptic hsymbolBoundary

end AtiyahSinger.ComplexBundle
