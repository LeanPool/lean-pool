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
public import LeanPool.AtiyahSinger.Geometry.RelativeBundleSmoothing
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapPullback
public import LeanPool.AtiyahSinger.Topology.RealBundleSupport

/-!
# Relative smoothing on the punctured cotangent bundle

Public module ID: M0919.

Fine approximation smooths the original continuous homogeneous isomorphism
while fixing an exterior on which it already equals a smooth bundle map.
Radial normalization makes the new symbol homogeneous; its values at the
zero covectors are the prescribed exterior map. The homotopy retains the
actual original pullback fibers and is constant on the farther exterior.

This is the noncompact relative refinement of the smoothing supplement to
SG III.13 Lemma 13.3. Compactness is required only of the original base control;
the farther exterior is specified by a buffered inclusion. No uniform bound
for inverses at infinity is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [vectorBundleE : VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [vectorBundleF : VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  isFiniteRank_pullback

include hM hT hSC hE hF

private theorem exists_smooth_iso_homotopy_of_topology_eq
    (tE : TopologicalSpace (TotalSpace Unit E)) (tF : TopologicalSpace (TotalSpace Unit F))
    (hEt : modelTopology (EuclideanSpace ℂ (Fin r)) E = tE)
    (hFt : modelTopology (EuclideanSpace ℂ (Fin q)) F = tF)
    (A : Set M) (hA : IsClosed A) (U : Opens M) (hAU : A ⊆ (U : Set M)) :
    letI := tE
    letI := tF
    ∀ a : Iso E F,
      IsSmoothBundleMap (n := n) (r := r) (q := q) (M := U)
        (E := (ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ E)
        (F := (ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ F)
        (fun z ↦ (a.linearEquiv z.val).toLinearMap) →
      ∃ b : Iso E F,
        IsSmoothBundleMap (n := n) (r := r) (q := q) b.toHom.linearMap ∧
        ∃ H : IsoHomotopy a b, ∀ (t : unitInterval) (z : M), z ∈ A →
          ∀ v : E z, H.iso.linearEquiv (t, z) v = a.linearEquiv z v := by
  subst tE tF
  intro a ha
  exact a.exists_smooth_homotopy_relative A hA U hAU ha

omit hSC hE hF in
private theorem exists_homogeneous_boundary_of_smooth_exterior
    (h : SmoothCotangentMetric (n := n) (M := M)) (L : Set M)
    (c : ∀ x, E x →L[ℂ] F x) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let p := cotangentProjection (n := n) (M := M)
    let W : Opens (CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let incl : C(W, CotangentTotalSpace (n := n) (M := M)) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let RE := (incl : W → _) *ᵖ ((p : _ → M) *ᵖ E)
    let RF := (incl : W → _) *ᵖ ((p : _ → M) *ᵖ F)
    ∀ (α β : RelativeTriple ((p : _ → M) *ᵖ E) ((p : _ → M) *ᵖ F) cotangentZeroSetᶜ)
      (Hβ : IsoHomotopy α β),
      IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W) (E := RE) (F := RF)
        β.toHom.linearMap →
      (∀ (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0)
        (t : ℝ) (ht : 0 < t) (v : E x),
        α.linearEquiv ⟨⟨x, t • ξ⟩, smul_ne_zero ht.ne' hξ⟩ v =
          α.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v) →
      (∀ (t : unitInterval) (z : W), z.val.proj ∉ L →
        ∀ v : E z.val.proj, Hβ.iso.linearEquiv (t, z) v = c z.val.proj v) →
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
            ∀ (t : unitInterval) (z : (cotangentZeroSetᶜ :
                Set (CotangentTotalSpace (n := n) (M := M)))), z.val.proj ∉ L →
              ∀ v : E z.val.proj, H.iso.linearEquiv (t, z) v = c z.val.proj v := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  intro p W incl RE RF α β Hβ hβsmooth hα hFixed
  let (x : M) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let (x : M) : FiniteDimensional ℂ (F x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  obtain ⟨s, hi, hs⟩ := exists_elliptic_homogeneousSymbol_of_boundary
    (r := r) (q := q) h β.linearEquiv hβsmooth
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
      exact (Hβ.map_one z v).symm.trans (hFixed 1 z hx v)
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
  refine ⟨s', hi', hext, γ, hγ, H, ?_⟩
  intro t z hz v
  change Hβ.iso.linearEquiv (t, j z) v = _
  exact hFixed t (j z) hz v

-- The native model comparison retains three dependent pullback atlases and one fixed cylinder.
/-- Relative homogeneous smoothing retains the same exterior map and an actual fixed homotopy. -/
theorem exists_smooth_homogeneous_boundary_relative
    (h : SmoothCotangentMetric (n := n) (M := M))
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
      (hξ : ξ ≠ 0) (v : E x), α.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = c x v) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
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
          ∀ (t : unitInterval) (z : (cotangentZeroSetᶜ :
              Set (CotangentTotalSpace (n := n) (M := M)))), z.val.proj ∉ L →
            ∀ v : E z.val.proj, H.iso.linearEquiv (t, z) v = c z.val.proj v := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let CT := CotangentTotalSpace (n := n) (M := M)
  let V₀ := EuclideanSpace ℝ (Fin n)
  -- The original total topology is second countable without a compact base.
  let : RealBundle.IsFiniteRank (CotangentModel n) (CotangentFiber (n := n) (M := M)) :=
    RealBundle.isFiniteRank_of_vectorBundle _ _
  let : SecondCountableTopology CT :=
    RealBundle.secondCountableTopology_totalSpace (CotangentModel n) (CotangentFiber (M := M))
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  have hπ := contMDiff_cotangentProjection_euclidean (n := n) (M := M)
  let p : C(CT, M) := cotangentProjection (n := n) (M := M)
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let hE' : IsSmoothComplexBundle (n := n + n) (r := r) E' :=
    isSmoothComplexBundle_pullback E p hπ
  let hF' : IsSmoothComplexBundle (n := n + n) (r := q) F' :=
    isSmoothComplexBundle_pullback F p hπ
  let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
  let incl : C(W, CT) := ⟨Subtype.val, continuous_subtype_val⟩
  let RE := (incl : W → CT) *ᵖ E'
  let RF := (incl : W → CT) *ᵖ F'
  let : FiberBundle (EuclideanSpace ℂ (Fin r)) E' := FiberBundle.pullback p
  let : FiberBundle (EuclideanSpace ℂ (Fin q)) F' := FiberBundle.pullback p
  let : VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E' := VectorBundle.pullback ℂ p
  let : VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F' := VectorBundle.pullback ℂ p
  let : FiberBundle (EuclideanSpace ℂ (Fin r)) RE := FiberBundle.pullback incl
  let : FiberBundle (EuclideanSpace ℂ (Fin q)) RF := FiberBundle.pullback incl
  let pulledVectorBundleE : VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) RE :=
    VectorBundle.pullback ℂ incl
  let pulledVectorBundleF : VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) RF :=
    VectorBundle.pullback ℂ incl
  let hRE : IsSmoothComplexBundle (n := n + n) (r := r) RE :=
    isSmoothComplexBundle_pullback E' incl contMDiff_subtype_val
  let hRF : IsSmoothComplexBundle (n := n + n) (r := q) RF :=
    isSmoothComplexBundle_pullback F' incl contMDiff_subtype_val
  let proj : C(W, M) := p.comp incl
  let A : Set W := proj ⁻¹' (interior L)ᶜ
  let U : Opens W := ⟨proj ⁻¹' Kᶜ, hK.isClosed.isOpen_compl.preimage proj.continuous⟩
  have hA : IsClosed A := isOpen_interior.isClosed_compl.preimage proj.continuous
  have hAU : A ⊆ (U : Set W) := fun _ hz hKz ↦ hz (hKL hKz)
  let tRE : TopologicalSpace (TotalSpace Unit RE) :=
    @Pullback.TotalSpace.topologicalSpace CT Unit E' W (incl : W → CT) _
      (@Pullback.TotalSpace.topologicalSpace M Unit E CT (p : CT → M) _
        (modelTopology (EuclideanSpace ℂ (Fin r)) E))
  let tRF : TopologicalSpace (TotalSpace Unit RF) :=
    @Pullback.TotalSpace.topologicalSpace CT Unit F' W (incl : W → CT) _
      (@Pullback.TotalSpace.topologicalSpace M Unit F CT (p : CT → M) _
        (modelTopology (EuclideanSpace ℂ (Fin q)) F))
  have hREtop : modelTopology (EuclideanSpace ℂ (Fin r)) RE = tRE := by
    rw [modelTopology_pullback_eq, modelTopology_pullback_eq]
  have hRFtop : modelTopology (EuclideanSpace ℂ (Fin q)) RF = tRF := by
    rw [modelTopology_pullback_eq, modelTopology_pullback_eq]
  -- Pulling back the exterior map proves smoothness in the same three nested native atlases.
  have hrestricted : IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := U)
      (E := (ContinuousMap.subtypeVal (U : Set W) : U → W) *ᵖ RE)
      (F := (ContinuousMap.subtypeVal (U : Set W) : U → W) *ᵖ RF)
      (fun z ↦ (α.linearEquiv z.val).toLinearMap) := by
    let j : C(U, W) := ContinuousMap.subtypeVal (U : Set W)
    let exterior (z : W) : RE z →ₗ[ℂ] RF z := (c (proj z)).toLinearMap
    have hsm := hc.pullback_three (m := n + n) (k := n + n) (l := n + n)
      p incl j hπ contMDiff_subtype_val contMDiff_subtype_val
    have hmaps : (fun z : U ↦ (α.linearEquiv z.val).toLinearMap) =
        (fun z : U ↦ exterior (j z)) := by
      funext z
      apply LinearMap.ext
      intro v
      exact hαc z.val.val.proj z.property z.val.val.snd z.val.property v
    let Smooth (a : ∀ z : U, RE z.val →ₗ[ℂ] RF z.val) :=
      IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := U)
        (E := (j : U → W) *ᵖ RE) (F := (j : U → W) *ᵖ RF) a
    exact (congrArg Smooth hmaps).mpr hsm
  have hSmoothAvailable := exists_smooth_iso_homotopy_of_topology_eq
    (n := n + n) (r := r) (q := q) (M := W) (E := RE) (F := RF)
    (vectorBundleE := pulledVectorBundleE) (vectorBundleF := pulledVectorBundleF)
    (hE := hRE) (hF := hRF) tRE tRF hREtop hRFtop A hA U hAU
  have hSmoothingForAlpha := hSmoothAvailable α
  have hsmoothing := hSmoothingForAlpha hrestricted
  let β := hsmoothing.choose
  have hβsmooth := hsmoothing.choose_spec.1
  let Hβ := hsmoothing.choose_spec.2.choose
  have hHβ := hsmoothing.choose_spec.2.choose_spec
  have hFixed (t : unitInterval) (z : W) (hz : z.val.proj ∉ L) (v : E z.val.proj) :
      Hβ.iso.linearEquiv (t, z) v = c z.val.proj v :=
    (hHβ t z (fun hin ↦ hz (interior_subset hin)) v).trans
      (hαc z.val.proj (fun hin ↦ hz (interior_subset (hKL hin))) z.val.snd z.property v)
  exact exists_homogeneous_boundary_of_smooth_exterior h L c α β Hβ hβsmooth hα hFixed

end AtiyahSinger.ComplexBundle
