/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentSupport
public import LeanPool.AtiyahSinger.Geometry.EquivariantRelativeCotangentRadial
public import LeanPool.AtiyahSinger.Topology.EquivariantCotangentBaseFlattening
public import LeanPool.AtiyahSinger.Geometry.InvariantCotangentMetric
public import LeanPool.AtiyahSinger.Topology.EquivariantBundleHomotopy
import LeanPool.AtiyahSinger.Topology.EquivariantCotangentStabilization
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleKZero
import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleCongr
public import LeanPool.AtiyahSinger.Topology.SupportTripleTransport

import LeanPool.AtiyahSinger.Topology.RealBundleSupport

/-!
# Relative homogeneous representatives of the original equivariant support triple

Public module ID: M1803.

The actual zero-section bundle comparisons, an invariant base cutoff and the
relative radial homotopy produce a homogeneous projection-pullback triple.
Its control is the zero section over the specified compact base window, its
boundary is an actual base isomorphism off that window, and its class remains
the original equivariant support class.

This is the relative equivariant supplement to SG III.13 Lemma 13.3. Fiber
contraction compares bundles only; no support pullback along contraction or
finite CW assumption on an eventual common open source is used.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff

private theorem exists_iteratedPullback_boundary
    {X Y Z B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace B] (p : C(Y, X)) (q : C(Z, Y)) (r : C(B, Z))
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (a : Iso (q *ᵖ (p *ᵖ E)) (q *ᵖ (p *ᵖ F))) :
    ∃ b : Iso (((p.comp q).comp r) *ᵖ E) (((p.comp q).comp r) *ᵖ F),
      ∀ x v, b.linearEquiv x v = a.linearEquiv (r x) v := by
  let e := pullbackCompIso (E := E) p q
  let f := pullbackCompIso (E := F) p q
  let e' := pullbackCompIso (E := E) (p.comp q) r
  let f' := pullbackCompIso (E := F) (p.comp q) r
  let b := e'.symm.trans (Iso.pullback r (e.symm.trans (a.trans f))) |>.trans f'
  refine ⟨b, ?_⟩
  intro x v
  have he' : (e'.linearEquiv x).symm v = v := by
    apply (e'.linearEquiv x).injective
    exact ((e'.linearEquiv x).apply_symm_apply v).trans
      (pullbackCompIso_apply (E := E) (p.comp q) r x v).symm
  have he : (e.linearEquiv (r x)).symm v = v := by
    apply (e.linearEquiv (r x)).injective
    exact ((e.linearEquiv (r x)).apply_symm_apply v).trans
      (pullbackCompIso_apply (E := E) p q (r x) v).symm
  change f'.linearEquiv x (f.linearEquiv (r x)
    (a.linearEquiv (r x) ((e.linearEquiv (r x)).symm ((e'.linearEquiv x).symm v)))) = _
  rw [he', he]
  exact (pullbackCompIso_apply (E := F) (p.comp q) r x _).trans
    (pullbackCompIso_apply (E := F) p q (r x) _)

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [hDim : FiniteDimensional ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent isFiniteRank_pullback

include hDim hG hGC hGT hM hT hSC hC hAction

omit hDim hGT in
private theorem exists_flattened_radial_cotangent_representative
    (E F : FiniteBundle M)
    (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    let Z := CotangentTotalSpace (n := n) (M := M)
    let p := cotangentProjection (n := n) (M := M)
    let σE := ρE.pullback p (fun _ _ ↦ rfl)
    let σF := ρF.pullback p (fun _ _ ↦ rfl)
    let Triple := CompactSupportTriple ((p : Z → M) *ᵖ E.Fiber) ((p : Z → M) *ᵖ F.Fiber)
    ∀ (a : Triple) (_ha : a.IsEquivariant σE σF)
      (K : Set M) (_hK : IsCompact K) (_hKi : ∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K)
      (_hcontrol : ∀ z ∈ a.control, z.proj ∈ K)
      (ψ : C(M, ℝ)) (_hψzero : ∀ z ∈ a.control, ψ z.proj = 0)
      (_hψone : ∀ x ∉ K, ψ x = 1) (_hψinv : ∀ (g : G) (x : M), ψ (g • x) = ψ x),
      ∃ (τ : RelativeTriple E.Fiber F.Fiber Kᶜ) (b : Triple),
        b.IsEquivariant σE σF ∧ b.control = cotangentZeroSection '' K ∧
        (∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
          ∀ (hξ : (⟨x, ξ⟩ : Z) ∈ b.controlᶜ) (htξ : (⟨x, t • ξ⟩ : Z) ∈ b.controlᶜ),
            b.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ = b.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩) ∧
        (∀ (z : Z) (hz : z.proj ∉ K) (hbz : z ∈ b.controlᶜ),
          b.boundary.linearEquiv ⟨z, hbz⟩ = τ.linearEquiv ⟨z.proj, hz⟩) ∧
        ∃ (d : Triple), d.IsEquivariant σE σF ∧
          ∃ (H₀ : CompactSupportTriple.EquivariantHomotopy σE σF a d)
            (H₁ : CompactSupportTriple.EquivariantHomotopy σE σF d b),
            (∀ z ∈ H₀.control, z.proj ∈ K) ∧ (∀ z ∈ H₁.control, z.proj ∈ K) := by
  intro _ _ _ Z p _ _ _ a ha K hK hKi hcontrol ψ hψzero hψone hψinv
  let iC : C((a.controlᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let zK : C((Kᶜ : Set M), (a.controlᶜ : Set Z)) :=
    ⟨fun x ↦ ⟨⟨x.val, 0⟩, fun hz ↦ x.property (hcontrol _ hz)⟩,
      (continuous_cotangentZeroSection.comp continuous_subtype_val).subtype_mk _⟩
  let boundary := exists_iteratedPullback_boundary p iC zK a.boundary
  let τ := boundary.choose
  have hτ := boundary.choose_spec
  let flatten := exists_equivariant_cotangent_base_flattening IG E F ρE ρF a ha
    K hcontrol ψ hψzero hψone hψinv
  let d := flatten.choose
  have hd := flatten.choose_spec.1
  have hdcontrol := flatten.choose_spec.2.1
  have hdext := flatten.choose_spec.2.2.1
  let flatHomotopy := flatten.choose_spec.2.2.2
  have hdK (z : Z) (hz : z ∈ d.control) : z.proj ∈ K :=
    hcontrol z (hdcontrol ▸ hz)
  have hdτ (z : Z) (hz : z.proj ∉ K) (hzcontrol : z ∈ d.controlᶜ) :
      d.boundary.linearEquiv ⟨z, hzcontrol⟩ = τ.linearEquiv ⟨z.proj, hz⟩ :=
    LinearEquiv.ext fun v ↦ (DFunLike.congr_fun (hdext z.proj hz z.snd hzcontrol) v).trans
      (hτ ⟨z.proj, hz⟩ v).symm
  let radial := exists_equivariant_relative_radial_cotangent_representative IG E F ρE ρF d hd
    K hK hKi hdK τ hdτ
  let b := radial.choose
  have hb := radial.choose_spec
  let radialHomotopy := hb.2.2.2.2
  exact ⟨τ, b, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, d, hd,
    flatHomotopy.choose, radialHomotopy.choose,
    fun z hz ↦ hcontrol z (flatHomotopy.choose_spec ▸ hz), radialHomotopy.choose_spec⟩

-- Retain the actual nested pullbacks throughout contraction and class transport.
omit hDim in
/-- Relative homogeneous realization of a specified original equivariant support triple. -/
theorem exists_equivariant_relative_homogeneous_cotangent_representative :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (a : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (K : Set M) (_hK : IsCompact K)
      (_hKi : ∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K)
      (_hcontrol : ∀ z ∈ a.1.datum.control, z.proj ∈ K)
      (ψ : C(M, ℝ)) (_hψzero : ∀ z ∈ a.1.datum.control, ψ z.proj = 0)
      (_hψone : ∀ x ∉ K, ψ x = 1)
      (_hψinv : ∀ (g : G) (x : M), ψ (g • x) = ψ x),
      ∃ E F : FiniteBundle M,
        ∃ (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber),
          ∃ τ : RelativeTriple E.Fiber F.Fiber Kᶜ,
          ∃ b : CompactSupportTriple
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
            ∃ hb : b.IsEquivariant
              (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
              (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)),
              b.control = cotangentZeroSection '' K ∧
              (∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
                ∀ (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ)
                  (htξ : (⟨x, t • ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ),
                  b.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ =
                    b.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩) ∧
              (∀ (z : CotangentTotalSpace (n := n) (M := M)) (hz : z.proj ∉ K)
                (hbz : z ∈ b.controlᶜ),
                b.boundary.linearEquiv ⟨z, hbz⟩ = τ.linearEquiv ⟨z.proj, hz⟩) ∧
              (EquivariantSupportBundleTriple.ofBoundary
                (E.pullback cotangentProjection) (F.pullback cotangentProjection) b
                (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
                (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) hb).kZeroClass =
                  a.kZeroClass ∧
              ∃ (e : Iso a.1.source.Fiber
                  ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber))
                (f : Iso a.1.target.Fiber
                  ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber)),
                e.IsEquivariant a.2.sourceAction
                  (ρE.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
                f.IsEquivariant a.2.targetAction
                  (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
                ∃ d : CompactSupportTriple
                    ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
                    ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
                  d.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
                    (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
                  ∃ H₀ : CompactSupportTriple.EquivariantHomotopy
                      (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
                      (ρF.pullback cotangentProjection (fun _ _ ↦ rfl))
                      (a.1.datum.congr e f) d,
                  ∃ H₁ : CompactSupportTriple.EquivariantHomotopy
                      (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
                      (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) d b,
                    (∀ z ∈ H₀.control, z.proj ∈ K) ∧
                    (∀ z ∈ H₁.control, z.proj ∈ K) :=
  by
  classical
  intro _ _ _ a K hK hKi hcontrol ψ hψzero hψone hψinv
  let Z := CotangentTotalSpace (n := n) (M := M)
  let C := CotangentModel n
  let W := CotangentFiber (n := n) (M := M)
  let πV := cotangentProjection (n := n) (M := M)
  let z₀ : C(M, Z) := ⟨cotangentZeroSection, continuous_cotangentZeroSection⟩
  let : RealBundle.IsFiniteRank C W := RealBundle.isFiniteRank_of_vectorBundle C W
  let : SecondCountableTopology Z := RealBundle.secondCountableTopology_totalSpace C W
  let : ParacompactSpace Z := inferInstance
  have hz₀ (g : G) (x : M) : z₀ (g • x) = g • z₀ x := by
    rfl
  have hπ (g : G) (v : Z) : πV (g • v) = g • πV v := rfl
  have hzeroSectionIso := exists_equivariant_cotangent_zeroSection_iso (n := n) (G := G) (M := M) IG
  have hSource := hzeroSectionIso a.1.source a.2.sourceAction
  have hTarget := hzeroSectionIso a.1.target a.2.targetAction
  let e := hSource.choose
  let f := hTarget.choose
  have he := hSource.choose_spec
  have hf := hTarget.choose_spec
  let E := a.1.source.pullback z₀
  let F := a.1.target.pullback z₀
  let ρE := a.2.sourceAction.pullback z₀ hz₀
  let ρF := a.2.targetAction.pullback z₀ hz₀
  let σE := ρE.pullback πV hπ
  let σF := ρF.pullback πV hπ
  let a' := a.1.datum.congr e f
  let compared := a.exists_equivariant_congr (E.pullback πV) (F.pullback πV) σE σF e f he hf
  let ha' := compared.choose
  have hA := compared.choose_spec
  let representative := exists_flattened_radial_cotangent_representative IG E F ρE ρF a' ha'
    K hK hKi hcontrol ψ hψzero hψone hψinv
  let τ := representative.choose
  let b := representative.choose_spec.choose
  have hb := representative.choose_spec.choose_spec
  let deformation := hb.2.2.2.2
  let d := deformation.choose
  have hd := deformation.choose_spec.1
  let flatHomotopy := deformation.choose_spec.2
  let radialHomotopy := flatHomotopy.choose_spec
  refine ⟨E, F, ρE, ρF, τ, b, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, ?_, ?_⟩
  · exact (equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
      (E.pullback πV) (F.pullback πV) σE σF d b hd hb.1 ⟨radialHomotopy.choose⟩).symm.trans
        ((equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
          (E.pullback πV) (F.pullback πV) σE σF a' d ha' hd ⟨flatHomotopy.choose⟩).symm.trans hA)
  · exact ⟨e, f, he, hf, d, hd, flatHomotopy.choose, radialHomotopy.choose,
      radialHomotopy.choose_spec.1, radialHomotopy.choose_spec.2⟩

end AtiyahSinger
