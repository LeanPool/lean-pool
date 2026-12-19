/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentSmoothing
public import LeanPool.AtiyahSinger.Topology.EquivariantCommonRankPartition
public import LeanPool.AtiyahSinger.Topology.EquivariantCotangentClopen
public import LeanPool.AtiyahSinger.Topology.EquivariantCotangentRepresentative
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTransport
import LeanPool.AtiyahSinger.Geometry.InvariantOpenAction
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Piecewise smooth symbols representing original equivariant cotangent K classes

Public module ID: M0552.

Every original equivariant compact-support K class on a compact smooth
manifold's cotangent space is represented by one coherent family of smooth
degree-zero elliptic symbols on a finite invariant clopen base partition.
The local carriers are the actual cotangent spaces of the open submanifolds.
Each selected generator is exactly the elliptic triple of the selected
symbol, with its original pulled actions. Its class is the proper restriction
of the input class. The inverse of that same restriction equivalence recovers
the input from precisely these generators.

The construction first takes the original continuous pullback representative,
then uses the common rank strata of its two base bundles, and finally applies
smooth homogeneous replacement on each piece. Compactness makes the occupied
rank partition finite; neither connectedness nor invariant connected
components are assumed. Independent source and target ranks are retained,
including in dimension zero. This is a representative theorem, before any
analytic-index descent on the original equivariant K group.

Sources: SG III.13 Lemma 13.3 and the discussion before (13.7), pp.245--246,
give the ordinary homogeneous representative route; SG III.9 gives averaging;
SG Appendix A Remark A.1 gives ordinary smooth bundle classification.
Karoubi I.2.9 and II.1.26--1.29 give local rank and finite decomposition.
This equivariant assembly is a project supplement, not a separately numbered
theorem in those passages. It combines radial homogeneous replacement, smooth
equivariant bundle and boundary replacement, and invariant clopen decomposition.
The proof retains the same generators throughout.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace
open scoped Manifold ContDiff

private theorem exists_equivariantPullbackIso_of_eq
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [TopologicalSpace (TotalSpace Unit E)] (ρ : EquivariantStructure G E)
    (f p : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hp : ∀ (g : G) (x : X), p (g • x) = g • p x) (h : f = p) :
    ∃ e : Iso (f *ᵖ E) (p *ᵖ E), e.IsEquivariant (ρ.pullback f hf) (ρ.pullback p hp) := by
  subst p
  exact ⟨Iso.refl _, fun _ _ _ ↦ rfl⟩

private theorem exists_equivariantPullbackSquareIso
    {G X Y Z W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    {E : W → Type*} [∀ w, AddCommGroup (E w)] [∀ w, Module ℂ (E w)]
    [TopologicalSpace (TotalSpace Unit E)] (ρ : EquivariantStructure G E)
    (f : C(Y, W)) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (p : C(X, Y)) (hp : ∀ (g : G) (x : X), p (g • x) = g • p x)
    (j : C(Z, W)) (hj : ∀ (g : G) (z : Z), j (g • z) = g • j z)
    (q : C(X, Z)) (hq : ∀ (g : G) (x : X), q (g • x) = g • q x)
    (h : f.comp p = j.comp q) :
    ∃ e : Iso (p *ᵖ (f *ᵖ E)) (q *ᵖ (j *ᵖ E)),
      e.IsEquivariant ((ρ.pullback f hf).pullback p hp) ((ρ.pullback j hj).pullback q hq) := by
  let u := pullbackCompIso (E := E) f p
  let v := pullbackCompIso (E := E) j q
  have hu := ρ.pullbackCompIso_isEquivariant f hf p hp
  have hv := ρ.pullbackCompIso_isEquivariant j hj q hq
  let comparison := exists_equivariantPullbackIso_of_eq ρ (f.comp p) (j.comp q)
    (fun g x ↦ (congrArg f (hp g x)).trans (hf g (p x)))
    (fun g x ↦ (congrArg j (hq g x)).trans (hj g (q x))) h
  let w := comparison.choose
  have hw := comparison.choose_spec
  exact ⟨(u.trans w).trans v.symm, (hu.trans hw).trans hv.symm⟩


private theorem exists_equivariantSupport_of_pullbackSquare
    {G X Y Z W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    (p : C(Y, W)) (j : C(X, Y)) (ι : C(Z, W)) (q : C(X, Z))
    (hp : ∀ (g : G) (y : Y), p (g • y) = g • p y)
    (hj : ∀ (g : G) (x : X), j (g • x) = g • j x) (hproper : IsProperMap j)
    (hι : ∀ (g : G) (z : Z), ι (g • z) = g • ι z)
    (hq : ∀ (g : G) (x : X), q (g • x) = g • q x) (hsquare : p.comp j = ι.comp q)
    (E F : FiniteBundle W) (ρE : EquivariantStructure G E.Fiber)
    (ρF : EquivariantStructure G F.Fiber)
    (a : CompactSupportTriple (p *ᵖ E.Fiber) (p *ᵖ F.Fiber))
    (ha : a.IsEquivariant (ρE.pullback p hp) (ρF.pullback p hp)) :
    let σE := (ρE.pullback ι hι).pullback q hq
    let σF := (ρF.pullback ι hι).pullback q hq
    let original :=
      EquivariantSupportBundleTriple.ofBoundary (E.pullback p) (F.pullback p) a
        (ρE.pullback p hp) (ρF.pullback p hp) ha
    ∃ c : CompactSupportTriple (q *ᵖ (ι *ᵖ E.Fiber)) (q *ᵖ (ι *ᵖ F.Fiber)),
      c.control = j ⁻¹' a.control ∧
      ∃ hc : c.IsEquivariant σE σF,
        (EquivariantSupportBundleTriple.ofBoundary
          ((E.pullback ι).pullback q) ((F.pullback ι).pullback q) c σE σF hc).kZeroClass =
            (original.pullback j hj hproper).kZeroClass := by
  intro σE σF original
  let pulled := original.pullback j hj hproper
  let source := exists_equivariantPullbackSquareIso ρE p hp j hj ι hι q hq hsquare
  let target := exists_equivariantPullbackSquareIso ρF p hp j hj ι hι q hq hsquare
  let e := source.choose
  let f := target.choose
  have he := source.choose_spec
  have hf := target.choose_spec
  refine ⟨pulled.1.datum.congr e f, rfl, ?_⟩
  exact exists_equivariantSupportTransport pulled
    ((E.pullback ι).pullback q) ((F.pullback ι).pullback q) σE σF e f he hf


variable {VG : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [hDim : FiniteDimensional ℝ VG]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace VG G] [hLie : LieGroup 𝓘(ℝ, VG) ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] isFiniteRank_pullback t2Space_cotangent
  locallyCompactSpace_cotangent

/-- A support triple given by a smooth equivariant homogeneous elliptic symbol. -/
def EquivariantSupportBundleTriple.IsHomogeneousSymbolRepresentative
    (b : let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M))) : Prop :=
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let p := cotangentProjection (n := n) (M := M)
  ∃ E F : SmoothFiniteComplexBundle (n := n) M,
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∃ (σE : EquivariantStructure G E.Fiber) (σF : EquivariantStructure G F.Fiber),
      σE.IsSmooth (n := n) (r := E.rank) 𝓘(ℝ, VG) ∧
      σF.IsSmooth (n := n) (r := F.rank) 𝓘(ℝ, VG) ∧
      ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
          E.Fiber F.Fiber 0,
        ∃ hi : IsEllipticGlobalSymbol E.Fiber F.Fiber s.val,
          (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
            equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σE σF g s.val x ξ = s.val x ξ) ∧
          let σEp := σE.pullback p (fun _ _ ↦ rfl)
          let σFp := σF.pullback p (fun _ _ ↦ rfl)
          let datum := ellipticSymbolTriple s.val s.property.1.continuous hi
          ∃ hb : datum.IsEquivariant σEp σFp,
            b = EquivariantSupportBundleTriple.ofBoundary
              (FiniteBundle.ofFamily (p *ᵖ E.Fiber)) (FiniteBundle.ofFamily (p *ᵖ F.Fiber))
              datum σEp σFp hb

include hDim hLie hGC hGT hM hT hSC hC hAction

private theorem exists_equivariant_smooth_symbol_triple
    (E₀ F₀ : FiniteBundle M) (r q : ℕ)
    (hSourceRank : ∀ x : M, Module.finrank ℂ (E₀.Fiber x) = r)
    (hTargetRank : ∀ x : M, Module.finrank ℂ (F₀.Fiber x) = q)
    (ρE : EquivariantStructure G E₀.Fiber) (ρF : EquivariantStructure G F₀.Fiber) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let p := cotangentProjection (n := n) (M := M)
    let τE := ρE.pullback p (fun _ _ ↦ rfl)
    let τF := ρF.pullback p (fun _ _ ↦ rfl)
    ∀ (a : CompactSupportTriple (p *ᵖ E₀.Fiber) (p *ᵖ F₀.Fiber))
      (_hControl : a.control = cotangentZeroSet) (ha : a.IsEquivariant τE τF),
      ∃ b : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)),
        EquivariantSupportBundleTriple.IsHomogeneousSymbolRepresentative (VG := VG) b ∧
        (EquivariantSupportBundleTriple.ofBoundary (E₀.pullback p) (F₀.pullback p)
          a τE τF ha).kZeroClass = b.kZeroClass := by
  intro _ _ _ p _ _ a hControl ha
  obtain ⟨E, F, _, _, σE, σF, hσE, hσF, _, _, _, _, _, s, hi, hs, hb, _, hclass⟩ :=
    a.exists_equivariant_smooth_cotangent_replacement (VG := VG)
      E₀ F₀ r q hSourceRank hTargetRank ρE ρF hControl ha
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let b := EquivariantSupportBundleTriple.ofBoundary
    (FiniteBundle.ofFamily (p *ᵖ E.Fiber)) (FiniteBundle.ofFamily (p *ᵖ F.Fiber))
    (ellipticSymbolTriple s.val s.property.1.continuous hi)
    (σE.pullback p (fun _ _ ↦ rfl)) (σF.pullback p (fun _ _ ↦ rfl)) hb
  refine ⟨b, ?_, hclass⟩
  exact ⟨E, F, σE, σF, hσE, hσF, s, hi, hs, hb, rfl⟩


omit hC in
private theorem exists_equivariant_smooth_symbol_triple_on_open
    (U : Opens M) [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [CompactSpace U]
    (heq : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hclosed : IsClosed (U : Set M)) (E₀ F₀ : FiniteBundle M) (r q : ℕ)
    (hSourceRank : ∀ x : U, Module.finrank ℂ (E₀.Fiber x.val) = r)
    (hTargetRank : ∀ x : U, Module.finrank ℂ (F₀.Fiber x.val) = q)
    (ρE : EquivariantStructure G E₀.Fiber) (ρF : EquivariantStructure G F₀.Fiber) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    let pM := cotangentProjection (n := n) (M := M)
    let j : C(CotangentTotalSpace (n := n) (M := U), CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
    ∀ (a : CompactSupportTriple (pM *ᵖ E₀.Fiber) (pM *ᵖ F₀.Fiber))
      (ha : a.IsEquivariant (ρE.pullback pM (fun _ _ ↦ rfl)) (ρF.pullback pM (fun _ _ ↦ rfl)))
      (_hControl : a.control = cotangentZeroSet),
      let original := EquivariantSupportBundleTriple.ofBoundary (E₀.pullback pM) (F₀.pullback pM) a
        (ρE.pullback pM (fun _ _ ↦ rfl)) (ρF.pullback pM (fun _ _ ↦ rfl)) ha
      ∃ b : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := U)),
        EquivariantSupportBundleTriple.IsHomogeneousSymbolRepresentative (VG := VG) b ∧
        (original.pullback j (cotangentOpenInclusion_smul 𝓘(ℝ, VG) U heq)
          (isProperMap_cotangentOpenInclusion U hclosed)).kZeroClass = b.kZeroClass := by
  intro _ _ _ _ pM j a ha hControl _
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let p := cotangentProjection (n := n) (M := U)
  have hj := cotangentOpenInclusion_smul (n := n) 𝓘(ℝ, VG) U heq
  have hjproper := isProperMap_cotangentOpenInclusion (n := n) U hclosed
  let comparison := exists_equivariantSupport_of_pullbackSquare
    pM j ι p (fun _ _ ↦ rfl) hj hjproper heq (fun _ _ ↦ rfl) rfl E₀ F₀ ρE ρF a ha
  let c := comparison.choose
  have hc := comparison.choose_spec.2.choose
  have hcClass := comparison.choose_spec.2.choose_spec
  have hcControl : c.control = cotangentZeroSet :=
    comparison.choose_spec.1.trans (congrArg (j ⁻¹' ·) hControl)
  let replacement := exists_equivariant_smooth_symbol_triple (VG := VG)
    (E₀.pullback ι) (F₀.pullback ι) r q hSourceRank hTargetRank
    (ρE.pullback ι heq) (ρF.pullback ι heq) c hcControl hc
  exact ⟨replacement.choose, replacement.choose_spec.1,
    hcClass.symm.trans replacement.choose_spec.2⟩

/-- The coherent family of piecewise representatives of an original cotangent class. -/
def HasPiecewiseEquivariantHomogeneousSymbol
    (z : let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
        ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
      EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M))) : Prop :=
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∃ (k : ℕ) (U : Fin k → Opens M),
      (∀ i, (U i : Set M).Nonempty) ∧
      ∃ (hclosed : ∀ i, IsClosed (U i : Set M))
        (hdisjoint : Pairwise (fun i j ↦ Disjoint (U i : Set M) (U j : Set M)))
        (hcover : (⋃ i, (U i : Set M)) = Set.univ)
        (actions : ∀ i, MulAction G (U i)),
        let := actions
        ∃ continuousActions : ∀ i, ContinuousSMul G (U i),
          let := continuousActions
          ∃ smoothActions : ∀ i,
            ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (U i),
            let := smoothActions
            ∃ heq : ∀ (i : Fin k) (g : G) (x : U i),
              ((g • x : U i) : M) = g • (x : M),
              ∃ compactPieces : ∀ i, CompactSpace (U i),
                let := compactPieces
                let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
                  fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
                let : ∀ i, ContMDiffSMul 𝓘(ℝ, VG)
                    (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
                    (CotangentTotalSpace (n := n) (M := U i)) :=
                  fun i ↦ contMDiffSMul_smoothCotangent
                    (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
                let : ∀ i, ContinuousSMul G
                    (CotangentTotalSpace (n := n) (M := U i)) :=
                  fun i ↦ continuousSMul_smoothCotangent
                    (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
                ∃ b : ∀ i, EquivariantSupportBundleTriple G
                    (CotangentTotalSpace (n := n) (M := U i)),
                  (∀ i, EquivariantSupportBundleTriple.IsHomogeneousSymbolRepresentative
                    (VG := VG) (b i)) ∧
                  (∀ i, equivariantCotangentClopenRestrict
                    (n := n) (G := G) 𝓘(ℝ, VG) U hclosed heq z i = (b i).kZeroClass) ∧
                  z = (equivariantCotangentClopenEquiv
                    (n := n) (G := G) 𝓘(ℝ, VG) U hclosed heq hdisjoint hcover).symm
                      (fun i ↦ (b i).kZeroClass)

omit hDim hGC hGT hT hSC hC in
private theorem HasPiecewiseEquivariantHomogeneousSymbol.of_restrictions
    {k : ℕ} (U : Fin k → Opens M) (hne : ∀ i, (U i : Set M).Nonempty)
    (hclosed : ∀ i, IsClosed (U i : Set M))
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (U i : Set M) (U j : Set M)))
    (hcover : (⋃ i, (U i : Set M)) = Set.univ)
    [actions : ∀ i, MulAction G (U i)] [continuousActions : ∀ i, ContinuousSMul G (U i)]
    [smoothActions : ∀ i, ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (U i)]
    (heq : ∀ (i : Fin k) (g : G) (x : U i), ((g • x : U i) : M) = g • (x : M))
    (compactPieces : ∀ i, CompactSpace (U i)) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
    let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ continuousSMul_smoothCotangent (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
    let := compactPieces
    ∀ (z : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)))
      (b : ∀ i, EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := U i))),
      (∀ i, EquivariantSupportBundleTriple.IsHomogeneousSymbolRepresentative (VG := VG) (b i)) →
      (∀ i, equivariantCotangentClopenRestrict (n := n) (G := G) 𝓘(ℝ, VG)
        U hclosed heq z i = (b i).kZeroClass) →
      HasPiecewiseEquivariantHomogeneousSymbol (VG := VG) z := by
  intro _ _ _ _ _ _ z b hb hrestrict
  let Φ := equivariantCotangentClopenEquiv
    (n := n) (G := G) 𝓘(ℝ, VG) U hclosed heq hdisjoint hcover
  have hclass := (Φ.symm_apply_apply z).symm.trans (congrArg Φ.symm (funext hrestrict))
  unfold HasPiecewiseEquivariantHomogeneousSymbol
  exact ⟨k, U, hne, hclosed, hdisjoint, hcover, actions, continuousActions,
    smoothActions, heq, compactPieces, b, hb, hrestrict, hclass⟩

private theorem exists_piecewise_equivariant_homogeneous_symbol_on_rank_partition
    (E₀ F₀ : FiniteBundle M) (ρE : EquivariantStructure G E₀.Fiber)
    (ρF : EquivariantStructure G F₀.Fiber)
    {k : ℕ} (U : Fin k → Opens M) (r q : Fin k → ℕ)
    (hU : ∀ i, U i = rankStratum E₀.Fiber (r i) ⊓ rankStratum F₀.Fiber (q i))
    (hne : ∀ i, (U i : Set M).Nonempty)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (U i : Set M) (U j : Set M)))
    (hcover : (⋃ i, (U i : Set M)) = Set.univ)
    (hclosed : ∀ i, IsClosed (U i : Set M))
    (hinv : ∀ i (g : G) (x : M), g • x ∈ U i ↔ x ∈ U i) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (z : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)))
      (a : CompactSupportTriple ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E₀.Fiber)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F₀.Fiber))
      (ha : a.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)))
      (_hControl : a.control = cotangentZeroSet)
      (_hclass : (EquivariantSupportBundleTriple.ofBoundary
        (E₀.pullback cotangentProjection) (F₀.pullback cotangentProjection) a
        (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ha).kZeroClass = z),
      HasPiecewiseEquivariantHomogeneousSymbol (VG := VG) z := by
  classical
  intro _ _ _ z a ha hControl hclass
  let actions : ∀ i, MulAction G (U i) := fun i ↦ invariantOpenMulAction (U i) (hinv i)
  let := actions
  let continuousActions : ∀ i, ContinuousSMul G (U i) :=
    fun i ↦ continuousSMul_invariantOpen (U i) (hinv i)
  let := continuousActions
  have smoothActions : ∀ i,
      ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (U i) :=
    fun i ↦ contMDiffSMul_invariantOpen 𝓘(ℝ, VG) (U i) (hinv i)
  let := smoothActions
  have heq (i : Fin k) (g : G) (x : U i) : ((g • x : U i) : M) = g • (x : M) := rfl
  let compactPieces : ∀ i, CompactSpace (U i) := fun i ↦
    isCompact_iff_compactSpace.mp (hclosed i).isCompact
  let := compactPieces
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
  let : ∀ i, ContMDiffSMul 𝓘(ℝ, VG)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ continuousSMul_smoothCotangent (n := n) (G := G) (M := U i) 𝓘(ℝ, VG)
  let a₀ := EquivariantSupportBundleTriple.ofBoundary
    (E₀.pullback (cotangentProjection (n := n) (M := M)))
    (F₀.pullback (cotangentProjection (n := n) (M := M))) a
    (ρE.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))
    (ρF.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl)) ha
  have hRanks (i : Fin k) (x : U i) :
      (x : M) ∈ rankStratum E₀.Fiber (r i) ⊓ rankStratum F₀.Fiber (q i) :=
    Eq.mp (congrArg (fun V : Opens M ↦ (x : M) ∈ (V : Set M)) (hU i)) x.property
  -- Smooth each original restricted pair, selecting the resulting elliptic triple only once.
  let replacement (i : Fin k) := exists_equivariant_smooth_symbol_triple_on_open (VG := VG)
    (U i) (heq i) (hclosed i) E₀ F₀ (r i) (q i)
    (fun x ↦ (hRanks i x).1) (fun x ↦ (hRanks i x).2) ρE ρF a ha hControl
  let b (i : Fin k) := (replacement i).choose
  let restrictClass := equivariantCotangentClopenRestrict
    (n := n) (G := G) 𝓘(ℝ, VG) U hclosed heq
  have hrestrict (i : Fin k) : restrictClass z i = (b i).kZeroClass := by
    refine (congrArg (fun w ↦ restrictClass w i) hclass.symm).trans ?_
    change equivariantSupportTripleKZeroPullback _ _ _ a₀.kZeroClass = (b i).kZeroClass
    exact (equivariantSupportTripleKZeroPullback_apply _ _ _ a₀).trans
      (replacement i).choose_spec.2
  exact HasPiecewiseEquivariantHomogeneousSymbol.of_restrictions U hne hclosed hdisjoint hcover
    heq compactPieces z b (fun i ↦ (replacement i).choose_spec.1) hrestrict

private theorem exists_piecewise_equivariant_homogeneous_symbol_of_generator
    (E₀ F₀ : FiniteBundle M) (ρE : EquivariantStructure G E₀.Fiber)
    (ρF : EquivariantStructure G F₀.Fiber) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (z : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)))
      (a : CompactSupportTriple ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E₀.Fiber)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F₀.Fiber))
      (ha : a.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)))
      (_hControl : a.control = cotangentZeroSet)
      (_hclass : (EquivariantSupportBundleTriple.ofBoundary
        (E₀.pullback cotangentProjection) (F₀.pullback cotangentProjection) a
        (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ha).kZeroClass = z),
      HasPiecewiseEquivariantHomogeneousSymbol (VG := VG) z := by
  classical
  intro _ _ _ z a ha hControl hclass
  let partition := ρE.exists_common_rank_partition ρF
  let k := partition.choose
  let sets := partition.choose_spec
  let U := sets.choose
  let sourceRanks := sets.choose_spec
  let r := sourceRanks.choose
  let targetRanks := sourceRanks.choose_spec
  let q := targetRanks.choose
  have hU := targetRanks.choose_spec.1
  have hne := targetRanks.choose_spec.2.1
  have hdisjoint := targetRanks.choose_spec.2.2.1
  have hcover := targetRanks.choose_spec.2.2.2.1
  have hclosed := targetRanks.choose_spec.2.2.2.2.1
  have hinv := targetRanks.choose_spec.2.2.2.2.2
  exact exists_piecewise_equivariant_homogeneous_symbol_on_rank_partition
    E₀ F₀ ρE ρF U r q hU hne hdisjoint hcover hclosed hinv z a ha hControl hclass

/-- Every original equivariant cotangent K class has coherent piecewise smooth symbols. -/
theorem exists_piecewise_equivariant_homogeneous_symbol :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ z : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)),
      HasPiecewiseEquivariantHomogeneousSymbol (VG := VG) z := by
  intro _ _ _ z
  obtain ⟨E₀, F₀, ρE, ρF, a, ha, hControl, _, hclass⟩ :=
    exists_equivariant_homogeneous_cotangent_representative
      (n := n) (G := G) (M := M) 𝓘(ℝ, VG) z
  exact exists_piecewise_equivariant_homogeneous_symbol_of_generator
    E₀ F₀ ρE ρF z a ha hControl hclass

end AtiyahSinger
