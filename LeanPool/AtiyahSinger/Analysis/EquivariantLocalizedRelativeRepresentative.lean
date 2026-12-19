/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantControlledRelativeSymbol
public import LeanPool.AtiyahSinger.Geometry.EquivariantSmoothRelativeStabilization
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenStabilization
public import LeanPool.AtiyahSinger.Topology.EquivariantRelativeCotangentRepresentative

/-!
# A smooth relative representative retaining the common-open class

Public module ID: M0536.

The actual zero-section bundle comparisons, two controlled radial homotopies,
the same finite-representation stabilization and controlled smoothing are
composed on the common open source. Every homotopy control stays in the
specified compact window. The resulting source carries the original finite
representation through its literal native Euclidean bundle.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Topology
open scoped Manifold ContDiff


variable {VG : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [FiniteDimensional ℝ VG]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace VG G] [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

attribute [local instance] isFiniteRank_pullback t2Space_cotangent
  locallyCompactSpace_cotangent sumTopology isFiniteRank_sum trivialTopology isFiniteRank_trivial

private theorem equivariant_congr_triple
    {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {E F E' F' : Y → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)] [TopologicalSpace (TotalSpace Unit F)]
    [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)] [TopologicalSpace (TotalSpace Unit E')]
    [∀ z, AddCommGroup (F' z)] [∀ z, Module ℂ (F' z)] [TopologicalSpace (TotalSpace Unit F')]
    (a : CompactSupportTriple E F)
    (σE : EquivariantStructure G E) (σF : EquivariantStructure G F)
    (σE' : EquivariantStructure G E') (σF' : EquivariantStructure G F')
    (ha : a.IsEquivariant σE σF) (e : Iso E E') (j : Iso F F')
    (he : e.IsEquivariant σE σE') (hj : j.IsEquivariant σF σF') :
    (a.congr e j).IsEquivariant σE' σF' := by
  refine ⟨ha.invariant_control, ?_⟩
  intro g z v
  let gz : (a.controlᶜ : Set Y) :=
    ⟨g • z.val, fun hz ↦ z.property ((ha.invariant_control g z.val).mp hz)⟩
  have heinv : (e.linearEquiv (g • z.val)).symm (σE'.linearMap g z.val v) =
      σE.linearMap g z.val ((e.linearEquiv z.val).symm v) := by
    apply (e.linearEquiv (g • z.val)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (he g z.val ((e.linearEquiv z.val).symm v) |>.trans
      (congrArg (σE'.linearMap g z.val) ((e.linearEquiv z.val).apply_symm_apply v))).symm
  change j.linearEquiv (g • z.val)
      (a.boundary.linearEquiv gz
        ((e.linearEquiv (g • z.val)).symm (σE'.linearMap g z.val v))) =
    σF'.linearMap g z.val
      (j.linearEquiv z.val (a.boundary.linearEquiv ⟨z.val, z.property⟩
        ((e.linearEquiv z.val).symm v)))
  rw [heinv]
  have hvalue := ha.boundary_intertwines g (⟨z.val, z.property⟩ : (a.controlᶜ : Set Y))
    ((e.linearEquiv z.val).symm v)
  exact (congrArg (j.linearEquiv (g • z.val)) hvalue).trans (hj g z.val _)

private theorem openRestrict_class_eq_of_congr
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X]
    [TopologicalSpace Y]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    (A : EquivariantSupportBundleTriple G Y) (E F : FiniteBundle Y)
    (σE : EquivariantStructure G E.Fiber) (σF : EquivariantStructure G F.Fiber)
    (e : Iso A.1.source.Fiber E.Fiber) (j : Iso A.1.target.Fiber F.Fiber)
    (he : e.IsEquivariant A.2.sourceAction σE) (hj : j.IsEquivariant A.2.targetAction σF)
    (ha : (A.1.datum.congr e j).IsEquivariant σE σF)
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (hfg : ∀ g x, f (g • x) = g • f x)
    (hRange : A.1.datum.control ⊆ Set.range f) :
    (A.openRestrict f hf hfg hRange).kZeroClass =
      ((EquivariantSupportBundleTriple.ofBoundary E F (A.1.datum.congr e j) σE σF ha).openRestrict
        f hf hfg hRange).kZeroClass := by
  let B := EquivariantSupportBundleTriple.ofBoundary E F (A.1.datum.congr e j) σE σF ha
  apply EquivariantSupportBundleTriple.kZeroClass_openRestrict_eq_of_boundary A B
    f hf hfg A.1.datum.control A.1.datum.isCompact_control
    A.2.isEquivariant.invariant_control (Set.Subset.refl _) (Set.Subset.refl _)
    hRange e j he hj
  intro z hz v
  change j.linearEquiv z (A.1.datum.boundary.linearEquiv ⟨z, hz⟩ v) =
    j.linearEquiv z (A.1.datum.boundary.linearEquiv ⟨z, hz⟩
      ((e.linearEquiv z).symm (e.linearEquiv z v)))
  rw [LinearEquiv.symm_apply_apply]

private theorem openRestrict_class_eq_of_transported_homotopies
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    (A : EquivariantSupportBundleTriple G Y) (E F : FiniteBundle Y)
    (σE : EquivariantStructure G E.Fiber) (σF : EquivariantStructure G F.Fiber)
    (e : Iso A.1.source.Fiber E.Fiber) (j : Iso A.1.target.Fiber F.Fiber)
    (he : e.IsEquivariant A.2.sourceAction σE) (hj : j.IsEquivariant A.2.targetAction σF)
    (d a : CompactSupportTriple E.Fiber F.Fiber)
    (hd : d.IsEquivariant σE σF) (ha : a.IsEquivariant σE σF)
    (H₀ : CompactSupportTriple.EquivariantHomotopy σE σF (A.1.datum.congr e j) d)
    (H₁ : CompactSupportTriple.EquivariantHomotopy σE σF d a)
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (hfg : ∀ g x, f (g • x) = g • f x)
    (hRange : A.1.datum.control ⊆ Set.range f)
    (hH₀range : H₀.control ⊆ Set.range f) (hH₁range : H₁.control ⊆ Set.range f) :
    ((EquivariantSupportBundleTriple.ofBoundary E F a σE σF ha).openRestrict
      f hf hfg (H₁.right_control.trans hH₁range)).kZeroClass =
      (A.openRestrict f hf hfg hRange).kZeroClass := by
  have hcongr := equivariant_congr_triple A.1.datum A.2.sourceAction A.2.targetAction
    σE σF A.2.isEquivariant e j he hj
  have hflat := openRestrict_class_eq_of_congr A E F σE σF e j he hj hcongr f hf hfg hRange
  have hclass₀ := H₀.kZeroClass_openRestrict_eq E F σE σF (A.1.datum.congr e j) d
    hcongr hd f hf hfg hH₀range
  have hclass₁ := H₁.kZeroClass_openRestrict_eq E F σE σF d a hd ha f hf hfg hH₁range
  exact hclass₁.symm.trans (hclass₀.symm.trans hflat.symm)

private def HasLocalizedNativeRelativeRepresentative
    (K₀ : Set M) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (φ : C(X, CotangentTotalSpace (n := n) (M := M))) (_hφ : IsOpenEmbedding φ)
      (_hφg : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
      (_hArange : A.1.datum.control ⊆ Set.range φ), Prop := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro A φ hφ hφg hArange
  exact ∃ (ρ : FiniteContinuousRepresentation G)
        (hT : IsSmoothComplexBundle (n := n) (r := ρ.dimension)
          (Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension)))),
        letI := hT
        let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
        letI := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
        letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
        ∃ σT : EquivariantStructure G T,
          σT.IsSmooth (n := n) (r := ρ.dimension) 𝓘(ℝ, VG) ∧
          (∀ (g : G) (x : M) (v : T x), σT.linearMap g x v =
            (EuclideanSpace.equiv (Fin ρ.dimension) ℂ).symm
              (ρ.representation g ((EuclideanSpace.equiv (Fin ρ.dimension) ℂ) v))) ∧
          ∃ F : SmoothFiniteComplexBundle (n := n) M, F.rank = ρ.dimension ∧
            letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
            letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
            ∃ σF : EquivariantStructure G F.Fiber,
              σF.IsSmooth (n := n) (r := F.rank) 𝓘(ℝ, VG) ∧
              ∃ b : CompactSupportTriple
                  ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ T)
                  ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
                b.control = cotangentZeroSection '' K₀ ∧
                ∃ hb : b.IsEquivariant
                    (σT.pullback cotangentProjection (fun _ _ ↦ rfl))
                    (σF.pullback cotangentProjection (fun _ _ ↦ rfl)),
                  ∃ hbrange : b.control ⊆ Set.range φ,
                    ((EquivariantSupportBundleTriple.ofBoundary
                      ((FiniteBundle.ofFamily T).pullback cotangentProjection)
                      ((FiniteBundle.ofFamily F.Fiber).pullback cotangentProjection) b
                      (σT.pullback cotangentProjection (fun _ _ ↦ rfl))
                      (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) hb).openRestrict
                      φ hφ hφg hbrange).kZeroClass =
                        (A.openRestrict φ hφ hφg hArange).kZeroClass

omit [SecondCountableTopology M] [LocallyCompactSpace X] [T2Space X] in
private theorem exists_localizedNativeRelativeRepresentative_of_flat
    (hn : 0 < n) (K₀ : Set M) (E F : FiniteBundle M)
    (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    let p : C(CotangentTotalSpace (n := n) (M := M), M) := cotangentProjection
    let τE := ρE.pullback p (fun _ _ ↦ rfl)
    let τF := ρF.pullback p (fun _ _ ↦ rfl)
    ∀ (a₀ : CompactSupportTriple (p *ᵖ E.Fiber) (p *ᵖ F.Fiber))
      (_ha₀control : a₀.control = cotangentZeroSection '' K₀)
      (ha₀ : a₀.IsEquivariant τE τF)
      (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (φ : C(X, CotangentTotalSpace (n := n) (M := M))) (hφ : IsOpenEmbedding φ)
      (hφg : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
      (hArange : A.1.datum.control ⊆ Set.range φ)
      (ha₀range : a₀.control ⊆ Set.range φ),
      ((EquivariantSupportBundleTriple.ofBoundary (E.pullback p) (F.pullback p)
        a₀ τE τF ha₀).openRestrict φ hφ hφg ha₀range).kZeroClass =
        (A.openRestrict φ hφ hφg hArange).kZeroClass →
      HasLocalizedNativeRelativeRepresentative (n := n) (VG := VG) (G := G)
        K₀ A φ hφ hφg hArange := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro p τE τF a₀ ha₀control ha₀ A φ hφ hφg hArange ha₀range hflatClass
  delta HasLocalizedNativeRelativeRepresentative
  -- One actual complement and finite representation produce the native smooth bundles.
  have stabilization := exists_smooth_relative_equivariant_cotangent_stabilization
    hn E F ρE ρF K₀ a₀ ha₀control ha₀
  obtain ⟨C, σC, ρ, hT, σT, hσT, hσTvalue, F', hF', σF, hσF,
    eT, eF, heT, heF, a₁, ha₁, ha₁control, ha₁boundary, _⟩ := stabilization
  let := hT
  let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
  let := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let τT := σT.pullback p (fun _ _ ↦ rfl)
  let τF' := σF.pullback p (fun _ _ ↦ rfl)
  let A₀ := EquivariantSupportBundleTriple.ofBoundary (E.pullback p) (F.pullback p)
    a₀ τE τF ha₀
  let A₁ := EquivariantSupportBundleTriple.ofBoundary
    ((FiniteBundle.ofFamily T).pullback p) ((FiniteBundle.ofFamily F'.Fiber).pullback p)
    a₁ τT τF' ha₁
  let eT' := (sumPullbackIso p E C).symm.trans (eT.pullback p)
  let eF' := (sumPullbackIso p F C).symm.trans (eF.pullback p)
  have heT' : eT'.IsEquivariant (τE.sum (σC.pullback p (fun _ _ ↦ rfl))) τT := by
    intro g z v
    exact heT g z.proj v
  have heF' : eF'.IsEquivariant (τF.sum (σC.pullback p (fun _ _ ↦ rfl))) τF' := by
    intro g z v
    exact heF g z.proj v
  have hstab := EquivariantSupportBundleTriple.kZeroClass_openRestrict_eq_of_stabilization
    A₀ A₁ (C.pullback p) (σC.pullback p (fun _ _ ↦ rfl)) eT' eF' heT' heF'
    ha₁control (fun z h₀ h₁ v ↦ ha₁boundary z h₀ h₁ v) φ hφ hφg ha₀range
  refine ⟨ρ, hT, σT, hσT, hσTvalue, F', hF', σF, hσF, a₁,
    ha₁control.trans ha₀control, ha₁, ha₁control ▸ ha₀range, ?_⟩
  exact hstab.trans hflatClass

private theorem exists_localizedNativeRelativeRepresentative
    (hn : 0 < n) (K₀ : Set M) (hK₀ : IsCompact K₀)
    (hK₀i : ∀ (g : G) (x : M), g • x ∈ K₀ ↔ x ∈ K₀) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (φ : C(X, CotangentTotalSpace (n := n) (M := M))) (hφ : IsOpenEmbedding φ)
      (hφg : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
      (hArange : A.1.datum.control ⊆ Set.range φ)
      (_hA₀ : ∀ z ∈ A.1.datum.control, z.proj ∈ K₀)
      (_hK₀range : ∀ z : CotangentTotalSpace (n := n) (M := M),
        z.proj ∈ K₀ → z ∈ Set.range φ)
      (ψ : C(M, ℝ)) (_hψzero : ∀ z ∈ A.1.datum.control, ψ z.proj = 0)
      (_hψone : ∀ x ∉ K₀, ψ x = 1)
      (_hψinv : ∀ (g : G) (x : M), ψ (g • x) = ψ x),
      HasLocalizedNativeRelativeRepresentative (n := n) (VG := VG) (G := G)
        K₀ A φ hφ hφg hArange := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro A φ hφ hφg hArange hA₀ hK₀range ψ hψzero hψone hψinv
  let Y := CotangentTotalSpace (n := n) (M := M)
  let p : C(Y, M) := cotangentProjection
  -- The actual original bundle contraction and radial deformations retain both cylinders.
  have relativeData := exists_equivariant_relative_homogeneous_cotangent_representative 𝓘(ℝ, VG) A
    K₀ hK₀ hK₀i hA₀ ψ hψzero hψone hψinv
  obtain ⟨E, F, ρE, ρF, _, a₀, ha₀, ha₀control, _, _, _, transport⟩ := relativeData
  obtain ⟨e, j, he, hj, d, hd, H₀, H₁, hH₀, hH₁⟩ := transport
  let τE := ρE.pullback p (fun _ _ ↦ rfl)
  let τF := ρF.pullback p (fun _ _ ↦ rfl)
  have hH₀range : H₀.control ⊆ Set.range φ := fun z hz ↦ hK₀range z (hH₀ z hz)
  have hH₁range : H₁.control ⊆ Set.range φ := fun z hz ↦ hK₀range z (hH₁ z hz)
  have hflatClass := openRestrict_class_eq_of_transported_homotopies
    A (E.pullback p) (F.pullback p) τE τF e j he hj d a₀ hd ha₀ H₀ H₁
      φ hφ hφg hArange hH₀range hH₁range
  exact exists_localizedNativeRelativeRepresentative_of_flat hn K₀ E F ρE ρF
    a₀ ha₀control ha₀ A φ hφ hφg hArange (H₁.right_control.trans hH₁range) hflatClass

/-- A smooth relative symbol and its original supported class on the specified open image. -/
def HasLocalizedRelativeSymbol (K₂ : Set M) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (φ : C(X, CotangentTotalSpace (n := n) (M := M))) (_hφ : IsOpenEmbedding φ)
      (_hφg : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
      (_hArange : A.1.datum.control ⊆ Set.range φ), Prop := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro A φ hφ hφg hArange
  exact ∃ (ρ : FiniteContinuousRepresentation G)
        (hT : IsSmoothComplexBundle (n := n) (r := ρ.dimension)
          (Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension)))),
        letI := hT
        let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
        letI := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
        letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
        ∃ σT : EquivariantStructure G T,
          σT.IsSmooth (n := n) (r := ρ.dimension) 𝓘(ℝ, VG) ∧
          (∀ (g : G) (x : M) (v : T x), σT.linearMap g x v =
            (EuclideanSpace.equiv (Fin ρ.dimension) ℂ).symm
              (ρ.representation g ((EuclideanSpace.equiv (Fin ρ.dimension) ℂ) v))) ∧
          ∃ F : SmoothFiniteComplexBundle (n := n) M, F.rank = ρ.dimension ∧
            letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
            letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
            ∃ σF : EquivariantStructure G F.Fiber,
              σF.IsSmooth (n := n) (r := F.rank) 𝓘(ℝ, VG) ∧
              ∃ c : Hom T F.Fiber,
                IsSmoothBundleMap (n := n) (r := ρ.dimension) (q := F.rank) c.linearMap ∧
                c.IsEquivariant σT σF ∧
                (∀ x ∉ K₂, Function.Bijective (c.linearMap x)) ∧
                ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := ρ.dimension) (q := F.rank)
                    T F.Fiber 0,
                  IsEllipticGlobalSymbol T F.Fiber s.val ∧
                  (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
                    equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σT σF g s.val x ξ = s.val x ξ) ∧
                  (∀ x ∉ K₂, ∀ ξ v, s.val x ξ v = c.linearMap x v) ∧
                  ∃ b : CompactSupportTriple
                      ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ T)
                      ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
                    b.control = cotangentZeroSection '' K₂ ∧
                    (∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
                      (v : T z.val.proj),
                      b.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v) ∧
                    ∃ hb : b.IsEquivariant
                        (σT.pullback cotangentProjection (fun _ _ ↦ rfl))
                        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)),
                      ∃ hbrange : b.control ⊆ Set.range φ,
                        ((EquivariantSupportBundleTriple.ofBoundary
                          ((FiniteBundle.ofFamily T).pullback cotangentProjection)
                          ((FiniteBundle.ofFamily F.Fiber).pullback cotangentProjection) b
                          (σT.pullback cotangentProjection (fun _ _ ↦ rfl))
                          (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) hb).openRestrict
                          φ hφ hφg hbrange).kZeroClass =
                            (A.openRestrict φ hφ hφg hArange).kZeroClass

-- Compose the same four controlled deformations with their native bundle comparisons.
/-- Relative smoothing and stabilization retain the original class on the specified open source. -/
theorem exists_equivariant_localized_relative_symbol
    (hn : 0 < n)
    (g₀ : SmoothCotangentMetric (n := n) (M := M))
    (hg₀ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g₀.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = g₀.length x ξ)
    (K₀ K₁ K₂ : Set M) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (h01 : K₀ ⊆ K₁) (h12 : K₁ ⊆ interior K₂)
    (hK₀i : ∀ (g : G) (x : M), g • x ∈ K₀ ↔ x ∈ K₀)
    (hK₁i : ∀ (g : G) (x : M), g • x ∈ K₁ ↔ x ∈ K₁)
    (hK₂i : ∀ (g : G) (x : M), g • x ∈ K₂ ↔ x ∈ K₂)
    (χ₀ χ₁ : M → ℝ)
    (hχ₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ₀)
    (hχ₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ₁)
    (hχ₀support : tsupport χ₀ ⊆ K₀ᶜ) (hχ₁support : tsupport χ₁ ⊆ K₁ᶜ)
    (hχ₀one : ∀ x ∉ K₁, χ₀ x = 1) (hχ₁one : ∀ x ∉ K₂, χ₁ x = 1)
    (hχ₁bounds : ∀ x, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1)
    (hχ₀inv : ∀ (g : G) (x : M), χ₀ (g • x) = χ₀ x)
    (hχ₁inv : ∀ (g : G) (x : M), χ₁ (g • x) = χ₁ x) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (φ : C(X, CotangentTotalSpace (n := n) (M := M))) (hφ : IsOpenEmbedding φ)
      (hφg : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
      (hArange : A.1.datum.control ⊆ Set.range φ)
      (_hA₀ : ∀ z ∈ A.1.datum.control, z.proj ∈ K₀)
      (_hK₂range : ∀ z : CotangentTotalSpace (n := n) (M := M),
        z.proj ∈ K₂ → z ∈ Set.range φ)
      (ψ : C(M, ℝ)) (_hψzero : ∀ z ∈ A.1.datum.control, ψ z.proj = 0)
      (_hψone : ∀ x ∉ K₀, ψ x = 1)
      (_hψinv : ∀ (g : G) (x : M), ψ (g • x) = ψ x),
      HasLocalizedRelativeSymbol (n := n) (VG := VG) (G := G) K₂ A φ hφ hφg hArange := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro A φ hφ hφg hArange hA₀ hK₂range ψ hψzero hψone hψinv
  delta HasLocalizedRelativeSymbol
  let Y := CotangentTotalSpace (n := n) (M := M)
  let p : C(Y, M) := cotangentProjection
  have h02 : K₀ ⊆ K₂ := h01.trans (h12.trans interior_subset)
  have hK₀range (z : Y) (hz : z.proj ∈ K₀) : z ∈ Set.range φ := hK₂range z (h02 hz)
  have native := exists_localizedNativeRelativeRepresentative hn K₀ hK₀ hK₀i
    A φ hφ hφg hArange hA₀ hK₀range ψ hψzero hψone hψinv
  obtain ⟨ρ, hT, σT, hσT, hσTvalue, F', hF', σF, hσF, a₁, ha₁control,
    ha₁, _ha₁range, hclass⟩ := native
  let := hT
  let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
  let := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let τT := σT.pullback p (fun _ _ ↦ rfl)
  let τF' := σF.pullback p (fun _ _ ↦ rfl)
  -- Controlled smoothing keeps the entire final cylinder inside K₂, including exterior zero fibers.
  have smoothData := a₁.exists_equivariant_smooth_relative_symbol 𝓘(ℝ, VG) σT σF hσT hσF g₀ hg₀
      K₀ K₁ K₂ hK₀ hK₁ hK₂ h01 h12 hK₁i hK₂i χ₀ χ₁ hχ₀ hχ₁
      hχ₀support hχ₁support hχ₀one hχ₁one hχ₁bounds hχ₀inv hχ₁inv
      ha₁control ha₁
  obtain ⟨c, hc, hcg, hcbij, s, hs, hsg, hsext, b, hbcontrol, hbboundary, hb,
    H₂, hH₂⟩ := smoothData
  have hH₂range : H₂.control ⊆ Set.range φ := fun z hz ↦ hK₂range z (hH₂ z hz)
  have hbrange : b.control ⊆ Set.range φ := H₂.right_control.trans hH₂range
  have hclass₂ := H₂.kZeroClass_openRestrict_eq
    ((FiniteBundle.ofFamily T).pullback p) ((FiniteBundle.ofFamily F'.Fiber).pullback p)
    τT τF' a₁ b ha₁ hb φ hφ hφg hH₂range
  refine ⟨ρ, hT, σT, hσT, hσTvalue, F', hF', σF, hσF, c, hc, hcg,
    (fun x hx ↦ hcbij x (fun h ↦ hx ((h12.trans interior_subset) h))),
    s, hs, hsg, hsext, b, hbcontrol, hbboundary, hb, hbrange, ?_⟩
  exact hclass₂.symm.trans hclass

end AtiyahSinger
