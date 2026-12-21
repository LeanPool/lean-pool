/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.HomogeneousSymbolPullback
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportFunctoriality
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Proper equivariant pullback of homogeneous symbol classes

Public module ID: M0526.

The actual cotangent map, the given actions on the native pullback bundles,
and the off-zero symbol square determine the equivariant pullback class.
The total-space compatibility retains the moving-base transports without
assuming that the supplied action was constructed by a particular definition.
This is the equivariant version of the symbol-triple naturality used for
clopen restriction and diffeomorphism transport (SG III.13 and ASI I, Section 2).
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Set
open scoped Manifold ContDiff

private theorem equivariantSupportClass_eq_of_boundary_restrictions
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (a b : EquivariantSupportBundleTriple G X) (K : Set X) (hK : IsCompact K)
    (hInv : ∀ (g : G) (x : X), g • x ∈ K ↔ x ∈ K)
    (ha : a.1.datum.control ⊆ K) (hb : b.1.datum.control ⊆ K)
    (u : Iso a.1.source.Fiber b.1.source.Fiber)
    (v : Iso a.1.target.Fiber b.1.target.Fiber)
    (hu : u.IsEquivariant a.2.sourceAction b.2.sourceAction)
    (hv : v.IsEquivariant a.2.targetAction b.2.targetAction)
    (h : ∀ (z : (Kᶜ : Set X)) (w : a.1.source.Fiber z.val),
      v.linearEquiv z.val (a.1.datum.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (ha hz)⟩ w) =
        b.1.datum.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (hb hz)⟩
          (u.linearEquiv z.val w)) : b.kZeroClass = a.kZeroClass := by
  have hIso : a.IsIsomorphic b := by
    refine ⟨K, hK, hInv, ha, hb, u, v, hu, hv, ?_⟩
    intro z w
    exact (congrArg (v.linearEquiv z.val) (a.1.datum.enlarge_apply K hK ha z w)).trans
      ((h z w).trans (b.1.datum.enlarge_apply K hK hb z (u.linearEquiv z.val w)).symm)
  exact (equivariantSupportTripleKZero_generator_relations.1 _ _ hIso).symm

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [IsManifold IG ∞ G]
  {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N] [CompactSpace N]
  [MulAction G N] [ContinuousSMul G N]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G N]

attribute [local instance] isFiniteRank_pullback t2Space_cotangent
  locallyCompactSpace_cotangent
attribute [local instance 2000] FiberBundle.pullback VectorBundle.pullback

-- Reassociate the native modeled pullback bundles while retaining both original actions.
/-- Proper equivariant pullback that preserves and reflects zero covectors preserves
symbol K classes. -/
theorem equivariantHomogeneousSymbolKClass_pullback
    (E F : SmoothFiniteComplexBundle (n := n) M)
    (σE : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      EquivariantStructure G E.Fiber)
    (σF : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (f : C(N, M))
    (τE : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) ((f : N → M) *ᵖ E.Fiber)
      EquivariantStructure G ((f : N → M) *ᵖ E.Fiber))
    (τF : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) ((f : N → M) *ᵖ F.Fiber)
      EquivariantStructure G ((f : N → M) *ᵖ F.Fiber))
    (hE : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) ((f : N → M) *ᵖ E.Fiber)
      ∀ g y v, (⟨f (g • y), τE.linearMap g y v⟩ : TotalSpace Unit E.Fiber) =
      ⟨g • f y, σE.linearMap g (f y) v⟩)
    (hF : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) ((f : N → M) *ᵖ F.Fiber)
      ∀ g y v, (⟨f (g • y), τF.linearMap g y v⟩ : TotalSpace Unit F.Fiber) =
      ⟨g • f y, σF.linearMap g (f y) v⟩)
    (d : ∀ y : N, CotangentFiber (n := m) y → CotangentFiber (n := n) (f y))
    (hd : Continuous (fun z : CotangentTotalSpace (n := m) (M := N) ↦
      (⟨f z.proj, d z.proj z.snd⟩ : CotangentTotalSpace (n := n) (M := M))))
    (hp : IsProperMap (fun z : CotangentTotalSpace (n := m) (M := N) ↦
      (⟨f z.proj, d z.proj z.snd⟩ : CotangentTotalSpace (n := n) (M := M))))
    (hzero : ∀ y ξ, d y ξ = 0 ↔ ξ = 0)
    (hΦ : letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := smoothCotangentMulAction (n := m) (G := G) (M := N) IG
      ∀ (g : G) (z : CotangentTotalSpace (n := m) (M := N)),
        (⟨f (g • z).proj, d (g • z).proj (g • z).snd⟩ :
          CotangentTotalSpace (n := n) (M := M)) = g • ⟨f z.proj, d z.proj z.snd⟩)
    (l : ℝ)
    (a : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
      E.Fiber F.Fiber l)
    (b : homogeneousGlobalSymbolSpace (n := m) (r := E.rank) (q := F.rank)
      ((f : N → M) *ᵖ E.Fiber) ((f : N → M) *ᵖ F.Fiber) l)
    (ha : IsEllipticGlobalSymbol E.Fiber F.Fiber a.val)
    (hb : IsEllipticGlobalSymbol ((f : N → M) *ᵖ E.Fiber)
      ((f : N → M) *ᵖ F.Fiber) b.val)
    (hga : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g a.val x ξ = a.val x ξ)
    (hgb : ∀ (g : G) (y : N) (ξ : CotangentFiber (n := m) y), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG τE τF g b.val y ξ = b.val y ξ)
    (hab : ∀ y ξ, ξ ≠ 0 → ∀ v : E.Fiber (f y), b.val y ξ v = a.val (f y) (d y ξ) v) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI := smoothCotangentMulAction (n := m) (G := G) (M := N) IG
    letI := continuousSMul_smoothCotangent (n := m) (G := G) (M := N) IG
    equivariantHomogeneousSymbolKClass IG τE τF l b hb hgb =
      equivariantSupportTripleKZeroPullback
        ⟨fun z ↦ ⟨f z.proj, d z.proj z.snd⟩, hd⟩ hΦ hp
        (equivariantHomogeneousSymbolKClass IG σE σF l a ha hga) := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let := smoothCotangentMulAction (n := m) (G := G) (M := N) IG
  let := continuousSMul_smoothCotangent (n := m) (G := G) (M := N) IG
  let Φ : C(CotangentTotalSpace (n := m) (M := N),
      CotangentTotalSpace (n := n) (M := M)) := ⟨fun z ↦ ⟨f z.proj, d z.proj z.snd⟩, hd⟩
  let πM := cotangentProjection (n := n) (M := M)
  let πN := cotangentProjection (n := m) (M := N)
  -- Canonical reassociation keeps each vector and also its native pullback topology.
  have comparison (B : SmoothFiniteComplexBundle (n := n) M) :
      let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
      let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) ((f : N → M) *ᵖ B.Fiber)
      ∃ e : Iso ((Φ : _ → _) *ᵖ ((πM : _ → M) *ᵖ B.Fiber))
          ((πN : _ → N) *ᵖ ((f : N → M) *ᵖ B.Fiber)),
        ∀ z v, e.linearEquiv z v = v := by
    let tB : TopologicalSpace (TotalSpace Unit B.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
    have htop := modelTopology_pullback_eq (H := EuclideanSpace ℂ (Fin B.rank)) B.Fiber (f : N → M)
    let e₀ := (pullbackCompIso (E := B.Fiber) πM Φ).trans
      (pullbackCompIso (E := B.Fiber) f πN).symm
    have he₀ (z : CotangentTotalSpace (n := m) (M := N)) (v : B.Fiber (f z.proj)) :
        e₀.linearEquiv z v = v := by
      apply ((pullbackCompIso (E := B.Fiber) f πN).linearEquiv z).injective
      change (pullbackCompIso (E := B.Fiber) f πN).linearEquiv z
        (((pullbackCompIso (E := B.Fiber) f πN).linearEquiv z).symm
          ((pullbackCompIso (E := B.Fiber) πM Φ).linearEquiv z v)) = _
      rw [LinearEquiv.apply_symm_apply, pullbackCompIso_apply, pullbackCompIso_apply]
    rw [htop]
    exact ⟨e₀, he₀⟩
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) ((f : N → M) *ᵖ E.Fiber)
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) ((f : N → M) *ᵖ F.Fiber)
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) ((f : N → M) *ᵖ E.Fiber)
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) ((f : N → M) *ᵖ F.Fiber)
  let e := (comparison E).choose
  let g := (comparison F).choose
  have he := (comparison E).choose_spec
  have hg := (comparison F).choose_spec
  -- Lifting into the original total space proves equivariance of these same comparisons.
  have comparison_equivariant (B : SmoothFiniteComplexBundle (n := n) M)
      (σ : letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
        EquivariantStructure G B.Fiber)
      (τ : letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) ((f : N → M) *ᵖ B.Fiber)
        EquivariantStructure G ((f : N → M) *ᵖ B.Fiber))
      (hτ : letI := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
        let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) ((f : N → M) *ᵖ B.Fiber)
        ∀ g y v, (⟨f (g • y), τ.linearMap g y v⟩ : TotalSpace Unit B.Fiber) =
        ⟨g • f y, σ.linearMap g (f y) v⟩) :
      let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
      let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) ((f : N → M) *ᵖ B.Fiber)
      ∀ (u : Iso ((Φ : _ → _) *ᵖ ((πM : _ → M) *ᵖ B.Fiber))
          ((πN : _ → N) *ᵖ ((f : N → M) *ᵖ B.Fiber))),
        (∀ z v, u.linearEquiv z v = v) →
          u.IsEquivariant ((σ.pullback πM (fun _ _ ↦ rfl)).pullback Φ hΦ)
            (τ.pullback πN (fun _ _ ↦ rfl)) := by
    let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) B.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin B.rank)) ((f : N → M) *ᵖ B.Fiber)
    dsimp only
    intro u hu k z v
    change u.linearEquiv (k • z)
      (((σ.pullback πM (fun _ _ ↦ rfl)).pullback Φ hΦ).linearMap k z v) =
        (τ.pullback πN (fun _ _ ↦ rfl)).linearMap k z (u.linearEquiv z v)
    let source := ((σ.pullback πM (fun _ _ ↦ rfl)).pullback Φ hΦ).linearMap k z
    let target := (τ.pullback πN (fun _ _ ↦ rfl)).linearMap k z
    have h := congrArg (Pullback.lift (E := B.Fiber) πM)
      ((σ.pullback πM (fun _ _ ↦ rfl)).pullback_lift_action Φ hΦ k z v)
    have hmaps : source v = target v :=
      TotalSpace.mk_injective (f (k • z.proj)) (h.trans (hτ k z.proj v).symm)
    exact (hu (k • z) (source v)).trans
      (hmaps.trans (congrArg target (hu z v)).symm)
  let A := EquivariantSupportBundleTriple.ofBoundary
    (FiniteBundle.ofFamily ((πM : _ → M) *ᵖ E.Fiber))
    (FiniteBundle.ofFamily ((πM : _ → M) *ᵖ F.Fiber))
    (ellipticSymbolTriple a.val a.property.1.continuous ha)
    (σE.pullback πM (fun _ _ ↦ rfl)) (σF.pullback πM (fun _ _ ↦ rfl))
    (ellipticSymbolTriple_isEquivariant IG σE σF a.val a.property.1.continuous ha hga)
  let B := EquivariantSupportBundleTriple.ofBoundary
    (FiniteBundle.ofFamily ((πN : _ → N) *ᵖ ((f : N → M) *ᵖ E.Fiber)))
    (FiniteBundle.ofFamily ((πN : _ → N) *ᵖ ((f : N → M) *ᵖ F.Fiber)))
    (ellipticSymbolTriple b.val b.property.1.continuous hb)
    (τE.pullback πN (fun _ _ ↦ rfl)) (τF.pullback πN (fun _ _ ↦ rfl))
    (ellipticSymbolTriple_isEquivariant IG τE τF b.val b.property.1.continuous hb hgb)
  let pulled := A.pullback Φ hΦ hp
  have hcontrol : pulled.1.datum.control ⊆ cotangentZeroSet (n := m) (M := N) := by
    intro z hz
    exact (hzero z.proj z.snd).mp hz
  have hBcontrol : B.1.datum.control ⊆ cotangentZeroSet (n := m) (M := N) := subset_rfl
  have hinvariant (k : G) (z : CotangentTotalSpace (n := m) (M := N)) :
      k • z ∈ cotangentZeroSet ↔ z ∈ cotangentZeroSet :=
    B.2.isEquivariant.invariant_control k z
  let pullbackExterior (z : PuncturedCotangentBundle (n := m) (M := N)) :
      (pulled.1.datum.controlᶜ : Set (CotangentTotalSpace (n := m) (M := N))) :=
    ⟨z.val, fun h ↦ z.property (hcontrol h)⟩
  have heEquivariant := comparison_equivariant E σE τE hE e he
  have hgEquivariant := comparison_equivariant F σF τF hF g hg
  have square (z : PuncturedCotangentBundle (n := m) (M := N)) (v : E.Fiber (f z.val.proj)) :
      g.linearEquiv z.val (pulled.1.datum.boundary.linearEquiv (pullbackExterior z) v) =
        B.1.datum.boundary.linearEquiv z (e.linearEquiv z.val v) := by
    let zA := pullbackExterior z
    have hmap := RelativeTriple.pullback_apply A.1.datum.boundary Φ zA v
    have ha' := ellipticSymbolBoundary_apply a.val a.property.1.continuous ha
      ⟨Φ z.val, zA.property⟩ v
    have hb' := ellipticSymbolBoundary_apply b.val b.property.1.continuous hb z v
    have hr := congrArg (fun w ↦ B.1.datum.boundary.linearEquiv z w) (he z.val v)
    exact (hg z.val _).trans (hmap.trans
      (ha'.trans ((hab z.val.proj z.val.snd z.property v).symm.trans (hb'.symm.trans hr.symm))))
  have hclass : B.kZeroClass = pulled.kZeroClass := by
    exact equivariantSupportClass_eq_of_boundary_restrictions pulled B
      cotangentZeroSet isCompact_cotangentZeroSet hinvariant hcontrol hBcontrol
      e g heEquivariant hgEquivariant square
  exact hclass.trans (equivariantSupportTripleKZeroPullback_apply Φ hΦ hp A).symm

end AtiyahSinger
