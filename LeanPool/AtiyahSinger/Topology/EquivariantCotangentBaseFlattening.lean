/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentRadial

import all LeanPool.AtiyahSinger.Topology.RealBundleRadial

/-!
# Equivariant cotangent boundaries constant outside a base window

Public module ID: M1773.

A continuous invariant base cutoff changes only fibers whose projection misses
the projected original control. The resulting fixed-action homotopy therefore keeps that
entire compact control unchanged. Outside the prescribed base window the new
boundary is exactly the original boundary at the zero vector. This is the
relative step needed before radial normalization in analytic excision.

No compact-support pullback along fiber contraction is used: the construction
is an actual boundary homotopy on the same projection-pullback bundles.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff

private def cutoffCylinderScalar {X : Type*} [TopologicalSpace X] (ψ : C(X, ℝ)) :
    C(unitInterval × X, ℝ) :=
  ⟨fun z ↦ 1 - (z.1 : ℝ) * ψ z.2,
    continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
      (ψ.continuous.comp continuous_snd))⟩

private theorem cutoffCylinderScalar_zero {X : Type*} [TopologicalSpace X]
    (ψ : C(X, ℝ)) (x : X) : cutoffCylinderScalar ψ (0, x) = 1 := by
  simp [cutoffCylinderScalar]

private theorem cutoffCylinderScalar_one {X : Type*} [TopologicalSpace X]
    (ψ : C(X, ℝ)) (x : X) : cutoffCylinderScalar ψ (1, x) = 1 - ψ x := by
  simp [cutoffCylinderScalar]

private theorem exists_continuous_boundary_reparametrization
    {X B : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace B]
    (C : Type*) (W : X → Type*) [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [TopologicalSpace (TotalSpace C W)] [RealBundle.IsFiniteRank C W]
    (E F : FiniteBundle X)
    (a : CompactSupportTriple
      ((RealBundle.projection C W : TotalSpace C W → X) *ᵖ E.Fiber)
      ((RealBundle.projection C W : TotalSpace C W → X) *ᵖ F.Fiber))
    (p : C(B, TotalSpace C W)) (s : B → ℝ) (hs : Continuous s)
    (hsafe : ∀ z, (⟨(p z).proj, s z • (p z).snd⟩ : TotalSpace C W) ∈ a.controlᶜ) :
    let proj := RealBundle.projection C W
    ∃ d : Iso ((p : B → TotalSpace C W) *ᵖ ((proj : TotalSpace C W → X) *ᵖ E.Fiber))
        ((p : B → TotalSpace C W) *ᵖ ((proj : TotalSpace C W → X) *ᵖ F.Fiber)),
      ∀ z v, d.linearEquiv z v =
        a.boundary.linearEquiv ⟨⟨(p z).proj, s z • (p z).snd⟩, hsafe z⟩ v := by
  let outside : RelativeTriple E.Fiber F.Fiber (Set.univ : Set X)ᶜ :=
    { linearEquiv x := (x.property (Set.mem_univ _)).elim
      continuous_total := continuous_iff_continuousAt.mpr fun z ↦
        (z.proj.property (Set.mem_univ _)).elim
      continuous_symm := continuous_iff_continuousAt.mpr fun z ↦
        (z.proj.property (Set.mem_univ _)).elim }
  exact RealBundle.exists_boundary_reparametrization C W E F a
    Set.univ isCompact_univ (fun _ _ ↦ Set.mem_univ _) outside
    (fun _ hz _ ↦ (hz (Set.mem_univ _)).elim) p s (fun _ _ ↦ hs.continuousAt) hsafe

private def iteratedPullbackIso
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (f : C(Y, X)) (g : C(Z, Y)) (j : Iso ((f.comp g) *ᵖ E) ((f.comp g) *ᵖ F)) :
    Iso (g *ᵖ (f *ᵖ E)) (g *ᵖ (f *ᵖ F)) :=
  (pullbackCompIso (E := E) f g).trans (j.trans (pullbackCompIso (E := F) f g).symm)

private theorem iteratedPullbackIso_apply
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (f : C(Y, X)) (g : C(Z, Y)) (j : Iso ((f.comp g) *ᵖ E) ((f.comp g) *ᵖ F))
    (z : Z) (v : E (f (g z))) :
    (iteratedPullbackIso f g j).linearEquiv z v = j.linearEquiv z v := by
  let ce := pullbackCompIso (E := E) f g
  let cf := pullbackCompIso (E := F) f g
  change (cf.linearEquiv z).symm (j.linearEquiv z (ce.linearEquiv z v)) = _
  apply (cf.linearEquiv z).injective
  exact ((cf.linearEquiv z).apply_symm_apply _).trans
    ((congrArg (j.linearEquiv z) (pullbackCompIso_apply (E := E) f g z v)).trans
      (pullbackCompIso_apply (E := F) f g z _).symm)

private theorem exists_iterated_boundary_reparametrization
    {X B D : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace B] [TopologicalSpace D]
    (C : Type*) (W : X → Type*) [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [TopologicalSpace (TotalSpace C W)] [RealBundle.IsFiniteRank C W]
    (E F : FiniteBundle X)
    (a : CompactSupportTriple
      ((RealBundle.projection C W : TotalSpace C W → X) *ᵖ E.Fiber)
      ((RealBundle.projection C W : TotalSpace C W → X) *ᵖ F.Fiber))
    (p : C(B, TotalSpace C W)) (q : C(D, B)) (s : C(D, ℝ))
    (hsafe : ∀ z,
      (⟨(p (q z)).proj, s z • (p (q z)).snd⟩ : TotalSpace C W) ∈ a.controlᶜ) :
    let proj := RealBundle.projection C W
    let PE := (proj : TotalSpace C W → X) *ᵖ E.Fiber
    let PF := (proj : TotalSpace C W → X) *ᵖ F.Fiber
    ∃ d : Iso (q *ᵖ (p *ᵖ PE)) (q *ᵖ (p *ᵖ PF)),
      ∀ z v, d.linearEquiv z v =
        a.boundary.linearEquiv ⟨⟨(p (q z)).proj, s z • (p (q z)).snd⟩, hsafe z⟩ v := by
  intro proj PE PF
  obtain ⟨j, hj⟩ := exists_continuous_boundary_reparametrization C W E F a
    (p.comp q) s s.continuous hsafe
  refine ⟨iteratedPullbackIso (E := PE) (F := PF) p q j, ?_⟩
  intro z v
  exact (iteratedPullbackIso_apply (E := PE) (F := PF) p q j z v).trans (hj z v)

private theorem exists_equivariantHomotopy_of_boundaryEndpoints
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (ρE : EquivariantStructure G E) (ρF : EquivariantStructure G F)
    (a : CompactSupportTriple E F) (ha : a.IsEquivariant ρE ρF)
    (d : RelativeTriple E F (a.controlᶜ : Set X)) :
    let X₀ := (a.controlᶜ : Set X)
    let inc : C(X₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let pr : C(unitInterval × X₀, X₀) := ⟨Prod.snd, continuous_snd⟩
    ∀ j : Iso (pr *ᵖ (inc *ᵖ E)) (pr *ᵖ (inc *ᵖ F)),
      (∀ (x : X₀) (v : E x), j.linearEquiv (0, x) v = a.boundary.linearEquiv x v) →
      (∀ (x : X₀) (v : E x), j.linearEquiv (1, x) v = d.linearEquiv x v) →
      (∀ (t : unitInterval) (g : G) (x : X₀) (v : E x),
        j.linearEquiv (t, ⟨g • x.val, fun h ↦ x.property ((ha.invariant_control g x.val).mp h)⟩)
            (ρE.linearMap g x.val v) =
          ρF.linearMap g x.val (j.linearEquiv (t, x) v)) →
      ∃ h : CompactSupportTriple.EquivariantHomotopy ρE ρF a { a with boundary := d },
        h.control = a.control := by
  intro X₀ inc pr j hzero hone hintertwines
  let b := { a with boundary := d }
  let left := a.enlarge a.control a.isCompact_control Set.Subset.rfl
  let right := b.enlarge a.control a.isCompact_control Set.Subset.rfl
  have hleft (x : X₀) (v : E x) : j.linearEquiv (0, x) v = left.boundary.linearEquiv x v :=
    (hzero x v).trans (a.enlarge_apply _ _ Set.Subset.rfl x v).symm
  have hright (x : X₀) (v : E x) : j.linearEquiv (1, x) v = right.boundary.linearEquiv x v :=
    (hone x v).trans (b.enlarge_apply _ _ Set.Subset.rfl x v).symm
  let homotopy : IsoHomotopy left.boundary right.boundary := ⟨j, hleft, hright⟩
  exact ⟨⟨a.control, a.isCompact_control, ha.invariant_control, Set.Subset.rfl, Set.Subset.rfl,
    homotopy, hintertwines⟩, rfl⟩

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hC : CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent isFiniteRank_pullback

include hG hM hT hC hAction

private theorem exists_equivariant_cotangent_flattening_homotopy
    (E F : FiniteBundle M)
    (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    let Z := CotangentTotalSpace (n := n) (M := M)
    let πV := cotangentProjection (n := n) (M := M)
    let PE := (πV : Z → M) *ᵖ E.Fiber
    let PF := (πV : Z → M) *ᵖ F.Fiber
    let sourceAction := ρE.pullback πV (fun _ _ ↦ rfl)
    let targetAction := ρF.pullback πV (fun _ _ ↦ rfl)
    ∀ (a : CompactSupportTriple PE PF) (ψ : C(M, ℝ)),
      a.IsEquivariant sourceAction targetAction →
      (∀ (g : G) (x : M), ψ (g • x) = ψ x) →
      (∀ (z : Z) (t : ℝ), z ∈ a.controlᶜ →
        (⟨z.proj, (1 - t * ψ z.proj) • z.snd⟩ : Z) ∈ a.controlᶜ) →
      let s (z : (a.controlᶜ : Set Z)) : ℝ := 1 - ψ z.val.proj
      ∀ (d : RelativeTriple PE PF (a.controlᶜ : Set Z))
        (hsafety : ∀ (z : (a.controlᶜ : Set Z)),
          (⟨z.val.proj, s z • z.val.snd⟩ : Z) ∈ a.controlᶜ),
        (∀ z v, d.linearEquiv z v =
          a.boundary.linearEquiv ⟨⟨z.val.proj, s z • z.val.snd⟩, hsafety z⟩ v) →
        ∃ h : CompactSupportTriple.EquivariantHomotopy sourceAction targetAction a
            { a with boundary := d }, h.control = a.control := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro Z πV PE PF sourceAction targetAction a ψ ha hψinv hsafe s d hsafety hd
  let C := CotangentModel n
  let W := CotangentFiber (n := n) (M := M)
  let (z : Z) : AddCommGroup (PE z) := E.addCommGroup (πV z)
  let (z : Z) : Module ℂ (PE z) := E.module (πV z)
  let (z : Z) : AddCommGroup (PF z) := F.addCommGroup (πV z)
  let (z : Z) : Module ℂ (PF z) := F.module (πV z)
  let : RealBundle.IsFiniteRank C W := RealBundle.isFiniteRank_of_vectorBundle C W
  let p₀ : C((a.controlᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsame (x : M) (v w : W x) (hv : (⟨x, v⟩ : Z) ∈ a.controlᶜ)
      (hw : (⟨x, w⟩ : Z) ∈ a.controlᶜ) (h : v = w) (u : E.Fiber x) :
      a.boundary.linearEquiv ⟨⟨x, v⟩, hv⟩ u = a.boundary.linearEquiv ⟨⟨x, w⟩, hw⟩ u := by
    subst w
    rfl
  let sndD : C(unitInterval × (a.controlᶜ : Set Z), (a.controlᶜ : Set Z)) :=
    ⟨Prod.snd, continuous_snd⟩
  let p := p₀.comp sndD
  let c := cutoffCylinderScalar ((ψ.comp πV).comp p₀)
  have hcSafety (z : unitInterval × (a.controlᶜ : Set Z)) :
      (⟨(p z).proj, c z • (p z).snd⟩ : Z) ∈ a.controlᶜ :=
    hsafe z.2.val z.1 z.2.property
  obtain ⟨j', hj'⟩ :=
    exists_iterated_boundary_reparametrization C W E F a p₀ sndD c hcSafety
  have hc₀ (z : (a.controlᶜ : Set Z)) : c (0, z) = 1 :=
    cutoffCylinderScalar_zero ((ψ.comp πV).comp p₀) z
  have hzero (z : (a.controlᶜ : Set Z)) (v : PE z.val) :=
    (hj' (0, z) v).trans (hsame z.val.proj _ _ (hcSafety (0, z)) z.property
      ((congrArg (fun t : ℝ ↦ t • z.val.snd) (hc₀ z)).trans (one_smul ℝ _)) v)
  have hc₁ (z : (a.controlᶜ : Set Z)) : c (1, z) = s z :=
    cutoffCylinderScalar_one ((ψ.comp πV).comp p₀) z
  have hone (z : (a.controlᶜ : Set Z)) (v : PE z.val) :=
    (hj' (1, z) v).trans ((hsame z.val.proj _ _ (hcSafety (1, z)) (hsafety z)
      (congrArg (fun t : ℝ ↦ t • z.val.snd) (hc₁ z)) v).trans (hd z v).symm)
  let moved (g : G) (z : (a.controlᶜ : Set Z)) : (a.controlᶜ : Set Z) :=
    ⟨g • z.val, fun h ↦ z.property ((ha.invariant_control g z.val).mp h)⟩
  have hintertwines (t : unitInterval) (g : G) (z : (a.controlᶜ : Set Z)) (v : PE z.val) :
      j'.linearEquiv (t, moved g z) (ρE.linearMap g z.val.proj v) =
        ρF.linearMap g z.val.proj (j'.linearEquiv (t, z) v) := by
    let zg := moved g z
    have heq : c (t, zg) = c (t, z) := by
      change 1 - (t : ℝ) * ψ (g • z.val).proj = 1 - (t : ℝ) * ψ z.val.proj
      rw [show (g • z.val).proj = g • z.val.proj from rfl, hψinv]
    refine (hj' (t, zg) (ρE.linearMap g z.val.proj v)).trans ?_
    have hz : (⟨(g • z.val).proj, c (t, z) • (g • z.val).snd⟩ : Z) ∈ a.controlᶜ := by
      rw [← heq]
      exact hcSafety (t, zg)
    refine (hsame (g • z.val).proj _ _ (hcSafety (t, zg)) hz
      (congrArg (fun r : ℝ ↦ r • (g • z.val).snd) heq) _).trans ?_
    exact (ha.boundary_intertwines g
      ⟨⟨z.val.proj, c (t, z) • z.val.snd⟩, hcSafety (t, z)⟩ v).trans
      (congrArg (ρF.linearMap g z.val.proj) (hj' (t, z) v).symm)
  exact exists_equivariantHomotopy_of_boundaryEndpoints sourceAction targetAction a ha d
    j' hzero hone hintertwines


-- Compare the original pulled fibers throughout one fixed-control boundary homotopy.
/-- A base cutoff deforms an equivariant boundary to its zero-fiber value at base infinity. -/
theorem exists_equivariant_cotangent_base_flattening
    (E F : FiniteBundle M)
    (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ a : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
      a.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) →
      ∀ (K : Set M) (hcontrol : ∀ z ∈ a.control, z.proj ∈ K)
        (ψ : C(M, ℝ)) (_hψzero : ∀ z ∈ a.control, ψ z.proj = 0)
        (_hψone : ∀ x ∉ K, ψ x = 1)
        (_hψinv : ∀ (g : G) (x : M), ψ (g • x) = ψ x),
      ∃ b : CompactSupportTriple
          ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
          ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
        b.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
        b.control = a.control ∧
        (∀ (x : M) (hx : x ∉ K) (ξ : CotangentFiber (n := n) x)
          (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ),
          b.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ =
            a.boundary.linearEquiv ⟨⟨x, 0⟩, fun hz ↦ hx (hcontrol _ hz)⟩) ∧
        (∃ H : CompactSupportTriple.EquivariantHomotopy
          (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b,
          H.control = a.control) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro a ha K hcontrol ψ hψzero hψone hψinv
  let Z := CotangentTotalSpace (n := n) (M := M)
  let C := CotangentModel n
  let W := CotangentFiber (n := n) (M := M)
  let πV := cotangentProjection (n := n) (M := M)
  let PE := (πV : Z → M) *ᵖ E.Fiber
  let PF := (πV : Z → M) *ᵖ F.Fiber
  let (z : Z) : AddCommGroup (PE z) := E.addCommGroup (πV z)
  let (z : Z) : Module ℂ (PE z) := E.module (πV z)
  let (z : Z) : AddCommGroup (PF z) := F.addCommGroup (πV z)
  let (z : Z) : Module ℂ (PF z) := F.module (πV z)
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : RealBundle.IsFiniteRank C W := RealBundle.isFiniteRank_of_vectorBundle C W
  -- The cutoff is zero over the entire projected control, so scalar multiplication in any
  -- other fiber cannot enter that control. The original compact set is unchanged.
  have hsafe (z : Z) (hz : z ∈ a.controlᶜ) (t : ℝ) :
      (⟨z.proj, (1 - t * ψ z.proj) • z.snd⟩ : Z) ∈ a.controlᶜ := by
    intro h
    have hp := hψzero _ h
    change ψ z.proj = 0 at hp
    have heq : (⟨z.proj, (1 - t * ψ z.proj) • z.snd⟩ : Z) = z := by
      simp only [hp, mul_zero, sub_zero, one_smul]
      rfl
    exact hz (heq ▸ h)
  have hsame (x : M) (v w : W x)
      (hv : (⟨x, v⟩ : Z) ∈ a.controlᶜ) (hw : (⟨x, w⟩ : Z) ∈ a.controlᶜ)
      (h : v = w) (u : E.Fiber x) :
      a.boundary.linearEquiv ⟨⟨x, v⟩, hv⟩ u =
        a.boundary.linearEquiv ⟨⟨x, w⟩, hw⟩ u := by
    subst w
    rfl
  let p₀ : C((a.controlᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let s (z : (a.controlᶜ : Set Z)) : ℝ := 1 - ψ z.val.proj
  have hs : Continuous s := continuous_const.sub
    (ψ.continuous.comp (πV.continuous.comp continuous_subtype_val))
  have hsafety (z : (a.controlᶜ : Set Z)) :
      (⟨z.val.proj, s z • z.val.snd⟩ : Z) ∈ a.controlᶜ := by
    simpa only [one_mul] using hsafe z.val z.property 1
  obtain ⟨d, hd⟩ := exists_continuous_boundary_reparametrization C W E F a p₀ s hs hsafety
  let b := { a with boundary := d }
  have hb : b.IsEquivariant (ρE.pullback πV (fun _ _ ↦ rfl))
      (ρF.pullback πV (fun _ _ ↦ rfl)) := by
    refine ⟨ha.invariant_control, ?_⟩
    intro g z v
    let zg : (a.controlᶜ : Set Z) :=
      ⟨g • z.val, fun h ↦ z.property ((ha.invariant_control g z.val).mp h)⟩
    have heq : s zg = s z := by
      dsimp only [s, zg]
      rw [show (g • z.val).proj = g • z.val.proj from rfl, hψinv]
    change d.linearEquiv zg (ρE.linearMap g z.val.proj v) =
      ρF.linearMap g z.val.proj (d.linearEquiv z v)
    refine (hd zg (ρE.linearMap g z.val.proj v)).trans ?_
    have hz : (⟨(g • z.val).proj, s z • (g • z.val).snd⟩ : Z) ∈ a.controlᶜ := by
      rw [← heq]
      exact hsafety zg
    refine (hsame (g • z.val).proj _ _ (hsafety zg) hz
      (congrArg (fun t : ℝ ↦ t • (g • z.val).snd) heq) _).trans ?_
    exact (ha.boundary_intertwines g ⟨⟨z.val.proj, s z • z.val.snd⟩, hsafety z⟩ v).trans
      (congrArg (ρF.linearMap g z.val.proj) (hd z v).symm)
  refine ⟨b, hb, rfl, ?_, ?_⟩
  · intro x hx ξ hξ
    apply LinearEquiv.ext
    intro v
    refine (hd ⟨⟨x, ξ⟩, hξ⟩ v).trans ?_
    apply hsame x _ 0 _ (fun hz ↦ hx (hcontrol _ hz)) _ v
    simp only [s, hψone x hx, sub_self, zero_smul]
  · exact exists_equivariant_cotangent_flattening_homotopy IG E F ρE ρF a ψ ha hψinv
      (fun z t hz ↦ hsafe z hz t) d hsafety hd

end AtiyahSinger
