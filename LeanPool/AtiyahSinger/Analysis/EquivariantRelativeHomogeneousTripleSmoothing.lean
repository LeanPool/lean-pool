/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantRelativeHomogeneousSmoothing
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleKZero
public import LeanPool.AtiyahSinger.Topology.BundleIsoHomotopyGluing
public import LeanPool.AtiyahSinger.Topology.SupportTripleTransport

public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Equivariant relative smoothing preserves the original support class

Public module ID: M0564.

The punctured cotangent homotopy extends across the exterior zero covectors,
where every time slice equals the prescribed smooth bundle map. Gluing the
whole cylinder supplies one compact zero-section control for the original
and smoothed triples. This is the class-preserving relative refinement of
the homogeneous representative in SG III.13 Lemma 13.3.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology


private theorem compose_fiber_values {E F : Type*} (source : E → E) (target : F → F)
    (f : E → F) (v : E) (w : F) (hsource : source v = v)
    (htarget : target (f v) = f v) (hvalue : f v = w) : target (f (source v)) = w :=
  (congrArg (target ∘ f) hsource).trans (htarget.trans hvalue)

private theorem map_eq_of_fiber_values {E F : Type*} (f : E → F)
    {u u' : E} {v v' : F} (hu : u = u') (hv : v = v') (h : v' = f u') : v = f u :=
  hv.trans (h.trans (congrArg f hu.symm))

/-- The zero section over a set consists of zero covectors at its base points. -/
private theorem mem_cotangentZeroSection_image_iff {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (L : Set M)
    (z : CotangentTotalSpace (n := m) (M := M)) :
    z ∈ cotangentZeroSection '' L ↔ z.proj ∈ L ∧ z.snd = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hz⟩
    refine ⟨z.proj, hx, ?_⟩
    cases z with
    | mk x ξ =>
      change ξ = 0 at hz
      simp only [cotangentZeroSection, hz]

private theorem notMem_base_of_zero_covector {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (L : Set M)
    (z : CotangentTotalSpace (n := m) (M := M))
    (h : z ∉ cotangentZeroSection '' L) (hz : z.snd = 0) : z.proj ∉ L :=
  fun hx ↦ h ((mem_cotangentZeroSection_image_iff L z).mpr ⟨hx, hz⟩)

private def restrictionPullbackComparison {Base : Type*} [TopologicalSpace Base]
    (E : Base → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (X W : Set Base) :
    let U : Set X := Subtype.val ⁻¹' W
    let iX := ContinuousMap.subtypeVal X
    let iW := ContinuousMap.subtypeVal W
    let iU := ContinuousMap.subtypeVal U
    let j : C(U, W) := ⟨fun z ↦ ⟨z.val.val, z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    { e : Iso (iU *ᵖ (iX *ᵖ E)) (j *ᵖ (iW *ᵖ E)) //
      (∀ (z : U) (v : E z.val.val), e.linearEquiv z v = v) ∧
      (∀ (z : U) (v : E z.val.val), e.symm.linearEquiv z v = v) } := by
  intro U iX iW iU j
  let e := (pullbackCompIso (E := E) iX iU).trans (pullbackCompIso (E := E) iW j).symm
  refine ⟨e, fun z v ↦ ?_, fun z v ↦ ?_⟩
  · exact (pullbackCompIso_symm_apply (E := E) iW j z
      ((pullbackCompIso (E := E) iX iU).linearEquiv z v)).trans
        (pullbackCompIso_apply (E := E) iX iU z v)
  · exact (pullbackCompIso_symm_apply (E := E) iX iU z
      ((pullbackCompIso (E := E) iW j).linearEquiv z v)).trans
        (pullbackCompIso_apply (E := E) iW j z v)

private def IsoHomotopy.changeFiberModels {Base : Type*} [TopologicalSpace Base]
    {E F U V : Base → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [∀ z, AddCommGroup (U z)] [∀ z, Module ℂ (U z)]
    [∀ z, AddCommGroup (V z)] [∀ z, Module ℂ (V z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [TopologicalSpace (TotalSpace Unit U)] [TopologicalSpace (TotalSpace Unit V)]
    {a b : Iso U V} (H : IsoHomotopy a b) (source : Iso E U) (target : Iso V F) :
    { J : IsoHomotopy (source.trans (a.trans target)) (source.trans (b.trans target)) //
      ∀ (t : unitInterval) (z : Base) (v : E z), J.iso.linearEquiv (t, z) v =
        target.linearEquiv z (H.iso.linearEquiv (t, z) (source.linearEquiv z v)) } :=
  let p : C(unitInterval × Base, Base) := ⟨Prod.snd, continuous_snd⟩
  ⟨{ iso := (source.pullback p).trans (H.iso.trans (target.pullback p))
     map_zero := fun z v ↦ congrArg (target.linearEquiv z) (H.map_zero z (source.linearEquiv z v))
     map_one := fun z v ↦ congrArg (target.linearEquiv z) (H.map_one z (source.linearEquiv z v)) },
    fun _ _ _ ↦ rfl⟩

private theorem IsoHomotopy.exists_pullback_changeFiberModels
    {Base Open : Type*} [TopologicalSpace Base] [TopologicalSpace Open]
    {E F : Base → Type*} {Source Target : Open → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    [IsFiniteRank E] [IsFiniteRank F]
    {a b : Iso E F} (H : IsoHomotopy a b) (j : C(Open, Base))
    (source : Iso Source (j *ᵖ E)) (target : Iso (j *ᵖ F) Target) :
    ∃ J : IsoHomotopy (source.trans ((a.pullback j).trans target))
        (source.trans ((b.pullback j).trans target)),
      ∀ (t : unitInterval) (z : Open) (v : Source z),
        J.iso.linearEquiv (t, z) v =
          target.linearEquiv z (H.iso.linearEquiv (t, j z) (source.linearEquiv z v)) := by
  let := isFiniteRank_pullback (E := E) j
  let := isFiniteRank_pullback (E := F) j
  obtain ⟨K, hK⟩ := H.exists_pullback j
  let J := K.changeFiberModels source target
  exact ⟨J.val, fun t z v ↦ (J.property t z v).trans
    (congrArg (target.linearEquiv z) (hK t z (source.linearEquiv z v)))⟩

private def RestrictionIsoHomotopy {Base : Type*} [TopologicalSpace Base]
    {E F : Base → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (X W : Set Base)
    {a b : RelativeTriple E F W} (H : IsoHomotopy a b) : Prop :=
  let U : Set X := Subtype.val ⁻¹' W
  let j : C(U, W) := ⟨fun z ↦ ⟨z.val.val, z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let Source := Restrict (Restrict E X) U
  let Target := Restrict (Restrict F X) U
  ∃ (start finish : Iso Source Target) (J : IsoHomotopy start finish),
    (∀ (z : U) (v : Source z), start.linearEquiv z v = a.linearEquiv (j z) v) ∧
    ∀ (t : unitInterval) (z : U) (v : Source z),
      J.iso.linearEquiv (t, z) v = H.iso.linearEquiv (t, j z) v

private theorem exists_restrictionIsoHomotopy {Base : Type*} [TopologicalSpace Base]
    {E F : Base → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (X W : Set Base) {a b : RelativeTriple E F W} (H : IsoHomotopy a b) :
    RestrictionIsoHomotopy X W H := by
  delta RestrictionIsoHomotopy
  intro U j Source Target
  let : IsFiniteRank (Restrict E X) := isFiniteRank_pullback (E := E) (ContinuousMap.subtypeVal X)
  let : IsFiniteRank (Restrict F X) := isFiniteRank_pullback (E := F) (ContinuousMap.subtypeVal X)
  let rankEW : IsFiniteRank (Restrict E W) :=
    isFiniteRank_pullback (E := E) (ContinuousMap.subtypeVal W)
  let rankFW : IsFiniteRank (Restrict F W) :=
    isFiniteRank_pullback (E := F) (ContinuousMap.subtypeVal W)
  let source := restrictionPullbackComparison E X W
  let target := restrictionPullbackComparison F X W
  let start := source.val.trans ((Iso.pullback j a).trans target.val.symm)
  let finish := source.val.trans ((Iso.pullback j b).trans target.val.symm)
  let addSource (z : U) : AddCommGroup (Source z) := inferInstanceAs (AddCommGroup (E z.val.val))
  let moduleSource (z : U) : Module ℂ (Source z) := inferInstanceAs (Module ℂ (E z.val.val))
  let addTarget (z : U) : AddCommGroup (Target z) := inferInstanceAs (AddCommGroup (F z.val.val))
  let moduleTarget (z : U) : Module ℂ (Target z) := inferInstanceAs (Module ℂ (F z.val.val))
  obtain ⟨J, hJ⟩ := @IsoHomotopy.exists_pullback_changeFiberModels W U _ _
    (Restrict E W) (Restrict F W) Source Target _ _ _ _
    addSource moduleSource addTarget moduleTarget _ _ _ _
    rankEW rankFW a b H j source.val target.val.symm
  refine ⟨start, finish, J, ?_, ?_⟩
  · intro z v
    exact compose_fiber_values (source.val.linearEquiv z).toFun
      (target.val.symm.linearEquiv z).toFun (a.linearEquiv (j z)).toFun v _
      (source.property.1 z v) (target.property.2 z _) rfl
  · intro t z v
    exact (hJ t z v).trans (compose_fiber_values (source.val.linearEquiv z).toFun
      (target.val.symm.linearEquiv z).toFun (H.iso.linearEquiv (t, j z)).toFun v _
      (source.property.1 z v) (target.property.2 z _) rfl)

private theorem equivariant_fiber_values_of_cover
    {Base Act : Type*} {E F : Base → Type*}
    (move : Act → Base → Base)
    (source : ∀ g x, E x → E (move g x)) (target : ∀ g x, F x → F (move g x))
    (U V : Set Base) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (stableU : ∀ g x, x ∈ U → move g x ∈ U) (stableV : ∀ g x, x ∈ V → move g x ∈ V)
    (global : ∀ (_t : unitInterval) x, E x → F x)
    (inside : ∀ (_t : unitInterval) (x : U), E x → F x) (outside : ∀ (x : V), E x → F x)
    (hInside : ∀ t (x : U) v, global t x v = inside t x v)
    (hOutside : ∀ t (x : V) v, global t x v = outside x v)
    (eqInside : ∀ t g (x : U) v,
      inside t ⟨move g x, stableU g x x.property⟩ (source g x v) =
        target g x (inside t x v))
    (eqOutside : ∀ g (x : V) v,
      outside ⟨move g x, stableV g x x.property⟩ (source g x v) =
        target g x (outside x v)) :
    ∀ t g x v, global t (move g x) (source g x v) = target g x (global t x v) := by
  intro t g x v
  rcases cover x with hx | hx
  · exact map_eq_of_fiber_values (target g x) (hInside t ⟨x, hx⟩ v)
      (hInside t ⟨move g x, stableU g x hx⟩ (source g x v)) (eqInside t g ⟨x, hx⟩ v)
  · exact map_eq_of_fiber_values (target g x) (hOutside t ⟨x, hx⟩ v)
      (hOutside t ⟨move g x, stableV g x hx⟩ (source g x v)) (eqOutside g ⟨x, hx⟩ v)

private theorem CompactSupportTriple.equivariant_of_boundary_values
    {Base Act : Type*} [TopologicalSpace Base] [TopologicalSpace Act] [Group Act]
    [IsTopologicalGroup Act] [MulAction Act Base] [ContinuousSMul Act Base]
    {E F : Base → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (b : CompactSupportTriple E F) (ρE : EquivariantStructure Act E)
    (ρF : EquivariantStructure Act F)
    (invariant : ∀ g : Act, ∀ x : Base, g • x ∈ b.control ↔ x ∈ b.control)
    (value : ∀ x : (b.controlᶜ : Set Base), E x → F x)
    (hvalue : ∀ x v, value x v = b.boundary.linearEquiv x v)
    (hIntertwines : ∀ (g : Act) (x : (b.controlᶜ : Set Base)) (v : E x),
      value ⟨g • x.val, fun hx ↦ x.property ((invariant g x.val).mp hx)⟩ (ρE.linearMap g x.val v) =
        ρF.linearMap g x.val (value x v)) : b.IsEquivariant ρE ρF := by
  refine ⟨invariant, ?_⟩
  intro g x v
  exact (hvalue _ _).symm.trans
    ((hIntertwines g x v).trans (congrArg (ρF.linearMap g x.val) (hvalue x v)))

private theorem exists_equivariantHomotopy_on_terminal_control
    {Base Act : Type*} [TopologicalSpace Base] [TopologicalSpace Act] [Group Act]
    [IsTopologicalGroup Act] [MulAction Act Base] [ContinuousSMul Act Base]
    {E F : Base → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (a b : CompactSupportTriple E F) (ρE : EquivariantStructure Act E)
    (ρF : EquivariantStructure Act F) (h : a.control ⊆ b.control)
    (invariant : ∀ g : Act, ∀ x : Base, g • x ∈ b.control ↔ x ∈ b.control)
    (H : IsoHomotopy (a.enlarge b.control b.isCompact_control h).boundary b.boundary)
    (hIntertwines : ∀ (t : unitInterval) (g : Act) (x : (b.controlᶜ : Set Base)) (v : E x),
      H.iso.linearEquiv (t, ⟨g • x.val, fun hx ↦ x.property ((invariant g x.val).mp hx)⟩)
          (ρE.linearMap g x.val v) = ρF.linearMap g x.val (H.iso.linearEquiv (t, x) v)) :
    ∃ K : CompactSupportTriple.EquivariantHomotopy ρE ρF a b, K.control = b.control := by
  exact ⟨{ control := b.control
           isCompact_control := b.isCompact_control
           invariant_control := invariant
           left_control := h
           right_control := Set.Subset.rfl
           homotopy := {
             iso := H.iso
             map_zero := H.map_zero
             map_one := fun z v ↦ (H.map_one z v).trans
               (b.enlarge_apply b.control b.isCompact_control Set.Subset.rfl z v).symm }
           intertwines := hIntertwines }, rfl⟩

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

omit hT hSC [IsTopologicalGroup G] hG hGC hGT [ContinuousSMul G M] in
private theorem cotangent_relative_control_isInvariant
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = h.length x ξ)
    (L : Set M) (hLi : ∀ (g : G) x, g • x ∈ L ↔ x ∈ L) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    (∀ (g : G) (z : CotangentTotalSpace (n := n) (M := M)), (g • z).snd = 0 ↔ z.snd = 0) ∧
    (∀ (g : G) (z : CotangentTotalSpace (n := n) (M := M)),
      g • z ∈ cotangentZeroSection '' L ↔ z ∈ cotangentZeroSection '' L) := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  have hzero (g : G) (z : CotangentTotalSpace (n := n) (M := M)) :
      (g • z).snd = 0 ↔ z.snd = 0 := by
    rw [← h.length_eq_zero_iff (g • z).proj (g • z).snd,
      ← h.length_eq_zero_iff z.proj z.snd]
    exact congrArg (fun r : ℝ ↦ r = 0) (hInv g z.proj z.snd) ▸ Iff.rfl
  refine ⟨hzero, ?_⟩
  intro g z
  exact (mem_cotangentZeroSection_image_iff L (g • z)).trans
    ((and_congr (hLi g z.proj) (hzero g z)).trans (mem_cotangentZeroSection_image_iff L z).symm)

include hM hT hSC hE hF hG hGC hGT hAction hσE hσF

private def relativePuncturedSmoothing
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = h.length x ξ)
    (K L : Set M) (hK : IsCompact K) (hKL : K ⊆ interior L)
    (c : ∀ x, E x →L[ℂ] F x)
    (hc : IsSmoothBundleMap (n := n) (r := r) (q := q) (fun x ↦ (c x).toLinearMap))
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.control = cotangentZeroSection '' K)
    (hhom : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
        ∀ (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ)
          (htξ : (⟨x, t • ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ),
          a.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ =
            a.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩)
    (hac : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M), x ∉ K → ∀ (ξ : CotangentFiber (n := n) x)
        (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ) (v : E x),
        a.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = c x v)
    (haEq : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      a.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)))
    (χ : M → ℝ)
    (hχsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχK : tsupport χ ⊆ Kᶜ) (hχL : ∀ x ∉ L, χ x = 1)
    (hχbounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχinv : ∀ (g : G) (x : M), χ (g • x) = χ x) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    let hsub : a.control ⊆ cotangentZeroSet := by
      rw [ha]
      rintro _ ⟨x, _, rfl⟩
      rfl
    PLift (HasEquivariantRelativeHomogeneousSmoothing IG σE σF L c
      (a.boundary.restrictTo (Set.compl_subset_compl.mpr hsub))) :=
  letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
  letI : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  letI : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let CT := CotangentTotalSpace (n := n) (M := M)
  let p : C(CT, M) := cotangentProjection (n := n) (M := M)
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let : TopologicalSpace (TotalSpace Unit E') := inferInstance
  let : TopologicalSpace (TotalSpace Unit F') := inferInstance
  have hsub : a.control ⊆ cotangentZeroSet := by
    rw [ha]
    rintro _ ⟨x, _, rfl⟩
    rfl
  let α : RelativeTriple E' F' cotangentZeroSetᶜ :=
    a.boundary.restrictTo (Set.compl_subset_compl.mpr hsub)
  have hα (z : (cotangentZeroSetᶜ : Set CT)) (v : E z.val.proj) :
      α.linearEquiv z v =
        a.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (hsub hz)⟩ v :=
    Iso.restrictTo_apply (E := E') (F := F') a.boundary
      (Set.compl_subset_compl.mpr hsub) z v
  @PLift.up (HasEquivariantRelativeHomogeneousSmoothing IG σE σF L c α)
    (exists_equivariant_smooth_homogeneous_boundary_relative IG σE σF hσE hσF
      h hInv K L hK hKL c hc α
      (by
        intro x ξ hξ t ht v
        exact (hα ⟨⟨x, t • ξ⟩, smul_ne_zero ht.ne' hξ⟩ v).trans
          ((congrArg (fun (e : E x ≃ₗ[ℂ] F x) ↦ e v) (hhom x ξ t ht _ _)).trans
            (hα ⟨⟨x, ξ⟩, hξ⟩ v).symm))
      (by
        intro x hx ξ hξ v
        exact (hα ⟨⟨x, ξ⟩, hξ⟩ v).trans (hac x hx ξ _ v))
      (by
        intro g z hz hgz v
        exact (hα ⟨g • z, hgz⟩ (σE.linearMap g z.proj v)).trans
          ((haEq.boundary_intertwines g ⟨z, fun h ↦ hz (hsub h)⟩ v).trans
            (congrArg (σF.linearMap g z.proj) (hα ⟨z, hz⟩ v).symm)))
      χ hχsmooth hχK hχL hχbounds hχinv)

/-- The smoothed symbol and the original triple are joined over one compact control. -/
def HasEquivariantRelativeHomogeneousTripleSmoothing
    (L : Set M)
    (c : ∀ x, E x →L[ℂ] F x)
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
      IsEllipticGlobalSymbol E F s.val ∧
      (∀ (x : M), x ∉ L → ∀ ξ : CotangentFiber (n := n) x, s.val x ξ = c x) ∧
      ∃ b : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F),
        b.control = cotangentZeroSection '' L ∧
        (∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
          (v : E z.val.proj), b.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v) ∧
        b.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
        ∃ H : CompactSupportTriple.EquivariantHomotopy
            (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
            (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b,
          H.control = cotangentZeroSection '' L

-- Canonical reassociation compares the same three dependent pullbacks throughout the cylinder.
omit hGT in
/-- Relative smoothing retains the original raw triple class, including exterior zero fibers. -/
theorem exists_equivariant_smooth_homogeneous_triple_relative
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = h.length x ξ)
    (K L : Set M) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hLi : ∀ (g : G) (x : M), g • x ∈ L ↔ x ∈ L)
    (c : ∀ x, E x →L[ℂ] F x)
    (hc : IsSmoothBundleMap (n := n) (r := r) (q := q) (fun x ↦ (c x).toLinearMap))
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.control = cotangentZeroSection '' K)
    (hhom : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
        ∀ (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ)
          (htξ : (⟨x, t • ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ),
          a.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ =
            a.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩)
    (hac : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      ∀ (x : M), x ∉ K → ∀ (ξ : CotangentFiber (n := n) x)
        (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ) (v : E x),
        a.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = c x v)
    (haEq : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      a.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)))
    (χ : M → ℝ)
    (hχsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχK : tsupport χ ⊆ Kᶜ) (hχL : ∀ x ∉ L, χ x = 1)
    (hχbounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχinv : ∀ (g : G) (x : M), χ (g • x) = χ x) :
    HasEquivariantRelativeHomogeneousTripleSmoothing IG σE σF L c a := by
  delta HasEquivariantRelativeHomogeneousTripleSmoothing
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let CT := CotangentTotalSpace (n := n) (M := M)
  let p : C(CT, M) := cotangentProjection (n := n) (M := M)
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let addE' (z : CT) : AddCommGroup (E' z) := inferInstanceAs (AddCommGroup (E z.proj))
  let addF' (z : CT) : AddCommGroup (F' z) := inferInstanceAs (AddCommGroup (F z.proj))
  let moduleE' (z : CT) : Module ℂ (E' z) := inferInstanceAs (Module ℂ (E z.proj))
  let moduleF' (z : CT) : Module ℂ (F' z) := inferInstanceAs (Module ℂ (F z.proj))
  let topologyE' : TopologicalSpace (TotalSpace Unit E') :=
    Pullback.TotalSpace.topologicalSpace Unit E p
  let topologyF' : TopologicalSpace (TotalSpace Unit F') :=
    Pullback.TotalSpace.topologicalSpace Unit F p
  let rankE' : IsFiniteRank E' := @isFiniteRank_pullback CT M _ _ E _ _ _ p inferInstance
  let rankF' : IsFiniteRank F' := @isFiniteRank_pullback CT M _ _ F _ _ _ p inferInstance
  have hsub : a.control ⊆ cotangentZeroSet := by
    rw [ha]
    rintro _ ⟨x, _, rfl⟩
    rfl
  let α : RelativeTriple E' F' cotangentZeroSetᶜ :=
    a.boundary.restrictTo (Set.compl_subset_compl.mpr hsub)
  have hα (z : (cotangentZeroSetᶜ : Set CT)) (v : E z.val.proj) :
      α.linearEquiv z v =
        a.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (hsub hz)⟩ v :=
    Iso.restrictTo_apply (E := E') (F := F') a.boundary
      (Set.compl_subset_compl.mpr hsub) z v
  let smoothing := (relativePuncturedSmoothing IG σE σF hσE hσF
    h hInv K L hK hKL c hc a ha hhom hac haEq χ hχsmooth hχK hχL hχbounds hχinv).down
  let s := smoothing.choose
  have hs := smoothing.choose_spec.1
  have hsc := smoothing.choose_spec.2.1
  have boundary := smoothing.choose_spec.2.2
  let β := boundary.choose
  have hβ := boundary.choose_spec.1
  let H := boundary.choose_spec.2.choose
  have hH := boundary.choose_spec.2.choose_spec.1
  have hHEq := boundary.choose_spec.2.choose_spec.2
  let Z : Set CT := cotangentZeroSection '' L
  have hZ : IsCompact Z := hL.image continuous_cotangentZeroSection
  have haZ : a.control ⊆ Z := by
    rw [ha]
    exact Set.image_mono (hKL.trans interior_subset)
  let X : Opens CT := ⟨Zᶜ, hZ.isClosed.isOpen_compl⟩
  let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
  let iX : C(X, CT) := ContinuousMap.subtypeVal (X : Set CT)
  let EX := (iX : X → CT) *ᵖ E'
  let FX := (iX : X → CT) *ᵖ F'
  let addEX : ∀ x : X, AddCommGroup (EX x) := fun x ↦
    inferInstanceAs (AddCommGroup (E x.val.proj))
  let addFX : ∀ x : X, AddCommGroup (FX x) := fun x ↦
    inferInstanceAs (AddCommGroup (F x.val.proj))
  let moduleEX : ∀ x : X, Module ℂ (EX x) := fun x ↦
    inferInstanceAs (Module ℂ (E x.val.proj))
  let moduleFX : ∀ x : X, Module ℂ (FX x) := fun x ↦
    inferInstanceAs (Module ℂ (F x.val.proj))
  let topologyEX : TopologicalSpace (TotalSpace Unit EX) :=
    @Pullback.TotalSpace.topologicalSpace _ Unit E' _ iX _ topologyE'
  let topologyFX : TopologicalSpace (TotalSpace Unit FX) :=
    @Pullback.TotalSpace.topologicalSpace _ Unit F' _ iX _ topologyF'
  let rankEX : IsFiniteRank EX :=
    @isFiniteRank_pullback X CT _ _ E' addE' moduleE' topologyE' iX rankE'
  let rankFX : IsFiniteRank FX :=
    @isFiniteRank_pullback X CT _ _ F' addF' moduleF' topologyF' iX rankF'
  let aL := a.enlarge Z hZ haZ
  have hEnlarge (z : X) (v : E z.val.proj) :
      aL.boundary.linearEquiv z v =
        a.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (haZ hz)⟩ v :=
    a.enlarge_apply Z hZ haZ z v
  let U : Opens X := ⟨Subtype.val ⁻¹' (W : Set CT),
    W.isOpen.preimage continuous_subtype_val⟩
  let V : Opens X := ⟨(p.comp iX) ⁻¹' Lᶜ,
    hL.isClosed.isOpen_compl.preimage (p.comp iX).continuous⟩
  have hcover : (U : Set X) ∪ (V : Set X) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z.val.snd = 0
    · right
      intro hzL
      apply z.property
      exact (mem_cotangentZeroSection_image_iff L z.val).mpr ⟨hzL, hz⟩
    · exact Or.inl hz
  let j : C(U, W) := ⟨fun z ↦ ⟨z.val.val, z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have transported := @exists_restrictionIsoHomotopy CT _ E' F' addE' moduleE' addF' moduleF'
    topologyE' topologyF' rankE' rankF' (X : Set CT) (W : Set CT) α β H
  obtain ⟨aU, bU, J', hTransportStart, hJ'⟩ := transported
  have haU (z : U) (v : E z.val.val.proj) :
      aU.linearEquiv z v = aL.boundary.linearEquiv z.val v :=
    (hTransportStart z v).trans ((hα (j z) v).trans (hEnlarge z.val v).symm)
  have hfix (t : unitInterval) (z : U) (hz : z.val ∈ V)
      (v : E z.val.val.proj) :
      J'.iso.linearEquiv (t, z) v = aL.boundary.linearEquiv z.val v := by
    have hzK : z.val.val.proj ∉ K := fun hk ↦ hz (interior_subset (hKL hk))
    exact (hJ' t z v).trans ((hH t (j z) hz v).trans
      ((hEnlarge z.val v).trans (hac _ hzK _ _ v)).symm)
  -- Extend every time slice across exterior zero covectors, with one compact control.
  have extension := @IsoHomotopy.exists_extension_of_fixed_overlap
    (X := X) (E := EX) (F := FX) _
    addEX moduleEX topologyEX rankEX addFX moduleFX topologyFX rankFX
    U V hcover aL.boundary aU bU J' haU hfix
  obtain ⟨bL, Jfull, hGU, hGV⟩ := extension
  let b : CompactSupportTriple E' F' :=
    { control := Z
      isCompact_control := hZ
      boundary := bL }
  have hinvariant := cotangent_relative_control_isInvariant IG h hInv L hLi
  have hzero := hinvariant.1
  have hZInv := hinvariant.2
  have haLEq := haEq.enlarge Z hZ haZ hZInv
  let move (g : G) (z : X) : X := ⟨g • z.val, fun hz ↦ z.property ((hZInv g z.val).mp hz)⟩
  have cover (z : X) : z ∈ U ∨ z ∈ V := Set.eq_univ_iff_forall.mp hcover z
  have stableU (g : G) (z : X) (hz : z ∈ U) : move g z ∈ U :=
    fun hg ↦ hz ((hzero g z.val).mp hg)
  have stableV (g : G) (z : X) (hz : z ∈ V) : move g z ∈ V :=
    fun hg ↦ hz ((hLi g z.val.proj).mp hg)
  have hJEquiv := equivariant_fiber_values_of_cover (E := EX) (F := FX) move
    (fun g z ↦ (σE.linearMap g z.val.proj).toFun) (fun g z ↦ (σF.linearMap g z.val.proj).toFun)
    (U : Set X) (V : Set X) cover stableU stableV
    (fun t z ↦ (Jfull.iso.linearEquiv (t, z)).toFun)
    (fun t z ↦ (H.iso.linearEquiv (t, j z)).toFun)
    (fun z ↦ (aL.boundary.linearEquiv z.val).toFun)
    (fun t z v ↦ (hGU t z v).trans (hJ' t z v)) hGV
    (fun t g z v ↦ hHEq t g z.val.val z.property (stableU g z.val z.property) v)
    (fun g z v ↦ haLEq.boundary_intertwines g z.val v)
  have hbEq := b.equivariant_of_boundary_values
    (σE.pullback p (fun _ _ ↦ rfl)) (σF.pullback p (fun _ _ ↦ rfl)) hZInv
    (fun z v ↦ Jfull.iso.linearEquiv (1, z) v) Jfull.map_one (hJEquiv 1)
  refine ⟨s, hs, hsc, b, rfl, ?_, hbEq, ?_⟩
  · intro z v
    by_cases hz : z.val.snd = 0
    · have hzV : (z : X) ∈ V := notMem_base_of_zero_covector L z.val z.property hz
      have hzK : z.val.proj ∉ K := fun hk ↦ hzV (interior_subset (hKL hk))
      have hpath := (Jfull.map_one z v).symm.trans (hGV 1 ⟨z, hzV⟩ v)
      have hboundary := hEnlarge (z : X) v
      have hfixed := hac z.val.proj hzK z.val.snd (fun hz' ↦ z.property (haZ hz')) v
      have hsymbol := congrArg (fun f : E z.val.proj →L[ℂ] F z.val.proj ↦ f v)
        (hsc z.val.proj hzV z.val.snd)
      exact hpath.trans (hboundary.trans (hfixed.trans hsymbol.symm))
    · let zU : U := ⟨z, hz⟩
      exact (Jfull.map_one z v).symm.trans ((hGU 1 zU v).trans
        ((hJ' 1 zU v).trans ((H.map_one (j zU) v).trans (hβ (j zU) v))))
  · exact exists_equivariantHomotopy_on_terminal_control a b
      (σE.pullback p (fun _ _ ↦ rfl)) (σF.pullback p (fun _ _ ↦ rfl)) haZ hZInv Jfull hJEquiv

end AtiyahSinger.ComplexBundle
