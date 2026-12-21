/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CotangentOpenRestriction
public import LeanPool.AtiyahSinger.Analysis.CotangentRestrictionTransport
public import LeanPool.AtiyahSinger.Analysis.EquivariantAnalyticIndexRestriction
public import LeanPool.AtiyahSinger.Analysis.EquivariantIndexExcision
public import LeanPool.AtiyahSinger.Analysis.EquivariantIndexProduct
public import LeanPool.AtiyahSinger.Analysis.EquivariantOpenIndexRestriction
public import LeanPool.AtiyahSinger.Analysis.SphereNativePoleIndex
public import LeanPool.AtiyahSinger.Analysis.SphereTangentIndex
public import LeanPool.AtiyahSinger.Analysis.SphereCotangentPoleClass
public import LeanPool.AtiyahSinger.Analysis.OrthogonalPoleCotangentSource
public import LeanPool.AtiyahSinger.Geometry.SphereProductCotangentCoordinates
public import LeanPool.AtiyahSinger.Topology.EquivariantDifferentGroupOpen
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenActionTransport
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenRestriction
public import LeanPool.AtiyahSinger.Topology.OrthogonalBottDirectSum

/-!
# Orthogonal pole indices and the genuine compact product

Public module ID: M0845.

AR04: ASI I Proposition (4.4), pp.504--505, uses the common Euclidean open
subset of a sphere and a product of spheres. The two compact manifolds are
not identified. The product value below is the original full analytic index
on the actual product of the native spheres, after the original cotangent
external product. Its factors are exactly the original pole classes transported
by their prescribed round musical maps.

Excision compares the two compact environments. The pullbacks of their
round metrics to the same Euclidean base need not agree. A proper homotopy
through positive definite fiber maps identifies the two corresponding
cotangent classes before analytic excision is applied. The unchanged graded
Bott direct-sum comparison and the actual ordered block inclusion are used.
The subsequent equality with the representation external product is AR03
on this genuine compact product, including zero-dimensional factors.

Sources: ASI I (2.6), p.494; excision B1, p.502; Proposition (4.4), pp.504--505;
and different-group multiplicativity, section 9, pp.526--529. SG III.13.4--5,
pp.248--250, supplies the analytic excision and product mechanisms. Exact
musical, native-action and coordinate comparisons are project supplements.
The common-open comparison below retains these exact classes and maps.
No normalization theorem or final Atiyah--Singer theorem is an input to this
binary index comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereTangent continuousSMul_orthogonalSphereCotangent
  t2Space_cotangent locallyCompactSpace_cotangent compactSpace_orthogonalGroup

/-- The original musical pole class transported to the native smooth cotangent action. -/
def orthogonalSphereNativePoleClass (r : ℕ) (atInfinity : Bool) :
    letI := lieGroup_orthogonalGroup r
    letI := smoothCotangentMulAction (n := r)
      (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
      𝓘(ℝ, OrthogonalGroupModel r)
    letI := (smoothCotangentMulAction (n := r)
      (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
      𝓘(ℝ, OrthogonalGroupModel r)).toSMul
    letI := contMDiffSMul_smoothCotangent (n := r)
      (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
      𝓘(ℝ, OrthogonalGroupModel r)
    letI : ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
        (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
        (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞
    EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
      (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) := by
  let u := orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r atInfinity 1)
  letI := lieGroup_orthogonalGroup r
  have hLift := orthogonalSphereSmoothCotangentAction_eq r
  letI := smoothCotangentMulAction (n := r)
    (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
    𝓘(ℝ, OrthogonalGroupModel r)
  letI := (smoothCotangentMulAction (n := r)
    (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
    𝓘(ℝ, OrthogonalGroupModel r)).toSMul
  letI := contMDiffSMul_smoothCotangent (n := r)
    (G := Matrix.orthogonalGroup (Fin r) ℝ) (M := OrthogonalSphere r)
    𝓘(ℝ, OrthogonalGroupModel r)
  letI : ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
      (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
      (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞
  exact kActionTransport _ _ (continuousSMul_orthogonalSphereCotangent r)
    inferInstance hLift.symm u

private theorem kActionTransport_eq_openPushforward
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousSMul G X]
    (A B : MulAction G Y) (hA : letI := A; ContinuousSMul G Y)
    (hB : letI := B; ContinuousSMul G Y) (h : A = B)
    (j : C(X, Y)) (hj : Topology.IsOpenEmbedding j)
    (heA : letI := A; ∀ (g : G) (x : X), j (g • x) = g • j x)
    (heB : letI := B; ∀ (g : G) (x : X), j (g • x) = g • j x)
    (b : EquivariantSupportTripleKZero G X)
    (v : letI := A; letI := hA; EquivariantSupportTripleKZero G Y)
    (hv : v = (letI := A; letI := hA; equivariantSupportTripleKZeroOpenPushforward j hj heA b)) :
    kActionTransport A B hA hB h v =
      (letI := B; letI := hB; equivariantSupportTripleKZeroOpenPushforward j hj heB b) := by
  cases h
  exact hv

/-- The native cotangent action intertwines the specified pole chart. -/
theorem orthogonalSphereNativePoleChartEquivariant (r : ℕ) (atInfinity : Bool) :
    letI := lieGroup_orthogonalGroup r
    letI := smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)
    letI := (smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)).toSMul
    ∀ (a : Matrix.orthogonalGroup (Fin r) ℝ) (z : EuclideanSpace ℂ (Fin r)),
      orthogonalSphereCotangentChart r atInfinity
        (orthogonalComplexificationRepresentation r a z) =
        a • orthogonalSphereCotangentChart r atInfinity z := by
  let := lieGroup_orthogonalGroup r
  let A := smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
    (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)
  let := A
  let := A.toSMul
  intro a z
  change orthogonalSphereCotangentChart r atInfinity
        (orthogonalComplexificationRepresentation r a z) =
    A.smul a (orthogonalSphereCotangentChart r atInfinity z)
  have hA : A = orthogonalSphereCotangentMulAction r := orthogonalSphereSmoothCotangentAction_eq r
  exact (orthogonalSphereCotangentChart_equivariant r atInfinity a z).trans
    (congrArg (fun action : MulAction (Matrix.orthogonalGroup (Fin r) ℝ)
      (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) ↦
        action.smul a (orthogonalSphereCotangentChart r atInfinity z)) hA.symm)

/-- The transported original musical class is the same native open extension of the Bott class. -/
theorem orthogonalSphereNativePoleClass_eq_openPushforward (r : ℕ) (atInfinity : Bool) :
    letI := lieGroup_orthogonalGroup r
    letI := smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)
    letI := (smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)).toSMul
    letI := contMDiffSMul_smoothCotangent (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)
    letI : ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
        (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
        (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞
    orthogonalSphereNativePoleClass r atInfinity =
      equivariantSupportTripleKZeroOpenPushforward (orthogonalSphereCotangentChart r atInfinity)
        (orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity)
        (orthogonalSphereNativePoleChartEquivariant r atInfinity)
        (equivariantExteriorBottClass (orthogonalComplexification_unitary r)) := by
  let := lieGroup_orthogonalGroup r
  let A := smoothCotangentMulAction (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
    (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)
  let := A
  let := A.toSMul
  let := contMDiffSMul_smoothCotangent (n := r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
    (M := OrthogonalSphere r) 𝓘(ℝ, OrthogonalGroupModel r)
  let hA : ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)
      (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
      (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞
  let := hA
  exact kActionTransport_eq_openPushforward (orthogonalSphereCotangentMulAction r) A
    (continuousSMul_orthogonalSphereCotangent r) hA
    (orthogonalSphereSmoothCotangentAction_eq r).symm
    (orthogonalSphereCotangentChart r atInfinity)
    (orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity)
    (orthogonalSphereCotangentChart_equivariant r atInfinity)
    (orthogonalSphereNativePoleChartEquivariant r atInfinity)
    (equivariantExteriorBottClass (orthogonalComplexification_unitary r))
    (orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r atInfinity 1))
    (orthogonalSphereMusicalKMap_polePushforward r atInfinity)

/-- The actual index of the original two pole classes on the compact product of spheres. -/
def orthogonalSphereProductPoleIndex (p q : ℕ) (atInfinity : Bool) :
    RepresentationGrothendieckGroup
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) := by
  letI := lieGroup_orthogonalGroup p
  letI := lieGroup_orthogonalGroup q
  letI := compactSpace_orthogonalGroup p
  letI := compactSpace_orthogonalGroup q
  letI : MeasurableSpace (Matrix.orthogonalGroup (Fin p) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin p) ℝ)
  letI : BorelSpace (Matrix.orthogonalGroup (Fin p) ℝ) := ⟨rfl⟩
  letI : MeasurableSpace (Matrix.orthogonalGroup (Fin q) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin q) ℝ)
  letI : BorelSpace (Matrix.orthogonalGroup (Fin q) ℝ) := ⟨rfl⟩
  letI : MeasurableSpace (OrthogonalSphere p) := borel (OrthogonalSphere p)
  letI : BorelSpace (OrthogonalSphere p) := ⟨rfl⟩
  letI : MeasurableSpace (OrthogonalSphere q) := borel (OrthogonalSphere q)
  letI : BorelSpace (OrthogonalSphere q) := ⟨rfl⟩
  letI : ChartedSpace (OrthogonalGroupModel p × OrthogonalGroupModel q)
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) :=
    prodChartedSpace (OrthogonalGroupModel p) (Matrix.orthogonalGroup (Fin p) ℝ)
      (OrthogonalGroupModel q) (Matrix.orthogonalGroup (Fin q) ℝ)
  letI : LieGroup 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q) ∞
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
      (I := 𝓘(ℝ, OrthogonalGroupModel p)) (I' := 𝓘(ℝ, OrthogonalGroupModel q))
  -- Retain the separate original sphere actions in the specified product atlas.
  letI : MulAction
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere p) :=
    MulAction.compHom _ (ContinuousMonoidHom.fst
      (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)).toMonoidHom
  letI : SMul
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere p) :=
    (MulAction.compHom (OrthogonalSphere p) (ContinuousMonoidHom.fst
      (Matrix.orthogonalGroup (Fin p) ℝ)
      (Matrix.orthogonalGroup (Fin q) ℝ)).toMonoidHom).toSMul
  letI : ContinuousSMul
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere p) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst
      (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)).continuous
  letI : MulAction
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere q) :=
    MulAction.compHom _ (ContinuousMonoidHom.snd
      (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)).toMonoidHom
  letI : SMul
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere q) :=
    (MulAction.compHom (OrthogonalSphere q) (ContinuousMonoidHom.snd
      (Matrix.orthogonalGroup (Fin p) ℝ)
      (Matrix.orthogonalGroup (Fin q) ℝ)).toMonoidHom).toSMul
  letI : ContinuousSMul
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere q) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd
      (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)).continuous
  letI := euclideanProductChartedSpace (n := p) (m := q)
    (OrthogonalSphere p) (OrthogonalSphere q)
  letI := isManifold_euclideanProductChartedSpace (n := p) (m := q)
    (OrthogonalSphere p) (OrthogonalSphere q)
  letI := contMDiffSMul_euclideanProduct (n := p) (m := q)
    (VG := OrthogonalGroupModel p) (VH := OrthogonalGroupModel q)
    (G := Matrix.orthogonalGroup (Fin p) ℝ) (H := Matrix.orthogonalGroup (Fin q) ℝ)
    (OrthogonalSphere p) (OrthogonalSphere q)
  letI : MeasurableSpace
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
  letI : BorelSpace
      (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) := ⟨rfl⟩
  letI : MeasurableSpace (OrthogonalSphere p × OrthogonalSphere q) :=
    borel (OrthogonalSphere p × OrthogonalSphere q)
  letI : BorelSpace (OrthogonalSphere p × OrthogonalSphere q) := ⟨rfl⟩
  -- This is the actual AR03 cotangent product and the actual product-manifold index.
  exact equivariantAnalyticIndexMap (n := p + q)
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q)
    (G := Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
    (M := OrthogonalSphere p × OrthogonalSphere q)
    (equivariantCotangentKZeroExternalProduct (n := p) (m := q)
      (VG := OrthogonalGroupModel p) (VH := OrthogonalGroupModel q)
      (orthogonalSphereNativePoleClass p atInfinity) (orthogonalSphereNativePoleClass q atInfinity))

private theorem equivariantOpenPushforward_three
    {G X Y Z W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    [LocallyCompactSpace Z] [T2Space Z] [LocallyCompactSpace W] [T2Space W]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    [MulAction G Z] [ContinuousSMul G Z] [MulAction G W] [ContinuousSMul G W]
    (e : C(X, Y)) (he : Topology.IsOpenEmbedding e) (heq : ∀ a x, e (a • x) = a • e x)
    (j : C(Y, Z)) (hj : Topology.IsOpenEmbedding j) (hjq : ∀ a y, j (a • y) = a • j y)
    (k : C(Z, W)) (hk : Topology.IsOpenEmbedding k) (hkq : ∀ a z, k (a • z) = a • k z)
    (f : C(X, W)) (hf : Topology.IsOpenEmbedding f) (hfq : ∀ a x, f (a • x) = a • f x)
    (hmaps : k.comp (j.comp e) = f)
    (b : EquivariantSupportTripleKZero G X) (c : EquivariantSupportTripleKZero G Y)
    (d : EquivariantSupportTripleKZero G Z)
    (hfirst : equivariantSupportTripleKZeroOpenPushforward e he heq b = c)
    (hsecond : equivariantSupportTripleKZeroOpenPushforward j hj hjq c = d) :
    equivariantSupportTripleKZeroOpenPushforward f hf hfq b =
      equivariantSupportTripleKZeroOpenPushforward k hk hkq d := by
  have hje : ∀ a x, (j.comp e) (a • x) = a • (j.comp e) x :=
    fun a x ↦ (congrArg j (heq a x)).trans (hjq a (e x))
  have h₁ := DFunLike.congr_fun
    (equivariantSupportTripleKZeroOpenPushforward_functoriality.2 e he heq j hj hjq) b
  have h₂ := DFunLike.congr_fun
    (equivariantSupportTripleKZeroOpenPushforward_functoriality.2
      (j.comp e) (hj.comp he) hje k hk hkq) b
  have h := h₂.trans (congrArg (equivariantSupportTripleKZeroOpenPushforward k hk hkq) h₁)
  change equivariantSupportTripleKZeroOpenPushforward (k.comp (j.comp e)) _ _ b =
    equivariantSupportTripleKZeroOpenPushforward k hk hkq
      (equivariantSupportTripleKZeroOpenPushforward j hj hjq
        (equivariantSupportTripleKZeroOpenPushforward e he heq b)) at h
  rw [hfirst, hsecond] at h
  simpa only [hmaps] using h

section PoleProductActions

attribute [local instance] lieGroup_orthogonalGroup compactSpace_orthogonalGroup

local notation "OG " r:arg => Matrix.orthogonalGroup (Fin r) ℝ
local notation "ER " r:arg => EuclideanSpace ℝ (Fin r)
local notation "CModel " r:arg => EuclideanSpace ℂ (Fin r)
local notation "Sphere " r:arg => OrthogonalSphere r

/-- Canonical Borel measurable structure of the orthogonal group. -/
local instance orthogonalIndexGroupMeasurable (r : ℕ) : MeasurableSpace (OG r) := borel _
local instance orthogonalIndexGroupBorel (r : ℕ) : BorelSpace (OG r) := ⟨rfl⟩
/-- Canonical Borel measurable structure of the sphere. -/
local instance orthogonalIndexSphereMeasurable (r : ℕ) : MeasurableSpace (Sphere r) := borel _
local instance orthogonalIndexSphereBorel (r : ℕ) : BorelSpace (Sphere r) := ⟨rfl⟩
/-- Canonical Borel measurable structure of the product group. -/
local instance orthogonalIndexProductGroupMeasurable (p q :
    ℕ) : MeasurableSpace (OG p × OG q) := borel _
local instance orthogonalIndexProductGroupBorel (p q : ℕ) : BorelSpace (OG p × OG q) := ⟨rfl⟩
/-- Canonical Borel measurable structure of the product sphere. -/
local instance orthogonalIndexProductSphereMeasurable (p q : ℕ) :
    MeasurableSpace (Sphere p × Sphere q) := borel _
local instance orthogonalIndexProductSphereBorel (p q :
    ℕ) : BorelSpace (Sphere p × Sphere q) := ⟨rfl⟩

/-- The ordered product of the two original orthogonal group charts. -/
local instance orthogonalIndexProductGroupChart (p q : ℕ) :
    ChartedSpace (OrthogonalGroupModel p × OrthogonalGroupModel q) (OG p × OG q) :=
  prodChartedSpace (OrthogonalGroupModel p) (OG p) (OrthogonalGroupModel q) (OG q)

local instance orthogonalIndexProductGroupLie (p q : ℕ) :
    LieGroup 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q) ∞ (OG p × OG q) := by
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, OrthogonalGroupModel p)) (I' := 𝓘(ℝ, OrthogonalGroupModel q))

/-- The first projection of the product group acts on its original sphere. -/
local instance orthogonalIndexSphereLeftAction (p q : ℕ) : MulAction (OG p × OG q) (Sphere p) :=
  MulAction.compHom _ (ContinuousMonoidHom.fst (OG p) (OG q)).toMonoidHom
/-- Scalar action. The first projection of the product group acts on its original sphere. -/
local instance orthogonalIndexSphereLeftActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (Sphere p) :=
  (orthogonalIndexSphereLeftAction p q).toSMul

/-- The second projection of the product group acts on its original sphere. -/
local instance orthogonalIndexSphereRightAction (p q : ℕ) : MulAction (OG p × OG q) (Sphere q) :=
  MulAction.compHom _ (ContinuousMonoidHom.snd (OG p) (OG q)).toMonoidHom
/-- Scalar action. The second projection of the product group acts on its original sphere. -/
local instance orthogonalIndexSphereRightActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (Sphere q) :=
  (orthogonalIndexSphereRightAction p q).toSMul

local instance orthogonalIndexSphereLeftContinuous (p q :
    ℕ) : ContinuousSMul (OG p × OG q) (Sphere p) :=
  MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst (OG p) (OG q)).continuous
local instance orthogonalIndexSphereRightContinuous (p q :
    ℕ) : ContinuousSMul (OG p × OG q) (Sphere q) :=
  MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd (OG p) (OG q)).continuous

/-- The concatenated Euclidean atlas on the product of spheres. -/
local instance orthogonalIndexProductSphereChart (p q : ℕ) :
    ChartedSpace (ER (p + q)) (Sphere p × Sphere q) :=
  euclideanProductChartedSpace (n := p) (m := q) (Sphere p) (Sphere q)
local instance orthogonalIndexProductSphereManifold (p q : ℕ) :
    IsManifold (𝓡 (p + q)) ∞ (Sphere p × Sphere q) :=
  isManifold_euclideanProductChartedSpace (n := p) (m := q) (Sphere p) (Sphere q)
local instance orthogonalIndexProductSphereSmooth (p q : ℕ) :
    ContMDiffSMul 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
      (𝓡 (p + q)) ∞ (OG p × OG q) (Sphere p × Sphere q) :=
  contMDiffSMul_euclideanProduct (n := p) (m := q)
    (VG := OrthogonalGroupModel p) (VH := OrthogonalGroupModel q)
    (G := OG p) (H := OG q) (Sphere p) (Sphere q)

private theorem orthogonalIndexBlockSmooth (p q : ℕ) :
    ContMDiff 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
      𝓘(ℝ, OrthogonalGroupModel (p + q)) ∞ (orthogonalDirectSumInclusion p q) := by
  simpa only [modelWithCornersSelf_prod] using orthogonalDirectSumInclusion_smooth p q

/-- The ordered block inclusion acts on the full sphere. -/
local instance orthogonalIndexBlockSphereAction (p q : ℕ) :
    MulAction (OG p × OG q) (Sphere (p + q)) :=
  MulAction.compHom _ (orthogonalDirectSumInclusion p q).toMonoidHom
/-- Scalar action. The ordered block inclusion acts on the full sphere. -/
local instance orthogonalIndexBlockSphereActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (Sphere (p + q)) :=
  (orthogonalIndexBlockSphereAction p q).toSMul

local instance orthogonalIndexBlockSphereContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (Sphere (p + q)) :=
  MulAction.continuousSMul_compHom (orthogonalDirectSumInclusion p q).continuous
local instance orthogonalIndexBlockSphereSmooth (p q : ℕ) :
    ContMDiffSMul 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
      (𝓡 (p + q)) ∞ (OG p × OG q) (Sphere (p + q)) :=
  MulAction.contMDiffSMul_compHom (orthogonalIndexBlockSmooth p q)

/-- The original orthogonal action on its real Euclidean source. -/
local instance orthogonalIndexEuclideanAction (r : ℕ) : MulAction (OG r) (ER r) :=
  orthogonalEuclideanMulAction r
/-- Scalar action. The original orthogonal action on its real Euclidean source. -/
local instance orthogonalIndexEuclideanActionSMul (r : ℕ) :
    SMul (OG r) (ER r) :=
  (orthogonalIndexEuclideanAction r).toSMul

/-- The ordered block inclusion acts on the full real Euclidean source. -/
local instance orthogonalIndexBlockEuclideanAction (p q : ℕ) :
    MulAction (OG p × OG q) (ER (p + q)) :=
  MulAction.compHom _ (orthogonalDirectSumInclusion p q).toMonoidHom
/-- Scalar action. The ordered block inclusion acts on the full real Euclidean source. -/
local instance orthogonalIndexBlockEuclideanActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (ER (p + q)) :=
  (orthogonalIndexBlockEuclideanAction p q).toSMul

local instance orthogonalIndexBlockEuclideanSmooth (p q : ℕ) :
    ContMDiffSMul 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
      (𝓡 (p + q)) ∞ (OG p × OG q) (ER (p + q)) :=
  contMDiffSMul_restrictedOrthogonalEuclidean (p + q)
    (orthogonalDirectSumInclusion p q) (orthogonalIndexBlockSmooth p q)
local instance orthogonalIndexBlockEuclideanContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (ER (p + q)) :=
  ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q))
    (I' := 𝓡 (p + q)) ∞

/-- The ordered block inclusion acts on the full complex Euclidean source. -/
local instance orthogonalIndexBlockComplexAction (p q :
    ℕ) : MulAction (OG p × OG q) (CModel (p + q)) :=
  MulAction.compHom _ (orthogonalDirectSumInclusion p q).toMonoidHom
/-- Scalar action. The ordered block inclusion acts on the full complex Euclidean source. -/
local instance orthogonalIndexBlockComplexActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (CModel (p + q)) :=
  (orthogonalIndexBlockComplexAction p q).toSMul

local instance orthogonalIndexBlockComplexContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CModel (p + q)) :=
  MulAction.continuousSMul_compHom (orthogonalDirectSumInclusion p q).continuous

/-- The native cotangent lift of the block action on the common open source. -/
local instance orthogonalIndexCotangentSourceAction (p q : ℕ) :
    MulAction (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := ER (p + q))) :=
  smoothCotangentMulAction (n := p + q) (G := OG p × OG q)
    (M := ER (p + q)) 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
/-- Scalar action. The native cotangent lift of the block action on the common open source. -/
local instance orthogonalIndexCotangentSourceActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := ER (p + q))) :=
  (orthogonalIndexCotangentSourceAction p q).toSMul

local instance orthogonalIndexCotangentSourceContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := ER (p + q))) := by
  let := contMDiffSMul_smoothCotangent (n := p + q) (G := OG p × OG q)
    (M := ER (p + q)) 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
  exact ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q))
    (I' := (𝓡 (p + q)).prod 𝓘(ℝ, CotangentModel (p + q))) ∞

/-- The native cotangent lift of the block action on the full sphere. -/
local instance orthogonalIndexCotangentSphereAction (p q : ℕ) :
    MulAction (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := Sphere (p + q))) :=
  smoothCotangentMulAction (n := p + q) (G := OG p × OG q)
    (M := Sphere (p + q)) 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
/-- Scalar action. The native cotangent lift of the block action on the full sphere. -/
local instance orthogonalIndexCotangentSphereActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := Sphere (p + q))) :=
  (orthogonalIndexCotangentSphereAction p q).toSMul

local instance orthogonalIndexCotangentSphereContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := Sphere (p + q))) := by
  let := contMDiffSMul_smoothCotangent (n := p + q) (G := OG p × OG q)
    (M := Sphere (p + q)) 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
  exact ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q))
    (I' := (𝓡 (p + q)).prod 𝓘(ℝ, CotangentModel (p + q))) ∞

/-- The native cotangent lift of the product action on the product sphere. -/
local instance orthogonalIndexCotangentProductAction (p q : ℕ) :
    MulAction (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := Sphere p × Sphere q)) :=
  smoothCotangentMulAction (n := p + q) (G := OG p × OG q)
    (M := Sphere p × Sphere q) 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
/-- Scalar action. The native cotangent lift of the product action on the product sphere. -/
local instance orthogonalIndexCotangentProductActionSMul (p q : ℕ) :
    SMul (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := Sphere p × Sphere q)) :=
  (orthogonalIndexCotangentProductAction p q).toSMul

local instance orthogonalIndexCotangentProductContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CotangentTotalSpace (n := p + q) (M := Sphere p × Sphere q)) := by
  let := contMDiffSMul_smoothCotangent (n := p + q) (G := OG p × OG q)
    (M := Sphere p × Sphere q) 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
  exact ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q))
    (I' := (𝓡 (p + q)).prod 𝓘(ℝ, CotangentModel (p + q))) ∞

private theorem orthogonalIndexSpherePoleChartEquivariant (p q : ℕ) (atInfinity : Bool)
    (a : OG p × OG q) (z : CModel (p + q)) :
    orthogonalSphereCotangentChart (p + q) atInfinity (a • z) =
      a • orthogonalSphereCotangentChart (p + q) atInfinity z := by
  let U := orthogonalSpherePoleOpen (p + q) atInfinity
  let f := orthogonalSpherePoleDiffeomorph (p + q) atInfinity
  have hf (g : OG p × OG q) (u : ER (p + q)) :
      (f (g • u) : Sphere (p + q)) = g • (f u : Sphere (p + q)) :=
    orthogonalSpherePoleDiffeomorph_equivariant (p + q) atInfinity
      (orthogonalDirectSumInclusion p q g) u
  let C := euclideanCotangentComplexHomeomorph (p + q)
  have hCi : C.symm (a • z) = a • C.symm z :=
    euclideanCotangentComplexHomeomorph_symm_equivariant (p + q)
      (orthogonalDirectSumInclusion p q) (orthogonalIndexBlockSmooth p q) a z
  change cotangentOpenEmbeddingMap U f (C.symm (a • z)) =
    a • cotangentOpenEmbeddingMap U f (C.symm z)
  exact (congrArg (cotangentOpenEmbeddingMap U f) hCi).trans
    (cotangentOpenEmbeddingMap_equivariant
      (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) U f hf a (C.symm z))

private theorem orthogonalIndexProductPoleChartEquivariant (p q : ℕ) (atInfinity : Bool)
    (a : OG p × OG q) (z : CModel (p + q)) :
    orthogonalSphereProductCotangentChart p q atInfinity (a • z) =
      a • orthogonalSphereProductCotangentChart p q atInfinity z := by
  let U := orthogonalSphereProductPoleOpen p q atInfinity
  let f := orthogonalSphereProductPoleDiffeomorph p q atInfinity
  have hf (g : OG p × OG q) (u : ER (p + q)) :
      (f (g • u) : Sphere p × Sphere q) = g • (f u : Sphere p × Sphere q) :=
    orthogonalSphereProductPoleDiffeomorph_equivariant p q atInfinity g u
  let C := euclideanCotangentComplexHomeomorph (p + q)
  have hCi : C.symm (a • z) = a • C.symm z :=
    euclideanCotangentComplexHomeomorph_symm_equivariant (p + q)
      (orthogonalDirectSumInclusion p q) (orthogonalIndexBlockSmooth p q) a z
  change cotangentOpenEmbeddingMap U f (C.symm (a • z)) =
    a • cotangentOpenEmbeddingMap U f (C.symm z)
  exact (congrArg (cotangentOpenEmbeddingMap U f) hCi).trans
    (cotangentOpenEmbeddingMap_equivariant
      (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) U f hf a (C.symm z))

private def orthogonalIndexBlockBottClass (p q : ℕ) :
    EquivariantSupportTripleKZero (OG p × OG q) (CModel (p + q)) :=
  equivariantSupportTripleKZeroRestrict (orthogonalDirectSumInclusion p q)
    (equivariantExteriorBottClass (orthogonalComplexification_unitary (p + q)))

private def orthogonalIndexRestrictedPoleOpenIndex (p q : ℕ) (atInfinity : Bool) :
    RepresentationGrothendieckGroup (OG p × OG q) :=
  equivariantAnalyticIndexMap (n := p + q) (VG := OrthogonalGroupModel p × OrthogonalGroupModel q)
    (G := OG p × OG q) (M := Sphere (p + q))
    (equivariantSupportTripleKZeroOpenPushforward
      (orthogonalSphereCotangentChart (p + q) atInfinity)
      (orthogonalSphereCotangentChart_isOpenEmbedding (p + q) atInfinity)
      (orthogonalIndexSpherePoleChartEquivariant p q atInfinity)
      (orthogonalIndexBlockBottClass p q))

private def orthogonalIndexProductPoleOpenIndex (p q : ℕ) (atInfinity : Bool) :
    RepresentationGrothendieckGroup (OG p × OG q) :=
  equivariantAnalyticIndexMap (n := p + q) (VG := OrthogonalGroupModel p × OrthogonalGroupModel q)
    (G := OG p × OG q) (M := Sphere p × Sphere q)
    (equivariantSupportTripleKZeroOpenPushforward
      (orthogonalSphereProductCotangentChart p q atInfinity)
      (orthogonalSphereProductCotangentChart_isOpenEmbedding p q atInfinity)
      (orthogonalIndexProductPoleChartEquivariant p q atInfinity)
      (orthogonalIndexBlockBottClass p q))

private theorem orthogonalIndexPoleOpenIndex_eq (p q : ℕ) (atInfinity : Bool) :
    orthogonalIndexRestrictedPoleOpenIndex p q atInfinity =
      orthogonalIndexProductPoleOpenIndex p q atInfinity := by
  classical
  let IG := 𝓘(ℝ, OrthogonalGroupModel p × OrthogonalGroupModel q)
  let φ := orthogonalDirectSumInclusion p q
  have hφ := orthogonalIndexBlockSmooth p q
  let U := orthogonalSpherePoleOpen (p + q) atInfinity
  let V := orthogonalSphereProductPoleOpen p q atInfinity
  let f := orthogonalSpherePoleDiffeomorph (p + q) atInfinity
  let g := orthogonalSphereProductPoleDiffeomorph p q atInfinity
  have hf (a : OG p × OG q) (u : EuclideanSpace ℝ (Fin (p + q))) :
      (f (a • u) : OrthogonalSphere (p + q)) = a • (f u : OrthogonalSphere (p + q)) :=
    orthogonalSpherePoleDiffeomorph_equivariant (p + q) atInfinity (φ a) u
  have hg (a : OG p × OG q) (u : EuclideanSpace ℝ (Fin (p + q))) :
      (g (a • u) : OrthogonalSphere p × OrthogonalSphere q) =
        a • (g u : OrthogonalSphere p × OrthogonalSphere q) :=
    orthogonalSphereProductPoleDiffeomorph_equivariant p q atInfinity a u
  -- Analytic excision will be applied to precisely this common source and these two charts.
  have hex := equivariantAnalyticIndexMap_excision
    (n := p + q) (G := OG p × OG q) (O := EuclideanSpace ℝ (Fin (p + q)))
    (M := OrthogonalSphere (p + q)) (N := OrthogonalSphere p × OrthogonalSphere q)
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) U V f g hf hg
  let C := euclideanCotangentComplexHomeomorph (p + q)
  have hCi (a : OG p × OG q) (z : EuclideanSpace ℂ (Fin (p + q))) :
      C.symm (a • z) = a • C.symm z :=
    euclideanCotangentComplexHomeomorph_symm_equivariant (p + q) φ hφ a z
  have hCe (a : OG p × OG q)
      (w : CotangentTotalSpace (n := p + q) (M := EuclideanSpace ℝ (Fin (p + q)))) :
      C (a • w) = a • C w := by
    apply C.symm.injective
    rw [C.symm_apply_apply, hCi, C.symm_apply_apply]
  let b := equivariantSupportTripleKZeroRestrict φ
    (equivariantExteriorBottClass (orthogonalComplexification_unitary (p + q)))
  let u := equivariantSupportTripleKZeroPullback ⟨C, C.continuous⟩ hCe C.isProperMap b
  have hu : u = equivariantSupportTripleKZeroOpenPushforward ⟨C.symm, C.symm.continuous⟩
      C.symm.isOpenEmbedding hCi b := by
    exact DFunLike.congr_fun
      (equivariantSupportTripleKZeroPullback_eq_openPushforward_symm C hCe hCi) b
  have hindex := DFunLike.congr_fun hex u
  let k₁ := cotangentOpenEmbeddingMap U f
  let k₂ := cotangentOpenEmbeddingMap V g
  have hk₁ := isOpenEmbedding_cotangentOpenEmbeddingMap U f
  have hk₂ := isOpenEmbedding_cotangentOpenEmbeddingMap V g
  have he₁ := cotangentOpenEmbeddingMap_equivariant
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) U f hf
  have he₂ := cotangentOpenEmbeddingMap_equivariant
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) V g hg
  let j₁ := orthogonalSphereCotangentChart (p + q) atInfinity
  let j₂ := orthogonalSphereProductCotangentChart p q atInfinity
  have hj₁ := orthogonalSphereCotangentChart_isOpenEmbedding (p + q) atInfinity
  have hj₂ := orthogonalSphereProductCotangentChart_isOpenEmbedding p q atInfinity
  have hje₁ := orthogonalIndexSpherePoleChartEquivariant p q atInfinity
  have hje₂ := orthogonalIndexProductPoleChartEquivariant p q atInfinity
  have hpush₁ : equivariantCotangentKZeroOpenEmbedding
      (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) U f hf u =
        equivariantSupportTripleKZeroOpenPushforward j₁ hj₁ hje₁ b := by
    change equivariantSupportTripleKZeroOpenPushforward k₁ hk₁ he₁ u = _
    rw [hu]
    exact (DFunLike.congr_fun (equivariantSupportTripleKZeroOpenPushforward_functoriality.2
      ⟨C.symm, C.symm.continuous⟩ C.symm.isOpenEmbedding hCi k₁ hk₁ he₁) b).symm
  have hpush₂ : equivariantCotangentKZeroOpenEmbedding
      (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) V g hg u =
        equivariantSupportTripleKZeroOpenPushforward j₂ hj₂ hje₂ b := by
    change equivariantSupportTripleKZeroOpenPushforward k₂ hk₂ he₂ u = _
    rw [hu]
    exact (DFunLike.congr_fun (equivariantSupportTripleKZeroOpenPushforward_functoriality.2
      ⟨C.symm, C.symm.continuous⟩ C.symm.isOpenEmbedding hCi k₂ hk₂ he₂) b).symm
  let A := equivariantAnalyticIndexMap (n := p + q)
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) (G := OG p × OG q)
    (M := OrthogonalSphere (p + q))
  let B := equivariantAnalyticIndexMap (n := p + q)
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) (G := OG p × OG q)
    (M := OrthogonalSphere p × OrthogonalSphere q)
  have hcommon : A (equivariantSupportTripleKZeroOpenPushforward j₁ hj₁ hje₁ b) =
      B (equivariantSupportTripleKZeroOpenPushforward j₂ hj₂ hje₂ b) := by
    change A (equivariantCotangentKZeroOpenEmbedding
      (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) U f hf u) =
        B (equivariantCotangentKZeroOpenEmbedding
          (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) V g hg u) at hindex
    simpa only [hpush₁, hpush₂] using hindex
  exact hcommon

private theorem orthogonalIndexRestrictedPoleOpenIndex_eq (p q : ℕ) (atInfinity : Bool) :
    representationRestrictionRingHom (orthogonalDirectSumInclusion p q)
      (orthogonalSphereTangentAnalyticIndex (p + q)
        (orthogonalSpherePolePushforward (p + q) atInfinity 1)) =
      orthogonalIndexRestrictedPoleOpenIndex p q atInfinity := by
  classical
  let φ := orthogonalDirectSumInclusion p q
  have hφ := orthogonalIndexBlockSmooth p q
  let j₁ := orthogonalSphereCotangentChart (p + q) atInfinity
  have hj₁ := orthogonalSphereCotangentChart_isOpenEmbedding (p + q) atInfinity
  have hje₁ := orthogonalIndexSpherePoleChartEquivariant p q atInfinity
  let b := orthogonalIndexBlockBottClass p q
  let A := equivariantAnalyticIndexMap (n := p + q)
    (VG := OrthogonalGroupModel p × OrthogonalGroupModel q) (G := OG p × OG q)
    (M := OrthogonalSphere (p + q))
  -- Convert the original pole index once, before applying native group restriction.
  let NA := smoothCotangentMulAction (n := p + q)
    (G := Matrix.orthogonalGroup (Fin (p + q)) ℝ) (M := OrthogonalSphere (p + q))
    𝓘(ℝ, OrthogonalGroupModel (p + q))
  let := NA
  let : SMul (Matrix.orthogonalGroup (Fin (p + q)) ℝ)
      (CotangentTotalSpace (n := p + q) (M := OrthogonalSphere (p + q))) := NA.toSMul
  let := contMDiffSMul_smoothCotangent (n := p + q)
    (G := Matrix.orthogonalGroup (Fin (p + q)) ℝ) (M := OrthogonalSphere (p + q))
    𝓘(ℝ, OrthogonalGroupModel (p + q))
  let : ContinuousSMul (Matrix.orthogonalGroup (Fin (p + q)) ℝ)
      (CotangentTotalSpace (n := p + q) (M := OrthogonalSphere (p + q))) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel (p + q)))
      (I' := (𝓡 (p + q)).prod 𝓘(ℝ, CotangentModel (p + q))) ∞
  have hNative : NA = orthogonalSphereCotangentMulAction (p + q) :=
    orthogonalSphereSmoothCotangentAction_eq (p + q)
  have heNative (a : Matrix.orthogonalGroup (Fin (p + q)) ℝ)
      (z : EuclideanSpace ℂ (Fin (p + q))) :
      j₁ (orthogonalComplexificationRepresentation (p + q) a z) = a • j₁ z := by
    change j₁ (orthogonalComplexificationRepresentation (p + q) a z) = NA.smul a (j₁ z)
    rw [hNative]
    exact orthogonalSphereCotangentChart_equivariant (p + q) atInfinity a z
  have hPole := orthogonalSpherePoleIndex_eq_nativeOpenIndex
    (p + q) atInfinity heNative
  have hrestriction := representationRestriction_equivariantAnalyticIndexMap_openPushforward
    (n := p + q) (M := OrthogonalSphere (p + q))
    (VG := OrthogonalGroupModel (p + q))
    (VH := OrthogonalGroupModel p × OrthogonalGroupModel q) φ hφ j₁ hj₁
    heNative hje₁
    (equivariantExteriorBottClass (orthogonalComplexification_unitary (p + q)))
  have hleft : representationRestrictionRingHom φ
      (orthogonalSphereTangentAnalyticIndex (p + q)
        (orthogonalSpherePolePushforward (p + q) atInfinity 1)) =
        A (equivariantSupportTripleKZeroOpenPushforward j₁ hj₁ hje₁ b) := by
    exact (congrArg (representationRestrictionRingHom φ) hPole).trans
      hrestriction
  exact hleft

/-- The original native smooth cotangent action on a sphere. -/
local instance orthogonalIndexNativeCotangentAction (r : ℕ) :
    MulAction (OG r) (CotangentTotalSpace (n := r) (M := Sphere r)) :=
  smoothCotangentMulAction (n := r) (G := OG r) (M := Sphere r) 𝓘(ℝ, OrthogonalGroupModel r)
/-- Scalar action. The original native smooth cotangent action on a sphere. -/
local instance orthogonalIndexNativeCotangentSMul (r : ℕ) :
    SMul (OG r) (CotangentTotalSpace (n := r) (M := Sphere r)) :=
  (orthogonalIndexNativeCotangentAction r).toSMul
local instance orthogonalIndexNativeCotangentContinuous (r : ℕ) :
    ContinuousSMul (OG r) (CotangentTotalSpace (n := r) (M := Sphere r)) := by
  let := contMDiffSMul_smoothCotangent (n := r) (G := OG r)
    (M := Sphere r) 𝓘(ℝ, OrthogonalGroupModel r)
  exact ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, OrthogonalGroupModel r))
    (I' := (𝓡 r).prod 𝓘(ℝ, CotangentModel r)) ∞

/-- The product group acts on the first complex factor through its first projection. -/
local instance orthogonalIndexComplexLeftAction (p q : ℕ) :
    MulAction (OG p × OG q) (CModel p) :=
  MulAction.compHom _ (ContinuousMonoidHom.fst (OG p) (OG q)).toMonoidHom
/-- Scalar action. The product group acts on the first complex factor through its first
projection. -/
local instance orthogonalIndexComplexLeftSMul (p q : ℕ) :
    SMul (OG p × OG q) (CModel p) :=
  (orthogonalIndexComplexLeftAction p q).toSMul
local instance orthogonalIndexComplexLeftContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CModel p) :=
  MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst (OG p) (OG q)).continuous

/-- The product group acts on the first native cotangent factor through its first projection. -/
local instance orthogonalIndexCotangentLeftAction (p q : ℕ) :
    MulAction (OG p × OG q) (CotangentTotalSpace (n := p) (M := Sphere p)) := by
  let := orthogonalIndexNativeCotangentAction p
  exact MulAction.compHom _ (ContinuousMonoidHom.fst (OG p) (OG q)).toMonoidHom
/-- Scalar action. The product group acts on the first native cotangent factor through its
first projection. -/
local instance orthogonalIndexCotangentLeftSMul (p q : ℕ) :
    SMul (OG p × OG q) (CotangentTotalSpace (n := p) (M := Sphere p)) :=
  (orthogonalIndexCotangentLeftAction p q).toSMul
local instance orthogonalIndexCotangentLeftContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CotangentTotalSpace (n := p) (M := Sphere p)) :=
  @MulAction.continuousSMul_compHom (OG p) (CotangentTotalSpace (n := p) (M := Sphere p))
    inferInstance inferInstance inferInstance (orthogonalIndexNativeCotangentAction p)
    (orthogonalIndexNativeCotangentContinuous p) (OG p × OG q) inferInstance inferInstance
    (ContinuousMonoidHom.fst (OG p) (OG q)).toMonoidHom
    (ContinuousMonoidHom.fst (OG p) (OG q)).continuous

/-- The product group acts on the second complex factor through its second projection. -/
local instance orthogonalIndexComplexRightAction (p q : ℕ) :
    MulAction (OG p × OG q) (CModel q) :=
  MulAction.compHom _ (ContinuousMonoidHom.snd (OG p) (OG q)).toMonoidHom
/-- Scalar action. The product group acts on the second complex factor through its second
projection. -/
local instance orthogonalIndexComplexRightSMul (p q : ℕ) :
    SMul (OG p × OG q) (CModel q) :=
  (orthogonalIndexComplexRightAction p q).toSMul
local instance orthogonalIndexComplexRightContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CModel q) :=
  MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd (OG p) (OG q)).continuous

/-- The product group acts on the second native cotangent factor through its second projection. -/
local instance orthogonalIndexCotangentRightAction (p q : ℕ) :
    MulAction (OG p × OG q) (CotangentTotalSpace (n := q) (M := Sphere q)) := by
  let := orthogonalIndexNativeCotangentAction q
  exact MulAction.compHom _ (ContinuousMonoidHom.snd (OG p) (OG q)).toMonoidHom
/-- Scalar action. The product group acts on the second native cotangent factor through
its second projection. -/
local instance orthogonalIndexCotangentRightSMul (p q : ℕ) :
    SMul (OG p × OG q) (CotangentTotalSpace (n := q) (M := Sphere q)) :=
  (orthogonalIndexCotangentRightAction p q).toSMul
local instance orthogonalIndexCotangentRightContinuous (p q : ℕ) :
    ContinuousSMul (OG p × OG q) (CotangentTotalSpace (n := q) (M := Sphere q)) :=
  @MulAction.continuousSMul_compHom (OG q) (CotangentTotalSpace (n := q) (M := Sphere q))
    inferInstance inferInstance inferInstance (orthogonalIndexNativeCotangentAction q)
    (orthogonalIndexNativeCotangentContinuous q) (OG p × OG q) inferInstance inferInstance
    (ContinuousMonoidHom.snd (OG p) (OG q)).toMonoidHom
    (ContinuousMonoidHom.snd (OG p) (OG q)).continuous

private def orthogonalIndexNativeCotangentExternalProduct (p q : ℕ) :=
  @equivariantSupportKZeroDifferentGroupExternalProduct (OG p) (OG q)
    (CotangentTotalSpace (n := p) (M := Sphere p)) (CotangentTotalSpace (n := q) (M := Sphere q))
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance (orthogonalIndexNativeCotangentAction p)
    (orthogonalIndexNativeCotangentContinuous p)
    inferInstance inferInstance
    inferInstance (orthogonalIndexNativeCotangentAction q)
    (orthogonalIndexNativeCotangentContinuous q)
    inferInstance inferInstance

private theorem orthogonalIndexProductPoleOpenClass_eq (p q : ℕ) (atInfinity : Bool) :
    equivariantSupportTripleKZeroOpenPushforward
      (orthogonalSphereProductCotangentChart p q atInfinity)
      (orthogonalSphereProductCotangentChart_isOpenEmbedding p q atInfinity)
      (orthogonalIndexProductPoleChartEquivariant p q atInfinity)
      (orthogonalIndexBlockBottClass p q) =
      equivariantCotangentKZeroExternalProduct (n := p) (m := q)
        (VG := OrthogonalGroupModel p) (VH := OrthogonalGroupModel q)
        (G := OG p) (H := OG q)
        (orthogonalSphereNativePoleClass p atInfinity)
        (orthogonalSphereNativePoleClass q atInfinity) := by
  classical
  let j₂ := orthogonalSphereProductCotangentChart p q atInfinity
  have hj₂ := orthogonalSphereProductCotangentChart_isOpenEmbedding p q atInfinity
  have hje₂ := orthogonalIndexProductPoleChartEquivariant p q atInfinity
  let b := orthogonalIndexBlockBottClass p q
  let K := cotangentProductHomeomorph (n := p) (m := q)
    (OrthogonalSphere p) (OrthogonalSphere q)
  have hKe (a : OG p × OG q)
      (z : CotangentTotalSpace (n := p + q) (M := OrthogonalSphere p × OrthogonalSphere q)) :
      K (a • z) = a • K z :=
    cotangentProductHomeomorph_equivariant (n := p) (m := q)
      (VG := OrthogonalGroupModel p) (VH := OrthogonalGroupModel q)
      (G := Matrix.orthogonalGroup (Fin p) ℝ) (H := Matrix.orthogonalGroup (Fin q) ℝ)
      (OrthogonalSphere p) (OrthogonalSphere q) a z
  have hKi (a : OG p × OG q)
      (z : CotangentTotalSpace (n := p) (M := OrthogonalSphere p) ×
        CotangentTotalSpace (n := q) (M := OrthogonalSphere q)) :
      K.symm (a • z) = a • K.symm z := by
    apply K.injective
    rw [K.apply_symm_apply, hKe, K.apply_symm_apply]
  let E := (EuclideanSpace.finAddEquivProd (𝕜 := ℂ) (n := p) (m := q)).toHomeomorph
  have hEi (a : OG p × OG q) (z : EuclideanSpace ℂ (Fin p) × EuclideanSpace ℂ (Fin q)) :
      E.symm (a • z) = a • E.symm z :=
    orthogonalDirectSumInclusion_complexification p q a z
  have hEe (a : OG p × OG q) (z : EuclideanSpace ℂ (Fin (p + q))) :
      E (a • z) = a • E z := by
    apply E.symm.injective
    rw [E.symm_apply_apply, hEi, E.symm_apply_apply]
  let e : C(EuclideanSpace ℂ (Fin (p + q)),
      EuclideanSpace ℂ (Fin p) × EuclideanSpace ℂ (Fin q)) := ⟨E, E.continuous⟩
  let J := (orthogonalSphereCotangentChart p atInfinity).prodMap
    (orthogonalSphereCotangentChart q atInfinity)
  have hJ : Topology.IsOpenEmbedding J :=
    (orthogonalSphereCotangentChart_isOpenEmbedding p atInfinity).prodMap
      (orthogonalSphereCotangentChart_isOpenEmbedding q atInfinity)
  have hJe (a : OG p × OG q) (z : EuclideanSpace ℂ (Fin p) × EuclideanSpace ℂ (Fin q)) :
      J (a • z) = a • J z :=
    Prod.ext (orthogonalSphereNativePoleChartEquivariant p atInfinity a.1 z.1)
      (orthogonalSphereNativePoleChartEquivariant q atInfinity a.2 z.2)
  let b₁ := equivariantExteriorBottClass (orthogonalComplexification_unitary p)
  let b₂ := equivariantExteriorBottClass (orthogonalComplexification_unitary q)
  have hBott : equivariantSupportTripleKZeroOpenPushforward e E.isOpenEmbedding hEe b =
      equivariantSupportKZeroDifferentGroupExternalProduct b₁ b₂ := by
    have hpull := equivariantSupportTripleKZeroPullback_eq_openPushforward_symm
      E.symm hEi hEe
    exact (DFunLike.congr_fun hpull b).symm.trans (orthogonalExteriorBottClass_directSum p q)
  have hopen : equivariantSupportTripleKZeroOpenPushforward J hJ hJe
      (equivariantSupportKZeroDifferentGroupExternalProduct b₁ b₂) =
      orthogonalIndexNativeCotangentExternalProduct p q
        (orthogonalSphereNativePoleClass p atInfinity)
        (orthogonalSphereNativePoleClass q atInfinity) := by
    have hOpen := @equivariantSupportKZeroDifferentGroupExternalProduct_openPushforward
      (OG p) (OG q) (CModel p) (CotangentTotalSpace (n := p) (M := Sphere p))
      (CModel q) (CotangentTotalSpace (n := q) (M := Sphere q))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance (orthogonalIndexNativeCotangentAction p)
      (orthogonalIndexNativeCotangentContinuous p) inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance (orthogonalIndexNativeCotangentAction q)
      (orthogonalIndexNativeCotangentContinuous q) inferInstance inferInstance
      (orthogonalSphereCotangentChart p atInfinity)
      (orthogonalSphereCotangentChart_isOpenEmbedding p atInfinity)
      (orthogonalSphereNativePoleChartEquivariant p atInfinity)
      (orthogonalSphereCotangentChart q atInfinity)
      (orthogonalSphereCotangentChart_isOpenEmbedding q atInfinity)
      (orthogonalSphereNativePoleChartEquivariant q atInfinity) b₁ b₂
    exact hOpen.trans (congrArg₂ (fun x y ↦ orthogonalIndexNativeCotangentExternalProduct p q x y)
      (orthogonalSphereNativePoleClass_eq_openPushforward p atInfinity).symm
      (orthogonalSphereNativePoleClass_eq_openPushforward q atInfinity).symm)
  -- The same ordered complex splitting intertwines the two actual cotangent charts.
  let k : C(CotangentTotalSpace (n := p) (M := OrthogonalSphere p) ×
      CotangentTotalSpace (n := q) (M := OrthogonalSphere q),
      CotangentTotalSpace (n := p + q) (M := OrthogonalSphere p × OrthogonalSphere q)) :=
    ⟨K.symm, K.symm.continuous⟩
  have hmaps : k.comp (J.comp e) = j₂ := by
    apply ContinuousMap.ext
    intro z
    apply K.injective
    change K (K.symm (J (E z))) = K (j₂ z)
    rw [K.apply_symm_apply]
    exact (orthogonalSphereProductCotangentChart_split p q atInfinity z).symm
  have hclass := equivariantOpenPushforward_three e E.isOpenEmbedding hEe J hJ hJe
    k K.symm.isOpenEmbedding hKi j₂ hj₂ hje₂ hmaps b _ _ hBott hopen
  have hpull := equivariantSupportTripleKZeroPullback_eq_openPushforward_symm K hKe hKi
  exact hclass.trans (DFunLike.congr_fun hpull
    (orthogonalIndexNativeCotangentExternalProduct p q
      (orthogonalSphereNativePoleClass p atInfinity)
      (orthogonalSphereNativePoleClass q atInfinity))).symm

private theorem orthogonalIndexProductPoleOpenIndex_eq (p q : ℕ) (atInfinity : Bool) :
    orthogonalIndexProductPoleOpenIndex p q atInfinity =
      orthogonalSphereProductPoleIndex p q atInfinity := by
  unfold orthogonalIndexProductPoleOpenIndex
  rw [orthogonalIndexProductPoleOpenClass_eq]
  rfl

/-- The common Euclidean open set compares the actual sphere and compact-product pole indices. -/
theorem orthogonalSpherePoleIndex_directSum_excision (p q : ℕ) (atInfinity : Bool) :
    representationRestrictionRingHom (orthogonalDirectSumInclusion p q)
      (orthogonalSphereTangentAnalyticIndex (p + q)
        (orthogonalSpherePolePushforward (p + q) atInfinity 1)) =
      orthogonalSphereProductPoleIndex p q atInfinity :=
  (orthogonalIndexRestrictedPoleOpenIndex_eq p q atInfinity).trans
    ((orthogonalIndexPoleOpenIndex_eq p q atInfinity).trans
      (orthogonalIndexProductPoleOpenIndex_eq p q atInfinity))

end PoleProductActions

/-- AR03 evaluates this genuine compact-product index by the original two factor indices. -/
theorem orthogonalSphereProductPoleIndex_eq (p q : ℕ) (atInfinity : Bool) :
    orthogonalSphereProductPoleIndex p q atInfinity =
      representationExternalProduct
        (orthogonalSphereTangentAnalyticIndex p
          (orthogonalSpherePolePushforward p atInfinity 1))
        (orthogonalSphereTangentAnalyticIndex q
          (orthogonalSpherePolePushforward q atInfinity 1)) := by
  /- Stage 1: unfold precisely the defined compact-product index and apply
  equivariantAnalyticIndexMap_externalProduct for O(p), O(q), S^p and S^q.
  Their native Cayley models, separate actions, original cotangent lifts
  and the concatenated Euclidean product atlas are the same installed
  instances. The external product uses the same canonical cotangent
  splitting and original support product, with no new Bott generator.
  Stage 2: each input is the original inverse-round-flat image of its pole
  class, transported only along equality of the native cotangent actions.
  The identical transport in orthogonalSphereAnalyticIndex makes the two
  factor values exactly orthogonalSphereTangentAnalyticIndex. Equality
  elimination for the same action equations, and proof irrelevance for
  the continuity certificates, identify these original quotient arguments.
  Stage 3: AR03 already includes zero-dimensional factors and disconnected
  compact manifolds. In particular its finite section calculation retains
  the chosen S0 point; no separate unit-index assumption enters. The
  inherited UL01/UL02 tensor-domain and symbol-cutoff comparisons are
  supplied by the full AR03 proof for the same cotangent product and representation index. -/
  let := lieGroup_orthogonalGroup p
  let := lieGroup_orthogonalGroup q
  let := compactSpace_orthogonalGroup p
  let := compactSpace_orthogonalGroup q
  let : MeasurableSpace (Matrix.orthogonalGroup (Fin p) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin p) ℝ)
  let : BorelSpace (Matrix.orthogonalGroup (Fin p) ℝ) := ⟨rfl⟩
  let : MeasurableSpace (Matrix.orthogonalGroup (Fin q) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin q) ℝ)
  let : BorelSpace (Matrix.orthogonalGroup (Fin q) ℝ) := ⟨rfl⟩
  let : MeasurableSpace (OrthogonalSphere p) := borel (OrthogonalSphere p)
  let : BorelSpace (OrthogonalSphere p) := ⟨rfl⟩
  let : MeasurableSpace (OrthogonalSphere q) := borel (OrthogonalSphere q)
  let : BorelSpace (OrthogonalSphere q) := ⟨rfl⟩
  have hm : (inferInstance : MeasurableSpace (OrthogonalSphere p × OrthogonalSphere q)) =
      borel (OrthogonalSphere p × OrthogonalSphere q) := BorelSpace.measurable_eq
  dsimp only [orthogonalSphereProductPoleIndex, orthogonalSphereNativePoleClass,
    orthogonalSphereTangentAnalyticIndex,
    AddMonoidHom.comp_apply, orthogonalSphereAnalyticIndex]
  have h := equivariantAnalyticIndexMap_externalProduct (n := p) (m := q)
    (VG := OrthogonalGroupModel p) (VH := OrthogonalGroupModel q)
    (G := Matrix.orthogonalGroup (Fin p) ℝ) (H := Matrix.orthogonalGroup (Fin q) ℝ)
    (M := OrthogonalSphere p) (N := OrthogonalSphere q)
    (orthogonalSphereMusicalKMap p (orthogonalSpherePolePushforward p atInfinity 1))
    (orthogonalSphereMusicalKMap q (orthogonalSpherePolePushforward q atInfinity 1))
  convert h using 2
  · congr 1
    · exact hm.symm
    · exact proof_irrel_heq _ _
  · rfl
  · rfl
  · rfl


/-- The actual orthogonal point index restricts to the product of the two actual point indices. -/
theorem orthogonalSpherePoleIndex_directSum (p q : ℕ) (atInfinity : Bool) :
    representationRestrictionRingHom (orthogonalDirectSumInclusion p q)
        (orthogonalSphereTangentAnalyticIndex (p + q)
          (orthogonalSpherePolePushforward (p + q) atInfinity 1)) =
      representationExternalProduct
        (orthogonalSphereTangentAnalyticIndex p
          (orthogonalSpherePolePushforward p atInfinity 1))
        (orthogonalSphereTangentAnalyticIndex q
          (orthogonalSpherePolePushforward q atInfinity 1)) := by
  /- First use the preceding common-open excision comparison with the
  actual sphere-product value. Then use its AR03 evaluation. Both steps
  retain the same two factor dimensions, pole choice, original Bott classes
  and native group actions. This establishes the binary relation before
  any low-dimensional normalization or character-detection argument. -/
  exact (orthogonalSpherePoleIndex_directSum_excision p q atInfinity).trans
    (orthogonalSphereProductPoleIndex_eq p q atInfinity)

end AtiyahSinger
