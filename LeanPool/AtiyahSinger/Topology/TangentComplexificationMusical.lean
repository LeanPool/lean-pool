/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentSupport
public import LeanPool.AtiyahSinger.Geometry.TangentMusical
public import LeanPool.AtiyahSinger.Geometry.TangentNormalBundle
public import LeanPool.AtiyahSinger.Topology.ComplexificationPullbackTopology
public import LeanPool.AtiyahSinger.Topology.ThomNaturality
public import LeanPool.AtiyahSinger.Topology.ThomOpenExtension

/-!
# Musical base change of the original complexified Thom map

Public module ID: M2226.

The metric flat homeomorphism changes only the tangent base point into its
actual covector. The pulled complexified real vector is retained exactly.
The two existing total topologies are compared before applying Thom
naturality to this specified map.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Topology
open scoped Manifold ContDiff TensorProduct

attribute [local instance] ComplexBundle.t2Space_totalSpace
  ComplexBundle.locallyCompactSpace_totalSpace

private theorem supportedThomHom_homeomorph_pullback_iso
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    {F : Y → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (d : X ≃ₜ Y) (e : Iso E ((d : X → Y) *ᵖ F))
    (hE : ContinuousHermitianMetric E) (hF : ContinuousHermitianMetric F) :
    let f : C(X, Y) := ⟨d, d.continuous⟩
    let Q := pullbackTotalMap F f
    let hQ := (pullbackTotalMap_properties F f).2 d.isOpenEmbedding
    (compactSupportKZeroOpenPushforward (Q ∘ e.totalHomeomorph)
      (hQ.comp e.totalHomeomorph.isOpenEmbedding)).comp hE.supportedThomHom =
      hF.supportedThomHom.comp (compactSupportKZeroHomeomorph d) := by
  intro f Q hQ
  let : IsFiniteRank ((d : X → Y) *ᵖ F) := isFiniteRank_pullback (E := F) f
  have he := hE.supportedThomHom_iso (hF.pullback f) e
  have hd := hF.supportedThomHom_openPushforward f d.isOpenEmbedding
  have hcomp := compactSupportKZeroOpenPushforward_comp e.totalHomeomorph
    e.totalHomeomorph.isOpenEmbedding Q hQ
  rw [compactSupportKZeroOpenPushforward_homeomorph] at hcomp
  rw [hcomp, AddMonoidHom.comp_assoc, he]
  exact hd.trans (congrArg (fun p ↦ hF.supportedThomHom.comp p)
    (compactSupportKZeroOpenPushforward_homeomorph d))

variable {n : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ B]
  [T2Space B] [SecondCountableTopology B]
  (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace R V)] [FiberBundle R V] [VectorBundle ℝ R V]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  tangentBundleFullChartedSpace tangentBundle_full_isManifold

-- Normalize the original pullback topologies and musical total-space Thom square.
/-- Musical transport of the original base commutes with the specified supported Thom map. -/
theorem exists_tangentComplexification_musical_thomMap (g : SmoothTangentMetric (n := n) (M := B)) :
    let TM := TangentBundle (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) B
    let X := CotangentTotalSpace (n := n) (M := B)
    letI : T2Space TM := (tangentBundle_topology (EuclideanSpace ℝ (Fin n)) B).1
    letI : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) TM
    let p : C(TM, B) := ⟨TotalSpace.proj,
      FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))))⟩
    let f := cotangentProjection (n := n) (M := B)
    let CB := fun b : B ↦ ℂ ⊗[ℝ] V b
    let WT := (p : TM → B) *ᵖ V
    let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
    let CX := (f : X → B) *ᵖ CB
    letI := complexificationTopology R V
    letI := isFiniteRank_complexification R V
    letI := isFiniteRank_pullback (E := CB) f
    letI := complexificationTopology R WT
    letI := isFiniteRank_complexification R WT
    ∃ (q : C(TotalSpace Unit CT, TotalSpace Unit CX)) (hq : IsOpenEmbedding q),
      (∀ z, q z = ⟨g.flatHomeomorph z.proj, z.snd⟩) ∧
      ∀ (hB : ContinuousHermitianMetric CB) (hT : ContinuousHermitianMetric CT),
        (compactSupportKZeroOpenPushforward q hq).comp hT.supportedThomHom =
          (hB.pullback f).supportedThomHom.comp
            (compactSupportKZeroHomeomorph g.flatHomeomorph) := by
  classical
  let TM := TangentBundle (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) B
  let X := CotangentTotalSpace (n := n) (M := B)
  let : T2Space TM := (tangentBundle_topology (EuclideanSpace ℝ (Fin n)) B).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) TM
  let p : C(TM, B) := ⟨TotalSpace.proj,
    FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))))⟩
  let f := cotangentProjection (n := n) (M := B)
  let CB := fun b : B ↦ ℂ ⊗[ℝ] V b
  let WT := (p : TM → B) *ᵖ V
  let CT := fun z : TM ↦ ℂ ⊗[ℝ] WT z
  let CX := (f : X → B) *ᵖ CB
  let := complexificationTopology R V
  let := isFiniteRank_complexification R V
  let := isFiniteRank_pullback (E := CB) f
  let := complexificationTopology R WT
  let := isFiniteRank_complexification R WT
  let d : C(TM, X) := ⟨g.flatHomeomorph, g.flatHomeomorph.continuous⟩
  let CP := (p : TM → B) *ᵖ CB
  let CD := (d : TM → X) *ᵖ CX
  let := isFiniteRank_pullback (E := CX) d
  let tT := complexificationTopology R WT
  let tP := Pullback.TotalSpace.topologicalSpace Unit CB (p : TM → B)
  have htop : tT = tP := complexificationTopology_pullback R V p
  -- Compare the existing topologies by equality, keeping the same scalar-extension vector.
  let i : @Iso TM CT CP inferInstance inferInstance inferInstance inferInstance tT tP :=
    { linearEquiv := fun _ ↦ LinearEquiv.refl ℂ _
      continuous_total := by
        change @Continuous _ _ tT tP id
        rw [htop]
        exact @continuous_id _ tP
      continuous_symm := by
        change @Continuous _ _ tP tT id
        rw [htop]
        exact @continuous_id _ tP }
  let c : Iso CD CP := pullbackCompIso (E := CB) f d
  let e : Iso CT CD := i.trans c.symm
  have he (z : TM) (v : CT z) : e.linearEquiv z v = v := by
    have hi : (c.linearEquiv z).symm v = v := by
      apply (c.linearEquiv z).injective
      erw [LinearEquiv.apply_symm_apply]
      exact (pullbackCompIso_apply (E := CB) f d z v).symm
    exact hi
  let Q := pullbackTotalMap CX d
  have hQ : IsOpenEmbedding Q :=
    (pullbackTotalMap_properties CX d).2 g.flatHomeomorph.isOpenEmbedding
  let q : C(TotalSpace Unit CT, TotalSpace Unit CX) :=
    Q.comp ⟨e.totalHomeomorph, e.totalHomeomorph.continuous⟩
  have hq : IsOpenEmbedding q := hQ.comp e.totalHomeomorph.isOpenEmbedding
  dsimp only
  refine ⟨q, hq, ?_, ?_⟩
  · intro z
    change (⟨g.flatHomeomorph z.proj, e.linearEquiv z.proj z.snd⟩ : TotalSpace Unit CX) = _
    exact congrArg (fun v ↦ (⟨g.flatHomeomorph z.proj, v⟩ : TotalSpace Unit CX))
      (he z.proj z.snd)
  · intro hB hT
    exact supportedThomHom_homeomorph_pullback_iso g.flatHomeomorph e hT (hB.pullback f)

end AtiyahSinger
