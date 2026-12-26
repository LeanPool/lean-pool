/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantContinuousSymbolHomotopy
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolIndexBundle
public import LeanPool.AtiyahSinger.Analysis.PuncturedSymbolFamilyEvaluation
public import LeanPool.AtiyahSinger.Geometry.EquivariantBundleMapApproximation

/-!
# Original cotangent germ isomorphisms preserve the equivariant analytic index

Public module ID: M0589.

Two actual equivariant isomorphisms of original cotangent pullbacks intertwining
homogeneous elliptic symbols outside a specified compact set preserve their full
canonical equivariant indices. The compact set, fiber maps, and their covariance
are explicit; no support-triple wrapper or K-index descent assumption is introduced.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory Topology
open scoped Manifold ContDiff Topology

private theorem continuous_pullbackTotal_of_parts {D X Y A : Type*}
    [TopologicalSpace D] [TopologicalSpace X] {B : Y → Type*}
    [TopologicalSpace (TotalSpace A B)] (f : X → Y)
    (g : D → TotalSpace A (f *ᵖ B))
    (hbase : Continuous (fun z ↦ (g z).proj))
    (hfiber : Continuous (Pullback.lift f ∘ g)) : Continuous g :=
  (inducing_pullbackTotalSpaceEmbedding A B f).continuous_iff.mpr (hbase.prodMk hfiber)


private theorem continuous_zeroSectionPullback {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    {E : M → Type*} [TopologicalSpace (TotalSpace Unit E)]
    (hE : Continuous (fun z : TotalSpace Unit E ↦ z.proj)) :
    Continuous (fun z : TotalSpace Unit E ↦ (⟨cotangentZeroSection z.proj, z.snd⟩ :
      TotalSpace Unit ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E))) :=
  continuous_pullbackTotal_of_parts cotangentProjection _
    (continuous_cotangentZeroSection.comp hE) continuous_id

private def zeroSectionIso {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    {E F : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (U : Iso ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
      ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (hE : Continuous (fun z : TotalSpace Unit E ↦ z.proj))
    (hF : Continuous (fun z : TotalSpace Unit F ↦ z.proj)) : Iso E F := by
  let p := cotangentProjection (n := n) (M := M)
  exact
    { linearEquiv x := U.linearEquiv (cotangentZeroSection x)
      continuous_total := (Pullback.continuous_lift Unit F p).comp
        (U.continuous_total.comp (continuous_zeroSectionPullback hE))
      continuous_symm := (Pullback.continuous_lift Unit E p).comp
        (U.continuous_symm.comp (continuous_zeroSectionPullback hF)) }


variable {n r q r' q' : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  {F : M → Type*}
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  {E' : M → Type*}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin r')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r')) E']
  {F' : M → Type*}
  [∀ x, NormedAddCommGroup (F' x)] [∀ x, NormedSpace ℂ (F' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q')) F')]
  [FiberBundle (EuclideanSpace ℂ (Fin q')) F']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q')) F']
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsSmoothComplexBundle (n := n) (r := q) F]
  [IsSmoothComplexBundle (n := n) (r := r') E']
  [IsSmoothComplexBundle (n := n) (r := q') F']

omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothComplexBundle (n := n) (r := r) E] [IsSmoothComplexBundle (n := n) (r := q) F]
  [IsSmoothComplexBundle (n := n) (r := r') E'] [IsSmoothComplexBundle (n := n) (r := q') F'] in
private theorem continuous_cotangentGermConjugation
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
    (radial : unitInterval → (x : M) → CotangentFiber (n := n) x → CotangentFiber (n := n) x)
    (radial_continuous : Continuous (fun z : unitInterval ×
        PuncturedCotangentBundle (n := n) (M := M) ↦
      (⟨z.2.val.proj, radial z.1 z.2.val.proj z.2.val.snd⟩ :
        CotangentTotalSpace (n := n) (M := M)))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin r')) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin q')) F'
    let p := cotangentProjection (n := n) (M := M)
    ∀ (e₀ : Iso E E') (f₀ : Iso F F')
      (U : Iso ((p : _ → M) *ᵖ E) ((p : _ → M) *ᵖ E'))
      (V : Iso ((p : _ → M) *ᵖ F) ((p : _ → M) *ᵖ F'))
      (He : Iso ((Prod.snd : unitInterval × M → M) *ᵖ E)
        ((Prod.snd : unitInterval × M → M) *ᵖ E'))
      (Hf : Iso ((Prod.snd : unitInterval × M → M) *ᵖ F)
        ((Prod.snd : unitInterval × M → M) *ᵖ F')),
    letI : ∀ x, FiniteDimensional ℂ (E' x) :=
      fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r')) E' x
    letI : ∀ x, FiniteDimensional ℂ (F x) :=
      fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
    let A (τ : unitInterval) (x : M) (ξ : CotangentFiber (n := n) x) : E x ≃ₗ[ℂ] E' x :=
      (U.linearEquiv ⟨x, radial τ x ξ⟩).trans
        ((e₀.linearEquiv x).symm.trans (He.linearEquiv (τ, x)))
    let B (τ : unitInterval) (x : M) (ξ : CotangentFiber (n := n) x) : F x ≃ₗ[ℂ] F' x :=
      (V.linearEquiv ⟨x, radial τ x ξ⟩).trans
        ((f₀.linearEquiv x).symm.trans (Hf.linearEquiv (τ, x)))
    IsContinuousOffZeroSymbolFamily (r := r') (q := q') (fun τ x ξ ↦
      (B τ x ξ).toLinearMap.toContinuousLinearMap.comp
        ((s.val x ξ).comp (A τ x ξ).symm.toLinearMap.toContinuousLinearMap)) := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := modelTopology (EuclideanSpace ℂ (Fin r')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin q')) F'
  intro p e₀ f₀ U V He Hf A B
  let : ∀ x, FiniteDimensional ℂ (E' x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r')) E' x
  let : ∀ x, FiniteDimensional ℂ (F x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let Z := CotangentTotalSpace (n := n) (M := M)
  let W := PuncturedCotangentBundle (n := n) (M := M)
  let pc : C(W, M) := p.comp ⟨Subtype.val, continuous_subtypeVal⟩
  let radialPoint (τ : unitInterval) (x : M) (ξ : CotangentFiber (n := n) x) : Z :=
    ⟨x, radial τ x ξ⟩
  let H : unitInterval → GlobalSymbolFunction (n := n) E' F' := fun τ x ξ ↦
    (B τ x ξ).toLinearMap.toContinuousLinearMap.comp
      ((s.val x ξ).comp (A τ x ξ).symm.toLinearMap.toContinuousLinearMap)
  apply (isContinuousOffZeroSymbolFamily_iff_continuous_total H).mpr
  let D := unitInterval × TotalSpace Unit ((pc : W → M) *ᵖ E')
  have hp : Continuous (fun z : D ↦ z.2.proj) :=
    (Pullback.continuous_proj Unit E' pc).comp continuous_snd
  have hx : Continuous (fun z : D ↦ z.2.proj.val.proj) := pc.continuous.comp hp
  have hr : Continuous (fun z : D ↦ radialPoint z.1 z.2.proj.val.proj z.2.proj.val.snd) :=
    radial_continuous.comp (continuous_fst.prodMk hp)
  -- Follow the actual inverse adjusted source map through the original total spaces.
  let v₀ (z : D) : TotalSpace Unit ((Prod.snd : unitInterval × M → M) *ᵖ E') :=
    ⟨(z.1, z.2.proj.val.proj), z.2.snd⟩
  have hv₀ : Continuous v₀ :=
    continuous_pullbackTotal_of_parts Prod.snd v₀ (continuous_fst.prodMk hx)
      ((Pullback.continuous_lift Unit E' pc).comp continuous_snd)
  let v₁ (z : D) : TotalSpace Unit E :=
    ⟨z.2.proj.val.proj, (He.linearEquiv (z.1, z.2.proj.val.proj)).symm z.2.snd⟩
  have hv₁ : Continuous v₁ := (Pullback.continuous_lift Unit E Prod.snd).comp
    (He.continuous_symm.comp hv₀)
  let v₂ (z : D) : TotalSpace Unit E' :=
    ⟨z.2.proj.val.proj, e₀.linearEquiv z.2.proj.val.proj (v₁ z).snd⟩
  have hv₂ : Continuous v₂ := e₀.continuous_total.comp hv₁
  let v₃ (z : D) : TotalSpace Unit ((p : Z → M) *ᵖ E') :=
    ⟨radialPoint z.1 z.2.proj.val.proj z.2.proj.val.snd, (v₂ z).snd⟩
  have hv₃ : Continuous v₃ := continuous_pullbackTotal_of_parts p v₃ hr hv₂
  let inverseU (w : TotalSpace Unit ((p : Z → M) *ᵖ E')) :
      TotalSpace Unit ((p : Z → M) *ᵖ E) := ⟨w.proj, (U.linearEquiv w.proj).symm w.snd⟩
  let liftE := @Pullback.lift M Unit E Z p
  let v₄ := liftE ∘ inverseU ∘ v₃
  have hInverseU : Continuous inverseU := U.continuous_symm
  have hliftE : Continuous liftE := Pullback.continuous_lift Unit E p
  have hv₄ : Continuous v₄ := hliftE.comp (hInverseU.comp hv₃)
  -- The original symbol is evaluated on that same vector, then the adjusted target is applied.
  let v₅ (z : D) : TotalSpace Unit F :=
    ⟨z.2.proj.val.proj, s.val z.2.proj.val.proj z.2.proj.val.snd (v₄ z).snd⟩
  have hv₅ : Continuous v₅ := by
    apply (continuous_modelTotal_iff (EuclideanSpace ℂ (Fin q)) F _).mpr
    exact (s.property.1.continuous.comp hp).clm_bundle_apply
      ((continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin r)) E).comp hv₄)
  let v₆ (z : D) : TotalSpace Unit ((p : Z → M) *ᵖ F) :=
    ⟨radialPoint z.1 z.2.proj.val.proj z.2.proj.val.snd, (v₅ z).snd⟩
  have hv₆ : Continuous v₆ := continuous_pullbackTotal_of_parts p v₆ hr hv₅
  let Vmap (w : TotalSpace Unit ((p : Z → M) *ᵖ F)) :
      TotalSpace Unit ((p : Z → M) *ᵖ F') := ⟨w.proj, V.linearEquiv w.proj w.snd⟩
  have hVmap : Continuous Vmap := V.continuous_total
  let liftF := @Pullback.lift M Unit F' Z p
  have hliftF : Continuous liftF := Pullback.continuous_lift Unit F' p
  let v₇ := liftF ∘ Vmap ∘ v₆
  have hv₇ : Continuous v₇ := hliftF.comp (hVmap.comp hv₆)
  let v₈ (z : D) : TotalSpace Unit F :=
    ⟨(v₇ z).proj, (f₀.linearEquiv (v₇ z).proj).symm (v₇ z).snd⟩
  have hv₈ : Continuous v₈ := f₀.continuous_symm.comp hv₇
  let v₉ (z : D) : TotalSpace Unit ((Prod.snd : unitInterval × M → M) *ᵖ F) :=
    ⟨(z.1, z.2.proj.val.proj), (v₈ z).snd⟩
  have hv₉ : Continuous v₉ :=
    continuous_pullbackTotal_of_parts Prod.snd v₉ (continuous_fst.prodMk hx) hv₈
  have hforget := Pullback.continuous_lift Unit F' (Prod.snd : unitInterval × M → M)
  have htarget := Hf.continuous_total
  have hout := hforget.comp (htarget.comp hv₉)
  exact continuous_pullbackTotal_of_parts pc _ hp (hout.congr (fun _ ↦ rfl))

private theorem exists_smoothHomogeneousConjugate
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin r')) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin q')) F'
    ∀ (e : Iso E E') (f : Iso F F'),
      IsSmoothBundleMap (n := n) (r := r) (q := r') e.toHom.linearMap →
      IsSmoothBundleMap (n := n) (r := q) (q := q') f.toHom.linearMap →
      ∃ c : homogeneousGlobalSymbolSpace (n := n) (r := r') (q := q') E' F' 0,
        ∀ (x : M) (ξ : CotangentFiber (n := n) x) (v : E' x),
          c.val x ξ v = f.linearEquiv x (s.val x ξ ((e.linearEquiv x).symm v)) := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := modelTopology (EuclideanSpace ℂ (Fin r')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin q')) F'
  intro e f he hf
  obtain ⟨μ, hμ⟩ := exists_smoothPositiveMeasure (n := n) (M := M)
  let := hμ
  obtain ⟨a, ha, _⟩ := exists_homogeneousSymbol_smoothBundleMap (μ := μ)
    (fun x ↦ (e.linearEquiv x).symm.toLinearMap) (he.symm e.linearEquiv)
  obtain ⟨b, hb, _⟩ := exists_homogeneousSymbol_smoothBundleMap (μ := μ) f.toHom.linearMap hf
  have hsah : IsHomogeneousGlobalSymbol E' F 0 (globalSymbolComp s.val a.val) := by
    simpa only [add_zero] using s.property.2.globalSymbolComp a.property.2
  let sa : homogeneousGlobalSymbolSpace (n := n) (r := r') (q := q) E' F 0 :=
    ⟨globalSymbolComp s.val a.val, s.property.1.globalSymbolComp a.property.1, hsah⟩
  have hcH : IsHomogeneousGlobalSymbol E' F' 0 (globalSymbolComp b.val sa.val) := by
    simpa only [add_zero] using b.property.2.globalSymbolComp sa.property.2
  let c : homogeneousGlobalSymbolSpace (n := n) (r := r') (q := q') E' F' 0 :=
    ⟨globalSymbolComp b.val sa.val, b.property.1.globalSymbolComp sa.property.1, hcH⟩
  have hc (x : M) (ξ : CotangentFiber (n := n) x) (v : E' x) :
      c.val x ξ v = f.linearEquiv x (s.val x ξ ((e.linearEquiv x).symm v)) := by
    change b.val x ξ (s.val x ξ (a.val x ξ v)) = _
    rw [hb, ha]
    rfl
  -- Adjust the contraction by the specified zero-section homotopies at the same time.
  exact ⟨c, hc⟩

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [LieGroup IG ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (σE' : letI := modelTopology (EuclideanSpace ℂ (Fin r')) E'
    EquivariantStructure G E')
  (σF' : letI := modelTopology (EuclideanSpace ℂ (Fin q')) F'
    EquivariantStructure G F')
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)
  (hσE' : σE'.IsSmooth (n := n) (r := r') IG)
  (hσF' : σF'.IsSmooth (n := n) (r := q') IG)

private def germRadialPoint (h : SmoothCotangentMetric (n := n) (M := M)) (R : ℝ)
    (t : unitInterval) (x : M) (ξ : CotangentFiber (n := n) x) :
    CotangentTotalSpace (n := n) (M := M) :=
  ⟨x, ((1 - (t : ℝ)) * R) • h.normalize x ξ⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem exists_equivariantGermRadial
    (K : Set (CotangentTotalSpace (n := n) (M := M))) (hK : IsCompact K) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    ∃ (h : SmoothCotangentMetric (n := n) (M := M)) (R : ℝ), 0 < R ∧
      (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
        h.length (g • x) (g • (⟨x, ξ⟩ : CotangentTotalSpace (n := n) (M := M))).snd =
          h.length x ξ) ∧
      Continuous (fun z : unitInterval × PuncturedCotangentBundle (n := n) (M := M) ↦
        germRadialPoint h R z.1 z.2.val.proj z.2.val.snd) ∧
      (∀ (t : unitInterval) (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
        (germRadialPoint h R t (g • x)
          (g • (⟨x, ξ⟩ : CotangentTotalSpace (n := n) (M := M))).snd).snd =
          (g • germRadialPoint h R t x ξ).snd) ∧
      (∀ (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 → germRadialPoint h R 0 x ξ ∉ K) := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  obtain ⟨h, hInv⟩ := exists_invariant_smoothCotangentMetric_of_compact_action
    (n := n) (M := M) (G := G) IG
  let Z := CotangentTotalSpace (n := n) (M := M)
  let W := PuncturedCotangentBundle (n := n) (M := M)
  have hlength (g : G) (x : M) (ξ : CotangentFiber (n := n) x) :
      h.length (g • x) (g • (⟨x, ξ⟩ : Z)).snd = h.length x ξ :=
    congrArg Real.sqrt (hInv g x ξ ξ)
  obtain ⟨B, hB⟩ := hK.bddAbove_image h.continuous_length.continuousOn
  let R : ℝ := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hbound (z : Z) (hz : z ∈ K) : h.length z.proj z.snd < R := by
    have hb := hB (Set.mem_image_of_mem _ hz)
    dsimp only [R]
    linarith [le_max_left B 0]
  let radialPoint := germRadialPoint h R
  have radial_continuous : Continuous (fun z : unitInterval × W ↦
      radialPoint z.1 z.2.val.proj z.2.val.snd) := by
    have hnorm : Continuous (fun z : unitInterval × W ↦ (h.radial z.2).val) :=
      continuous_subtypeVal.comp (h.continuous_radial.comp continuous_snd)
    have hfactor : Continuous (fun z : unitInterval × W ↦ (1 - (z.1 : ℝ)) * R) :=
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul continuous_const
    apply continuous_iff_continuousAt.mpr
    intro z₀
    let C := CotangentModel n
    let T := CotangentFiber (n := n) (M := M)
    let a := trivializationAt C T z₀.2.val.proj
    have hn := (FiberBundle.continuousAt_totalSpace C _ (x₀ := z₀)).mp hnorm.continuousAt
    apply (FiberBundle.continuousAt_totalSpace C _).mpr
    refine ⟨hn.1, ?_⟩
    apply (hfactor.continuousAt.smul hn.2).congr_of_eventuallyEq
    filter_upwards [hn.1.preimage_mem_nhds
      (a.open_baseSet.mem_nhds (mem_baseSet_trivializationAt C T z₀.2.val.proj))] with z hz
    change (a (radialPoint z.1 z.2.val.proj z.2.val.snd)).2 =
      ((1 - (z.1 : ℝ)) * R) • (a (h.radial z.2).val).2
    dsimp only [radialPoint, germRadialPoint, SmoothCotangentMetric.radial]
    change z.2.val.proj ∈ a.baseSet at hz
    rw [← a.continuousLinearMapAt_apply_of_mem ℝ hz,
      ← a.continuousLinearMapAt_apply_of_mem ℝ hz]
    exact map_smul (a.continuousLinearMapAt ℝ z.2.val.proj) _ _
  have radial_cov (t : unitInterval) (g : G) (x : M)
      (ξ : CotangentFiber (n := n) x) :
      (radialPoint t (g • x) (g • (⟨x, ξ⟩ : Z)).snd).snd =
        (g • radialPoint t x ξ).snd := by
    dsimp only [radialPoint, germRadialPoint, SmoothCotangentMetric.normalize]
    rw [hlength]
    rfl
  have radial_outside (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) :
      radialPoint 0 x ξ ∉ K := by
    have hnorm : h.length x (radialPoint 0 x ξ).snd = R := by
      change h.length x (((1 - (0 : ℝ)) * R) • h.normalize x ξ) = R
      simp only [sub_zero, one_mul]
      rw [h.length_smul, abs_of_pos hR, h.length_normalize x ξ hξ, mul_one]
    intro hz
    exact (lt_irrefl R) (hnorm ▸ hbound _ hz)
  exact ⟨h, R, hR, hlength, radial_continuous, radial_cov, radial_outside⟩

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothComplexBundle (n := n) (r := r) E] [IsSmoothComplexBundle (n := n) (r := q) F]
  [IsSmoothComplexBundle (n := n) (r := r') E'] [IsSmoothComplexBundle (n := n) (r := q') F'] in
private theorem homogeneousGermSquare_at
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
    (t : homogeneousGlobalSymbolSpace (n := n) (r := r') (q := q') E' F' 0)
    (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) (ρ : ℝ) (hρ : 0 < ρ)
    (u : E x ≃ₗ[ℂ] E' x) (f : F x ≃ₗ[ℂ] F' x)
    (hsquare : ∀ v, f (s.val x (ρ • ξ) v) = t.val x (ρ • ξ) (u v))
    (v : E' x) : f (s.val x ξ (u.symm v)) = t.val x ξ v := by
  have hsrad : s.val x (ρ • ξ) = s.val x ξ := by
    rw [s.property.2 x ξ hξ _ hρ]
    simp only [Real.rpow_zero, Complex.ofReal_one, one_smul]
  have htrad : t.val x (ρ • ξ) = t.val x ξ := by
    rw [t.property.2 x ξ hξ _ hρ]
    simp only [Real.rpow_zero, Complex.ofReal_one, one_smul]
  exact (congrArg (fun S ↦ f (S (u.symm v))) hsrad).symm.trans
    ((hsquare (u.symm v)).trans
      ((congrArg (t.val x (ρ • ξ)) (u.apply_symm_apply v)).trans
        (congrArg (fun T : E' x →L[ℂ] F' x ↦ T v) htrad)))

-- The original pullback maps and native fiber contraction are retained.
private theorem adjusted_linearEquiv_intertwines
    {A B A' B' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B']
    (e e₀ h : A ≃ₗ[ℂ] B) (e' e₀' h' : A' ≃ₗ[ℂ] B')
    (ρ : A →ₗ[ℂ] A') (σ : B →ₗ[ℂ] B')
    (he : ∀ v, e' (ρ v) = σ (e v))
    (he₀ : ∀ v, e₀' (ρ v) = σ (e₀ v))
    (hh : ∀ v, h' (ρ v) = σ (h v)) (v : A) :
    h' (e₀'.symm (e' (ρ v))) = σ (h (e₀.symm (e v))) := by
  have hInv : e₀'.symm (σ (e v)) = ρ (e₀.symm (e v)) := by
    apply e₀'.injective
    rw [LinearEquiv.apply_symm_apply, he₀, LinearEquiv.apply_symm_apply]
  rw [he, hInv, hh]

private theorem adjusted_linearEquiv_at_one
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (e e₀ h f : A ≃ₗ[ℂ] B) (v : A) (he : e v = e₀ v) (hh : h v = f v) :
    h (e₀.symm (e v)) = f v := by
  rw [he, LinearEquiv.symm_apply_apply, hh]

omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothComplexBundle (n := n) (r := r') E'] [IsSmoothComplexBundle (n := n) (r := q') F']
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem equivariantGlobalSymbolLinearMap_eq_of_eq_offZero
    (h : SmoothCotangentMetric (n := n) (M := M))
    {a b : GlobalSymbolFunction (n := n) E' F'} :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x) (g • (⟨x, ξ⟩ : CotangentTotalSpace (n := n) (M := M))).snd =
        h.length x ξ) →
    (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE' σF' g a x ξ = a x ξ) →
    (∀ x ξ, ξ ≠ 0 → a x ξ = b x ξ) →
    ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE' σF' g b x ξ = b x ξ := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := modelTopology (EuclideanSpace ℂ (Fin r')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin q')) F'
  intro hlength ha hab
  apply (equivariantGlobalSymbolLinearMap_eq_iff IG σE' σF' b).mpr
  intro g x ξ hξ v
  let Z := CotangentTotalSpace (n := n) (M := M)
  have hgne : (g • (⟨x, ξ⟩ : Z)).snd ≠ 0 := by
    intro hz
    exact (h.length_pos x ξ hξ).ne' ((hlength g x ξ).symm.trans
      ((h.length_eq_zero_iff _ _).mpr hz))
  have hcov := (equivariantGlobalSymbolLinearMap_eq_iff IG σE' σF' a).mp ha g x ξ hξ v
  change a (g • x) (g • (⟨x, ξ⟩ : Z)).snd (σE'.linearMap g x v) =
    σF'.linearMap g x (a x ξ v) at hcov
  rw [hab (g • x) _ hgne, hab x ξ hξ] at hcov
  exact hcov

/-- An actual equivariant cotangent germ square preserves the full analytic symbol index. -/
theorem equivariantHomogeneousAnalyticIndex_eq_of_cotangent_germ_iso
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
    (t : homogeneousGlobalSymbolSpace (n := n) (r := r') (q := q') E' F' 0)
    (hi : IsEllipticGlobalSymbol E F s.val)
    (hj : IsEllipticGlobalSymbol E' F' t.val)
    (hs : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ)
    (ht : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE' σF' g t.val x ξ = t.val x ξ)
    (K : Set (CotangentTotalSpace (n := n) (M := M))) (hK : IsCompact K)
    (U : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin r')) E'
      Iso ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E'))
    (hU : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin r')) E'
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
        ContMDiffSMul.continuousSMul (I := IG)
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
      U.IsEquivariant
        (σE.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))
        (σE'.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl)))
    (V : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := modelTopology (EuclideanSpace ℂ (Fin q')) F'
      Iso ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F'))
    (hV : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := modelTopology (EuclideanSpace ℂ (Fin q')) F'
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
        ContMDiffSMul.continuousSMul (I := IG)
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
      V.IsEquivariant
        (σF.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))
        (σF'.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl)))
    (hst : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := modelTopology (EuclideanSpace ℂ (Fin r')) E'
      letI := modelTopology (EuclideanSpace ℂ (Fin q')) F'
      ∀ (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
        (⟨x, ξ⟩ : CotangentTotalSpace (n := n) (M := M)) ∉ K → ∀ u : E x,
          V.linearEquiv ⟨x, ξ⟩ (s.val x ξ u) =
            t.val x ξ (U.linearEquiv ⟨x, ξ⟩ u)) :
    equivariantHomogeneousAnalyticIndex IG σE σF hσE hσF s hi hs =
      equivariantHomogeneousAnalyticIndex IG σE' σF' hσE' hσF' t hj ht := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := modelTopology (EuclideanSpace ℂ (Fin r')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin q')) F'
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let e₀ : Iso E E' := zeroSectionIso U
    (continuous_model_proj (EuclideanSpace ℂ (Fin r)) E)
    (continuous_model_proj (EuclideanSpace ℂ (Fin r')) E')
  let f₀ : Iso F F' := zeroSectionIso V
    (continuous_model_proj (EuclideanSpace ℂ (Fin q)) F)
    (continuous_model_proj (EuclideanSpace ℂ (Fin q')) F')
  let sourceAt (x : M) (ξ : CotangentFiber (n := n) x) : E x ≃ₗ[ℂ] E' x :=
    U.linearEquiv ⟨x, ξ⟩
  let targetAt (x : M) (ξ : CotangentFiber (n := n) x) : F x ≃ₗ[ℂ] F' x :=
    V.linearEquiv ⟨x, ξ⟩
  have hEvalU (x : M) (ξ η : CotangentFiber (n := n) x) (hξη : ξ = η)
      (v : E x) : sourceAt x ξ v = sourceAt x η v :=
    congrArg (fun ζ ↦ sourceAt x ζ v) hξη
  have hEvalV (x : M) (ξ η : CotangentFiber (n := n) x) (hξη : ξ = η)
      (v : F x) : targetAt x ξ v = targetAt x η v :=
    congrArg (fun ζ ↦ targetAt x ζ v) hξη
  have he₀ : e₀.IsEquivariant σE σE' := by
    intro g x v
    change sourceAt (g • x) 0 (σE.linearMap g x v) = σE'.linearMap g x (sourceAt x 0 v)
    exact (hEvalU (g • x) 0 _ (ContinuousLinearMap.zero_comp _).symm
      (σE.linearMap g x v)).trans (hU g (cotangentZeroSection x) v)
  have hf₀ : f₀.IsEquivariant σF σF' := by
    intro g x v
    change targetAt (g • x) 0 (σF.linearMap g x v) = σF'.linearMap g x (targetAt x 0 v)
    exact (hEvalV (g • x) 0 _ (ContinuousLinearMap.zero_comp _).symm
      (σF.linearMap g x v)).trans (hV g (cotangentZeroSection x) v)
  obtain ⟨e, he, heg, He, hHe⟩ :=
    e₀.exists_equivariant_smooth_homotopy IG σE σE' hσE hσE' he₀
  obtain ⟨f, hf, hfg, Hf, hHf⟩ :=
    f₀.exists_equivariant_smooth_homotopy IG σF σF' hσF hσF' hf₀
  obtain ⟨h, R, hR, hlength, radial_continuous, radial_cov, radial_outside⟩ :=
    exists_equivariantGermRadial (n := n) (M := M) (G := G) IG K hK
  let Z := CotangentTotalSpace (n := n) (M := M)
  let radialPoint := germRadialPoint h R
  obtain ⟨c, hc⟩ := exists_smoothHomogeneousConjugate (r' := r') (q' := q') s e f he hf
  let : ∀ x, FiniteDimensional ℂ (F x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let : ∀ x, FiniteDimensional ℂ (E' x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r')) E' x
  let A (τ : unitInterval) (x : M) (ξ : CotangentFiber (n := n) x) : E x ≃ₗ[ℂ] E' x :=
    (sourceAt x (radialPoint τ x ξ).snd).trans
      ((e₀.linearEquiv x).symm.trans (He.iso.linearEquiv (τ, x)))
  let B (τ : unitInterval) (x : M) (ξ : CotangentFiber (n := n) x) : F x ≃ₗ[ℂ] F' x :=
    (targetAt x (radialPoint τ x ξ).snd).trans
      ((f₀.linearEquiv x).symm.trans (Hf.iso.linearEquiv (τ, x)))
  let H : unitInterval → GlobalSymbolFunction (n := n) E' F' := fun τ x ξ ↦
    ((B τ x ξ).toLinearMap.toContinuousLinearMap).comp
      ((s.val x ξ).comp ((A τ x ξ).symm.toLinearMap.toContinuousLinearMap))
  have hHEll : ∀ τ, IsEllipticGlobalSymbol E' F' (H τ) := by
    intro τ x ξ hξ
    exact ((B τ x ξ).bijective.comp (hi x ξ hξ)).comp (A τ x ξ).symm.bijective
  have hH : IsContinuousOffZeroSymbolFamily (r := r') (q := q') H :=
    continuous_cotangentGermConjugation (r' := r') (q' := q') s
      (fun τ x ξ ↦ (radialPoint τ x ξ).snd) radial_continuous e₀ f₀ U V He.iso Hf.iso
  -- Every adjusted isomorphism intertwines the same moving-fiber actions.
  have hAcov (τ : unitInterval) (g : G) (x : M) (ξ : CotangentFiber (n := n) x)
      (v : E x) : A τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd (σE.linearMap g x v) =
        σE'.linearMap g x (A τ x ξ v) :=
    adjusted_linearEquiv_intertwines _ (e₀.linearEquiv x) (He.iso.linearEquiv (τ, x))
      _ (e₀.linearEquiv (g • x)) (He.iso.linearEquiv (τ, g • x)) _ _
      (fun w ↦ (hEvalU (g • x) _ _ (radial_cov τ g x ξ) (σE.linearMap g x w)).trans
        (hU g (radialPoint τ x ξ) w)) (he₀ g x) (hHe τ g x) v
  have hBcov (τ : unitInterval) (g : G) (x : M) (ξ : CotangentFiber (n := n) x)
      (v : F x) : B τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd (σF.linearMap g x v) =
        σF'.linearMap g x (B τ x ξ v) :=
    adjusted_linearEquiv_intertwines _ (f₀.linearEquiv x) (Hf.iso.linearEquiv (τ, x))
      _ (f₀.linearEquiv (g • x)) (Hf.iso.linearEquiv (τ, g • x)) _ _
      (fun w ↦ (hEvalV (g • x) _ _ (radial_cov τ g x ξ) (σF.linearMap g x w)).trans
        (hV g (radialPoint τ x ξ) w)) (hf₀ g x) (hHf τ g x) v
  have hAcovInv (τ : unitInterval) (g : G) (x : M)
      (ξ : CotangentFiber (n := n) x) (v : E' x) :
      (A τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd).symm (σE'.linearMap g x v) =
        σE.linearMap g x ((A τ x ξ).symm v) := by
    apply (A τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd).injective
    rw [LinearEquiv.apply_symm_apply, hAcov, LinearEquiv.apply_symm_apply]
  have hHg (τ : unitInterval) :
      ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σE' σF' g (H τ) x ξ = H τ x ξ := by
    apply (equivariantGlobalSymbolLinearMap_eq_iff IG σE' σF' (H τ)).mpr
    intro g x ξ hξ v
    change B τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd
      (s.val (g • x) (g • (⟨x, ξ⟩ : Z)).snd
        ((A τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd).symm (σE'.linearMap g x v))) = _
    have hscov : s.val (g • x) (g • (⟨x, ξ⟩ : Z)).snd
        (σE.linearMap g x ((A τ x ξ).symm v)) =
        σF.linearMap g x (s.val x ξ ((A τ x ξ).symm v)) :=
      (equivariantGlobalSymbolLinearMap_eq_iff IG σE σF s.val).mp hs g x ξ hξ _
    rw [hAcovInv]
    exact (congrArg (B τ (g • x) (g • (⟨x, ξ⟩ : Z)).snd) hscov).trans
      (hBcov τ g x ξ (s.val x ξ ((A τ x ξ).symm v)))
  -- The adjusted maps begin at the exterior germ and end at the chosen smooth base maps.
  have hA₀ (x : M) (ξ : CotangentFiber (n := n) x) (v : E x) :
      A 0 x ξ v = sourceAt x (radialPoint 0 x ξ).snd v :=
    (He.map_zero x _).trans ((e₀.linearEquiv x).apply_symm_apply _)
  have hB₀ (x : M) (ξ : CotangentFiber (n := n) x) (v : F x) :
      B 0 x ξ v = targetAt x (radialPoint 0 x ξ).snd v :=
    (Hf.map_zero x _).trans ((f₀.linearEquiv x).apply_symm_apply _)
  have hradOne (x : M) (ξ : CotangentFiber (n := n) x) : (radialPoint 1 x ξ).snd = 0 := by
    simp [radialPoint, germRadialPoint]
    rfl
  have hA₁ (x : M) (ξ : CotangentFiber (n := n) x) (v : E x) : A 1 x ξ v = e.linearEquiv x v :=
    adjusted_linearEquiv_at_one _ (e₀.linearEquiv x) _ _ v
      (hEvalU x _ 0 (hradOne x ξ) v) (He.map_one x v)
  have hB₁ (x : M) (ξ : CotangentFiber (n := n) x) (v : F x) : B 1 x ξ v = f.linearEquiv x v :=
    adjusted_linearEquiv_at_one _ (f₀.linearEquiv x) _ _ v
      (hEvalV x _ 0 (hradOne x ξ) v) (Hf.map_one x v)
  have hA₀Inv (x : M) (ξ : CotangentFiber (n := n) x) (v : E' x) :
      (A 0 x ξ).symm v = (sourceAt x (radialPoint 0 x ξ).snd).symm v :=
    DFunLike.congr_fun (congrArg LinearEquiv.symm (LinearEquiv.ext (hA₀ x ξ))) v
  have hA₁Inv (x : M) (ξ : CotangentFiber (n := n) x) (v : E' x) :
      (A 1 x ξ).symm v = (e.linearEquiv x).symm v :=
    DFunLike.congr_fun (congrArg LinearEquiv.symm (LinearEquiv.ext (hA₁ x ξ))) v
  have h0 (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) :
      H 0 x ξ = t.val x ξ := by
    let ρ := R * (h.length x ξ)⁻¹
    have hpos : 0 < ρ := mul_pos hR (inv_pos.mpr (h.length_pos x ξ hξ))
    have hrad : (radialPoint 0 x ξ).snd = ρ • ξ := by
      change ((1 - (0 : ℝ)) * R) • ((h.length x ξ)⁻¹ • ξ) = _
      rw [sub_zero, one_mul, smul_smul]
    have hpoint : radialPoint 0 x ξ = (⟨x, ρ • ξ⟩ : Z) :=
      congrArg (fun η : CotangentFiber (n := n) x ↦ (⟨x, η⟩ : Z)) hrad
    apply ContinuousLinearMap.ext
    intro v
    change B 0 x ξ (s.val x ξ ((A 0 x ξ).symm v)) = _
    rw [hB₀, hA₀Inv, hrad]
    refine homogeneousGermSquare_at s t x ξ hξ ρ hpos _ _ (fun w ↦ ?_) v
    exact hst x (ρ • ξ) (smul_ne_zero hpos.ne' hξ) (hpoint ▸ radial_outside x ξ hξ) w
  have h1 (x : M) (ξ : CotangentFiber (n := n) x) (_ : ξ ≠ 0) :
      H 1 x ξ = c.val x ξ := by
    apply ContinuousLinearMap.ext
    intro v
    change B 1 x ξ (s.val x ξ ((A 1 x ξ).symm v)) = _
    rw [hB₁, hA₁Inv, hc]
  have hce : IsEllipticGlobalSymbol E' F' c.val := by
    intro x ξ hξ
    rw [← h1 x ξ hξ]
    exact hHEll 1 x ξ hξ
  have hcg := equivariantGlobalSymbolLinearMap_eq_of_eq_offZero IG σE' σF' h hlength (hHg 1) h1
  -- Both comparisons use the actual endpoint symbols and the same smooth base isomorphisms.
  have hsc := equivariantHomogeneousAnalyticIndex_eq_of_bundleIso
    IG σE σF σE' σF' hσE hσF hσE' hσF' e f he hf heg hfg s c hi hce hs hcg
    (fun x ξ _ v ↦ by rw [hc, LinearEquiv.symm_apply_apply])
  have htc := equivariantHomogeneousAnalyticIndex_eq_of_continuous_homotopy
    IG σE' σF' hσE' hσF' t c hj hce ht hcg H hH hHEll hHg h0 h1
  exact hsc.trans htc.symm

end AtiyahSinger
