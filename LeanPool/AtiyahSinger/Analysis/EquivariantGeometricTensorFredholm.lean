/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.ClosedGraphFredholmIndex
public import LeanPool.AtiyahSinger.Analysis.GeometricTensorFiniteCoordinates
public import LeanPool.AtiyahSinger.Analysis.GeometricTensorGraph
public import LeanPool.AtiyahSinger.Analysis.GradedTensorKernelRepresentations
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle

/-!
# The equivariant geometric tensor Fredholm operator on its original H1 graph

Public module ID: M0515.

The four actual factor kernel actions determine the full geometric tensor
index. The original completed tensor unitaries transport those coordinates,
and the specified geometric H1 realization identifies the fixed Hilbert graph
domain. This supplies the source, actions and reference Fredholm operator for
the native cutoff perturbation, retaining all four metrics and both densities.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory UniformSpace
open scoped Manifold ContDiff TensorProduct

/-- The original two H¹ presentations embedded into the native direct-sum Hilbert space. -/
def gradedNativeInclusion {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [IsSmoothPositiveMeasure (n := d) μ]
    (A₀ A₁ : SmoothFiniteComplexBundle (n := d) X)
    (s₀ : SmoothHermitianMetric (n := d) (r := A₀.rank) A₀.Fiber)
    (s₁ : SmoothHermitianMetric (n := d) (r := A₁.rank) A₁.Fiber)
    (C₀ : SmoothBundlePresentation (n := d) (r := A₀.rank) A₀.Fiber)
    (C₁ : SmoothBundlePresentation (n := d) (r := A₁.rank) A₁.Fiber) :
    WithLp 2 (C₀.SobolevSpace 1 × C₁.SobolevSpace 1) →L[ℂ]
      WithLp 2 (s₀.L2SectionSpace μ × s₁.L2SectionSpace μ) :=
  let J₀ := (s₀.sobolevZeroEquivL2 (μ := μ) C₀).toContinuousLinearMap.comp
    (C₀.sobolevInclusion 1 0 (by norm_num))
  let J₁ := (s₁.sobolevZeroEquivL2 (μ := μ) C₁).toContinuousLinearMap.comp
    (C₁.sobolevInclusion 1 0 (by norm_num))
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
    ((J₀.prodMap J₁).comp (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)

private theorem mem_conjugate_submodule_of_mem
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ V) (T : Submodule ℂ W) (e : V →ₗ[ℂ] W)
    (f : V → V) (g : W → W) (he : T = S.map e)
    (hf : ∀ v ∈ S, f v ∈ S) (h : ∀ v, e (f v) = g (e v))
    (w : W) (hw : w ∈ T) : g w ∈ T := by
  rw [he] at hw ⊢
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨f v, hf v hv, h v⟩

private theorem gradedTensor_conjugate_graph_map
    {H₀ H₁ K₀ K₁ E F : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : H₀ →ₗ.[ℂ] H₁) (Q : K₀ →ₗ.[ℂ] K₁)
    (hPdense : Dense (P.domain : Set H₀)) (hQdense : Dense (Q.domain : Set K₀))
    (hPclosed : P.IsClosed) (hQclosed : Q.IsClosed)
    (A₀ : H₀ →L[ℂ] H₀) (A₁ : H₁ →L[ℂ] H₁)
    (B₀ : K₀ →L[ℂ] K₀) (B₁ : K₁ →L[ℂ] K₁)
    (hP : ∀ z ∈ P.graph, (A₀ z.1, A₁ z.2) ∈ P.graph)
    (hP' : ∀ z ∈ P.adjoint.graph, (A₁ z.1, A₀ z.2) ∈ P.adjoint.graph)
    (hQ : ∀ z ∈ Q.graph, (B₀ z.1, B₁ z.2) ∈ Q.graph)
    (hQ' : ∀ z ∈ Q.adjoint.graph, (B₁ z.1, B₀ z.2) ∈ Q.adjoint.graph) :
    let Even := WithLp 2 (HilbertTensorProduct H₀ K₀ × HilbertTensorProduct H₁ K₁)
    let Odd := WithLp 2 (HilbertTensorProduct H₁ K₀ × HilbertTensorProduct H₀ K₁)
    let e := withLpTensorProdMap (hilbertTensorMap A₀ B₀) (hilbertTensorMap A₁ B₁)
    let o := withLpTensorProdMap (hilbertTensorMap A₁ B₀) (hilbertTensorMap A₀ B₁)
    ∀ (L : E →ₗ.[ℂ] F) (Ue : Even ≃L[ℂ] E) (Uo : Odd ≃L[ℂ] F)
      (a : E →L[ℂ] E) (b : F →L[ℂ] F),
      L.graph = (gradedTensorOperator P Q).graph.map (Ue.prodCongr Uo).toLinearMap →
      (∀ v, Ue (e v) = a (Ue v)) → (∀ v, Uo (o v) = b (Uo v)) →
      ∀ z ∈ L.graph, (a z.1, b z.2) ∈ L.graph := by
  intro Even Odd e o L Ue Uo a b hL he ho z hz
  exact mem_conjugate_submodule_of_mem (gradedTensorOperator P Q).graph L.graph
    (Ue.prodCongr Uo).toLinearMap (fun w ↦ (e w.1, o w.2)) (fun v ↦ (a v.1, b v.2)) hL
    (gradedTensorOperator_graph_map P Q hPdense hQdense hPclosed hQclosed
      A₀ A₁ B₀ B₁ hP hP' hQ hQ') (fun w ↦ Prod.ext (he w.1) (ho w.2)) z hz

private theorem isClosed_conjugate_graph {E F X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D : E →ₗ.[ℂ] F} {L : X →ₗ.[ℂ] Y} (u : E ≃L[ℂ] X) (v : F ≃L[ℂ] Y)
    (h : L.graph = D.graph.map (u.prodCongr v).toLinearMap) (hD : D.IsClosed) : L.IsClosed := by
  rw [LinearPMap.IsClosed, h]
  exact (u.prodCongr v).toHomeomorph.isClosedMap _ hD

private theorem gradedTensor_conjugate_graph_properties
    {G H₀ H₁ K₀ K₁ E F : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : H₀ →ₗ.[ℂ] H₁) (Q : K₀ →ₗ.[ℂ] K₁)
    (hPdense : Dense (P.domain : Set H₀)) (hQdense : Dense (Q.domain : Set K₀))
    (hPclosed : P.IsClosed) (hQclosed : Q.IsClosed)
    (A₀ : G → H₀ →L[ℂ] H₀) (A₁ : G → H₁ →L[ℂ] H₁)
    (B₀ : G → K₀ →L[ℂ] K₀) (B₁ : G → K₁ →L[ℂ] K₁)
    (hP : ∀ g z, z ∈ P.graph → (A₀ g z.1, A₁ g z.2) ∈ P.graph)
    (hP' : ∀ g z, z ∈ P.adjoint.graph → (A₁ g z.1, A₀ g z.2) ∈ P.adjoint.graph)
    (hQ : ∀ g z, z ∈ Q.graph → (B₀ g z.1, B₁ g z.2) ∈ Q.graph)
    (hQ' : ∀ g z, z ∈ Q.adjoint.graph → (B₁ g z.1, B₀ g z.2) ∈ Q.adjoint.graph) :
    let Even := WithLp 2 (HilbertTensorProduct H₀ K₀ × HilbertTensorProduct H₁ K₁)
    let Odd := WithLp 2 (HilbertTensorProduct H₁ K₀ × HilbertTensorProduct H₀ K₁)
    let D := gradedTensorOperator P Q
    ∀ (L : E →ₗ.[ℂ] F) (u : Even ≃L[ℂ] E) (v : Odd ≃L[ℂ] F)
      (ρ : G → E →L[ℂ] E) (τ : G → F →L[ℂ] F),
      L.graph = D.graph.map (u.prodCongr v).toLinearMap →
      (∀ g x, u (withLpTensorProdMap (hilbertTensorMap (A₀ g) (B₀ g))
        (hilbertTensorMap (A₁ g) (B₁ g)) x) = ρ g (u x)) →
      (∀ g x, v (withLpTensorProdMap (hilbertTensorMap (A₁ g) (B₀ g))
        (hilbertTensorMap (A₀ g) (B₁ g)) x) = τ g (v x)) →
      L.IsClosed ∧ ∀ g z, z ∈ L.graph → (ρ g z.1, τ g z.2) ∈ L.graph := by
  intro _ _ D L u v ρ τ hgraph hu hv
  have hD : D.IsClosed :=
    (gradedTensorOperator_realization P Q hPdense hQdense hPclosed hQclosed).2.2.1
  refine ⟨isClosed_conjugate_graph u v hgraph hD, ?_⟩
  intro g
  exact gradedTensor_conjugate_graph_map P Q hPdense hQdense hPclosed hQclosed
    (A₀ g) (A₁ g) (B₀ g) (B₁ g) (hP g) (hP' g) (hQ g) (hQ' g)
    L u v (ρ g) (τ g) hgraph (hu g) (hv g)

private theorem injective_withLp_prodMap {A B C D : Type*}
    (f : A → C) (g : B → D) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun z : WithLp 2 (A × B) ↦
      WithLp.toLp 2 (f (WithLp.ofLp z).1, g (WithLp.ofLp z).2)) := by
  intro x y h
  have h' := congrArg WithLp.ofLp h
  exact WithLp.ofLp_injective 2
    (Prod.ext (hf (congrArg Prod.fst h')) (hg (congrArg Prod.snd h')))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem graph_invariant_of_covariance
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →ₗ.[ℂ] F) (ρ : ContRepresentation ℂ G E) (τ : ContRepresentation ℂ G F)
    (ρI : G →* (E ≃ₗᵢ[ℂ] E)) (τI : G →* (F ≃ₗᵢ[ℂ] F))
    (hρI : ∀ g v, ρI g v = ρ g v) (hτI : ∀ g v, τI g v = τ g v)
    (hcov : ∀ g z, z ∈ L.graph → (ρ g z.1, τ g z.2) ∈ L.graph) :
    ∀ g z, (ρI g z.1, τI g z.2) ∈ L.graph ↔ z ∈ L.graph := by
  intro g z
  rw [hρI, hτI]
  refine ⟨?_, hcov g z⟩
  intro hz
  have hρcancel : ρ g⁻¹ (ρ g z.1) = z.1 := by
    change ((ρ g⁻¹) * (ρ g)) z.1 = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hτcancel : τ g⁻¹ (τ g z.2) = z.2 := by
    change ((τ g⁻¹) * (τ g)) z.2 = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hcancel : (ρ g⁻¹ (ρ g z.1), τ g⁻¹ (τ g z.2)) = z :=
    Prod.ext hρcancel hτcancel
  exact Eq.mp (congrArg (· ∈ L.graph) hcancel) (hcov g⁻¹ _ hz)

private def continuousRepresentation_of_isometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : G →* (E ≃ₗᵢ[ℂ] E)) : ContRepresentation ℂ G E :=
  ⟨{ toFun := fun g ↦ (ρ g).toLinearIsometry.toContinuousLinearMap
     map_one' := by
       apply ContinuousLinearMap.ext
       intro v
       change ρ 1 v = v
       rw [map_one]
       rfl
     map_mul' := by
       intro g h
       apply ContinuousLinearMap.ext
       intro v
       change ρ (g * h) v = ρ g (ρ h v)
       rw [map_mul]
       rfl }⟩

/-- The equivariant index of the specified graph and its original Sobolev parametrization. -/
def HasGraphFredholmIndexValue
    {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : E →ₗ.[ℂ] F) (ρ : ContRepresentation ℂ G E) (τ : ContRepresentation ℂ G F)
    (hτ : Continuous (fun p : G × F ↦ τ p.1 p.2))
    (J : X →L[ℂ] E) (T : X →L[ℂ] F) (index : RepresentationGrothendieckGroup G) : Prop :=
    let Γ := L.graph.comap (WithLp.linearEquiv 2 ℂ (E × F)).toLinearMap
    let FΓ := (WithLp.sndL 2 ℂ E F).comp Γ.subtypeL
    ∃ (γ : ContRepresentation ℂ G Γ)
      (hγ : Continuous (fun p : G × Γ ↦ γ p.1 p.2)),
      ∃ γI : G →* (Γ ≃ₗᵢ[ℂ] Γ), (∀ g v, γI g v = γ g v) ∧
        (∀ g v, (γ g v).val = WithLp.toLp 2
          (ρ g (WithLp.ofLp v.val).1, τ g (WithLp.ofLp v.val).2)) ∧
        ∃ Φ : X ≃L[ℂ] Γ,
          (∀ x, (Φ x).val = WithLp.toLp 2 (J x, T x)) ∧
          ∃ hFg : ∀ g, FΓ.comp (γ g) = (τ g).comp FΓ,
            ∃ hF : FΓ.IsFredholm,
              equivariantFredholmIndex γ τ hγ hτ FΓ hFg hF =
                index

/-- The equivariant Fredholm realization on the original graph and Sobolev domain. -/
def HasGraphFredholmRealization
    {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : E →ₗ.[ℂ] F) (ρ : ContRepresentation ℂ G E) (τ : ContRepresentation ℂ G F)
    (hτ : Continuous (fun p : G × F ↦ τ p.1 p.2))
    (J : X →L[ℂ] E) (T : X →L[ℂ] F) (κ χ : FiniteContinuousRepresentation G) : Prop :=
  HasGraphFredholmIndexValue L ρ τ hτ J T
    (finiteRepresentationClass κ - finiteRepresentationClass χ)

omit [IsTopologicalGroup G] in
/-- An equality of index values preserves all of the original graph witnesses. -/
theorem HasGraphFredholmRealization.index_eq
    {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : E →ₗ.[ℂ] F} {ρ : ContRepresentation ℂ G E} {τ : ContRepresentation ℂ G F}
    {hτ : Continuous (fun p : G × F ↦ τ p.1 p.2)}
    {J : X →L[ℂ] E} {T : X →L[ℂ] F} {κ χ : FiniteContinuousRepresentation G}
    {index : RepresentationGrothendieckGroup G}
    (realization : HasGraphFredholmRealization L ρ τ hτ J T κ χ)
    (eqIndex : finiteRepresentationClass κ - finiteRepresentationClass χ = index) :
    HasGraphFredholmIndexValue L ρ τ hτ J T index :=
  eqIndex ▸ realization

omit [IsTopologicalGroup G] in
private theorem exists_graph_fredholm_realization
    {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (L : E →ₗ.[ℂ] F) (hLc : L.IsClosed) (hLrange : IsClosed (L.toFun.range : Set F))
    (ρ : ContRepresentation ℂ G E) (τ : ContRepresentation ℂ G F)
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2))
    (hτ : Continuous (fun p : G × F ↦ τ p.1 p.2))
    (ρI : G →* (E ≃ₗᵢ[ℂ] E)) (τI : G →* (F ≃ₗᵢ[ℂ] F))
    (hρI : ∀ g v, ρI g v = ρ g v) (hτI : ∀ g v, τI g v = τ g v)
    (hLcov : ∀ g z, z ∈ L.graph → (ρ g z.1, τ g z.2) ∈ L.graph)
    (J : X →L[ℂ] E) (T : X →L[ℂ] F) (hJ : Function.Injective J)
    (hGraphSobolev : L.graph = (J.prod T).toLinearMap.range)
    (κ χ : FiniteContinuousRepresentation G)
    (eL : (Fin κ.dimension → ℂ) ≃ₗ[ℂ] L.ker)
    (fL : (Fin χ.dimension → ℂ) ≃ₗ[ℂ] (F ⧸ L.toFun.range))
    (heL : ∀ g v, (eL (κ.representation g v)).val = ρ g (eL v).val)
    (hfL : ∀ g v, fL (χ.representation g (fL.symm (L.toFun.range.mkQ v))) =
      L.toFun.range.mkQ (τ g v)) :
    HasGraphFredholmRealization L ρ τ hτ J T κ χ := by
  unfold HasGraphFredholmRealization HasGraphFredholmIndexValue
  intro Γ FΓ
  have hLinv := graph_invariant_of_covariance L ρ τ ρI τI hρI hτI hLcov
  obtain ⟨γI, hγI, hγIv⟩ := LinearPMap.exists_graphIsometryRepresentation L ρI τI
    (hρ.congr (fun p ↦ (hρI p.1 p.2).symm))
    (hτ.congr (fun p ↦ (hτI p.1 p.2).symm)) hLinv
  let γ : ContRepresentation ℂ G Γ := continuousRepresentation_of_isometry γI
  have hγ : Continuous (fun p : G × Γ ↦ γ p.1 p.2) := hγI
  have hγv (g : G) (v : Γ) : (γ g v).val = WithLp.toLp 2
      (ρ g (WithLp.ofLp v.val).1, τ g (WithLp.ofLp v.val).2) := by
    change (γI g v).val = _
    rw [hγIv, hρI, hτI]
  obtain ⟨Φ, hΦ⟩ := LinearPMap.exists_graphDomainEquiv L hLc J T hJ hGraphSobolev
  obtain ⟨hFg, hF, hindex⟩ := LinearPMap.exists_graphFredholmIndex L hLc hLrange ρ τ hτ
    κ χ eL fL heL hfL γ hγ hγv
  exact ⟨γ, hγ, γI, fun _ _ ↦ rfl, hγv, Φ, hΦ, hFg, hF, hindex⟩

variable {n m r₀ r₁ s₀ s₁ : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hN : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [hTM : T2Space M] [hTN : T2Space N]
  [hSCM : SecondCountableTopology M] [hSCN : SecondCountableTopology N]
  [hCM : CompactSpace M] [hCN : CompactSpace N]
  [MeasurableSpace M] [hBM : BorelSpace M]
  [MeasurableSpace N] [hBN : BorelSpace N]
  {μ : Measure M} {ν : Measure N}
  [hμ : IsSmoothPositiveMeasure (n := n) μ]
  [hν : IsSmoothPositiveMeasure (n := m) ν]
  {E₀ : M → Type*}
  [∀ x, NormedAddCommGroup (E₀ x)] [∀ x, NormedSpace ℂ (E₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₀)) E₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₀)) E₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₀)) E₀]
  [hE₀ : IsSmoothComplexBundle (n := n) (r := r₀) E₀]
  {E₁ : M → Type*}
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₁)) E₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₁)) E₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₁)) E₁]
  [hE₁ : IsSmoothComplexBundle (n := n) (r := r₁) E₁]
  {F₀ : N → Type*}
  [∀ x, NormedAddCommGroup (F₀ x)] [∀ x, NormedSpace ℂ (F₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₀)) F₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₀)) F₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₀)) F₀]
  [hF₀ : IsSmoothComplexBundle (n := m) (r := s₀) F₀]
  {F₁ : N → Type*}
  [∀ x, NormedAddCommGroup (F₁ x)] [∀ x, NormedSpace ℂ (F₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₁)) F₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₁)) F₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₁)) F₁]
  [hF₁ : IsSmoothComplexBundle (n := m) (r := s₁) F₁]

include hM hN hTM hTN hSCM hSCN hCM hCN hBM hBN hμ hν hE₀ hE₁ hF₀ hF₁

variable (h₀ : SmoothHermitianMetric (n := n) (r := r₀) E₀)
  (h₁ : SmoothHermitianMetric (n := n) (r := r₁) E₁)
  (k₀ : SmoothHermitianMetric (n := m) (r := s₀) F₀)
  (k₁ : SmoothHermitianMetric (n := m) (r := s₁) F₁)
  (P : PseudodifferentialOperator (n := n) (r := r₀) (q := r₁) E₀ E₁ μ 1)
  (Q : PseudodifferentialOperator (n := m) (r := s₀) (q := s₁) F₀ F₁ ν 1)

/-- The original graded product graph carries its equivariant Fredholm realization. -/
def HasGradedProductGraphFredholmRealization : Prop :=
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₀₀ := externalTensorMetric h₀ k₀
    let g₁₁ := externalTensorMetric h₁ k₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    let EvenG := WithLp 2 (g₀₀.L2SectionSpace (μ.prod ν) × g₁₁.L2SectionSpace (μ.prod ν))
    let OddG := WithLp 2 (g₁₀.L2SectionSpace (μ.prod ν) × g₀₁.L2SectionSpace (μ.prod ν))
    let Ueven := (externalTensorL2Equiv μ ν h₀ k₀).withLpProdCongr 2
      (externalTensorL2Equiv μ ν h₁ k₁)
    let Uodd := (externalTensorL2Equiv μ ν h₁ k₀).withLpProdCongr 2
      (externalTensorL2Equiv μ ν h₀ k₁)
    let P₀ := P.metricL2ClosedRealization h₀ h₁
    let Q₀ := Q.metricL2ClosedRealization k₀ k₁
    let L := gradedProductL2Operator h₀ h₁ k₀ k₁ P Q
    ∀ (A₀ : G → h₀.L2SectionSpace μ →L[ℂ] h₀.L2SectionSpace μ)
      (A₁ : G → h₁.L2SectionSpace μ →L[ℂ] h₁.L2SectionSpace μ)
      (B₀ : G → k₀.L2SectionSpace ν →L[ℂ] k₀.L2SectionSpace ν)
      (B₁ : G → k₁.L2SectionSpace ν →L[ℂ] k₁.L2SectionSpace ν)
      (_hPcov : ∀ g z, z ∈ P₀.graph → (A₀ g z.1, A₁ g z.2) ∈ P₀.graph)
      (_hPacov : ∀ g z, z ∈ P₀.adjoint.graph → (A₁ g z.1, A₀ g z.2) ∈ P₀.adjoint.graph)
      (_hQcov : ∀ g z, z ∈ Q₀.graph → (B₀ g z.1, B₁ g z.2) ∈ Q₀.graph)
      (_hQacov : ∀ g z, z ∈ Q₀.adjoint.graph → (B₁ g z.1, B₀ g z.2) ∈ Q₀.adjoint.graph)
      (ρ : ContRepresentation ℂ G EvenG) (τ : ContRepresentation ℂ G OddG)
      (_hρ : Continuous (fun p : G × EvenG ↦ ρ p.1 p.2))
      (_hτ : Continuous (fun p : G × OddG ↦ τ p.1 p.2))
      (ρI : G →* (EvenG ≃ₗᵢ[ℂ] EvenG)) (τI : G →* (OddG ≃ₗᵢ[ℂ] OddG))
      (_hρI : ∀ g v, ρI g v = ρ g v) (_hτI : ∀ g v, τI g v = τ g v)
      (_hUeven : ∀ g v, Ueven (WithLp.toLp 2
        (hilbertTensorMap (A₀ g) (B₀ g) (WithLp.ofLp v).1,
          hilbertTensorMap (A₁ g) (B₁ g) (WithLp.ofLp v).2)) = ρ g (Ueven v))
      (_hUodd : ∀ g v, Uodd (WithLp.toLp 2
        (hilbertTensorMap (A₁ g) (B₀ g) (WithLp.ofLp v).1,
          hilbertTensorMap (A₀ g) (B₁ g) (WithLp.ofLp v).2)) = τ g (Uodd v))
      (ρ₀ ρ₁ σ₀ σ₁ : FiniteContinuousRepresentation G)
      (e₀ : (Fin ρ₀.dimension → ℂ) ≃ₗ[ℂ] P₀.ker)
      (e₁ : (Fin ρ₁.dimension → ℂ) ≃ₗ[ℂ] P₀.adjoint.ker)
      (f₀ : (Fin σ₀.dimension → ℂ) ≃ₗ[ℂ] Q₀.ker)
      (f₁ : (Fin σ₁.dimension → ℂ) ≃ₗ[ℂ] Q₀.adjoint.ker)
      (_he₀ : ∀ g v, (e₀ (ρ₀.representation g v)).val = A₀ g (e₀ v).val)
      (_he₁ : ∀ g v, (e₁ (ρ₁.representation g v)).val = A₁ g (e₁ v).val)
      (_hf₀ : ∀ g v, (f₀ (σ₀.representation g v)).val = B₀ g (f₀ v).val)
      (_hf₁ : ∀ g v, (f₁ (σ₁.representation g v)).val = B₁ g (f₁ v).val)
      (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁)),
    let J₀ := (g₀₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
      (A.sobolevInclusion 1 0 (by norm_num))
    let J₁ := (g₁₁.sobolevZeroEquivL2 (μ := μ.prod ν) B).toContinuousLinearMap.comp
      (B.sobolevInclusion 1 0 (by norm_num))
    let J := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((J₀.prodMap J₁).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)
    let T := gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B
    let κ := (ρ₀.tensor σ₀).directSum (ρ₁.tensor σ₁)
    let χ := (ρ₁.tensor σ₀).directSum (ρ₀.tensor σ₁)
    HasGraphFredholmRealization L ρ τ _hτ J T κ χ


omit [IsTopologicalGroup G] in
/-- The full geometric tensor index is realized on its same invariant Hilbert graph domain. -/
theorem exists_gradedProductL2Operator_graph_fredholm (hP : P.IsElliptic) (hQ : Q.IsElliptic) :
    HasGradedProductGraphFredholmRealization (G := G) h₀ h₁ k₀ k₁ P Q := by
  unfold HasGradedProductGraphFredholmRealization
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    g₀₀ g₁₁ g₁₀ g₀₁ EvenG OddG Ueven Uodd P₀ Q₀ L
    A₀ A₁ B₀ B₁ hPcov hPacov hQcov hQacov ρ τ hρ hτ ρI τI hρI hτI
    hUeven hUodd ρ₀ ρ₁ σ₀ σ₁ e₀ e₁ f₀ f₁ he₀ he₁ hf₀ hf₁ A B
    J₀ J₁ J T κ χ
  let Ae (g : G) := withLpTensorProdMap (hilbertTensorMap (A₀ g) (B₀ g))
    (hilbertTensorMap (A₁ g) (B₁ g))
  let Ao (g : G) := withLpTensorProdMap (hilbertTensorMap (A₁ g) (B₀ g))
    (hilbertTensorMap (A₀ g) (B₁ g))
  have hPc := P.metricL2ClosedRealization_realization h₀ h₁
  have hQc := Q.metricL2ClosedRealization_realization k₀ k₁
  have hPdense := hPc.2.2
  have hQdense := hQc.2.2
  have hPclosed := hPc.2.1
  have hQclosed := hQc.2.1
  let u := Ueven.toContinuousLinearEquiv
  let v := Uodd.toContinuousLinearEquiv
  let ρmap (g : G) : EvenG →L[ℂ] EvenG := ρ g
  let τmap (g : G) : OddG →L[ℂ] OddG := τ g
  have hLgraph := gradedProductL2Operator_graph h₀ h₁ k₀ k₁ P Q
  have graphProperties := gradedTensor_conjugate_graph_properties (E := EvenG) (F := OddG) P₀ Q₀
    hPdense hQdense hPclosed hQclosed A₀ A₁ B₀ B₁ hPcov hPacov hQcov hQacov L
    u v ρmap τmap hLgraph hUeven hUodd
  have hpRange := (P.closed_range_finite_metricL2ClosedRealization h₀ h₁ hP).1
  have hqRange := (Q.closed_range_finite_metricL2ClosedRealization k₀ k₁ hQ).1
  have hLrange := (gradedProductL2Operator_cokernel_decomposition h₀ h₁ k₀ k₁ P Q hP hQ).1
  have hLc := graphProperties.1
  have hLcov := graphProperties.2
  -- The original product H1 norm identifies this graph; its embedding remains injective.
  have hJ₀ :=
    (g₀₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).injective.comp
      (A.sobolevInclusion_injective 1 0 (by norm_num))
  have hJ₁ :=
    (g₁₁.sobolevZeroEquivL2 (μ := μ.prod ν) B).injective.comp
      (B.sobolevInclusion_injective 1 0 (by norm_num))
  have hJ := injective_withLp_prodMap J₀ J₁ hJ₀ hJ₁
  have hGraphSobolev := gradedProductL2Operator_graph_sobolev h₀ h₁ k₀ k₁ P Q hP hQ A B
  -- The same four actual finite representations give the whole kernel and quotient.
  let tensorCoordinates := exists_gradedTensorKernelCokernel_coordinates P₀ Q₀
    hPdense hQdense hPclosed hQclosed hpRange hqRange A₀ A₁ B₀ B₁ hPcov hPacov hQcov hQacov
    ρ₀ ρ₁ σ₀ σ₁ e₀ e₁ f₀ f₁ he₀ he₁ hf₀ hf₁
  let eD := tensorCoordinates.choose
  let fD := tensorCoordinates.choose_spec.choose
  have heD := tensorCoordinates.choose_spec.choose_spec.1
  have hfD := tensorCoordinates.choose_spec.choose_spec.2
  let nativeCoordinates := exists_gradedProductL2Operator_finite_coordinates
    h₀ h₁ k₀ k₁ P Q hP hQ κ χ Ae Ao ρmap τmap
    hUeven hUodd eD fD heD hfD
  let eL := nativeCoordinates.choose
  let fL := nativeCoordinates.choose_spec.choose
  have heL := nativeCoordinates.choose_spec.choose_spec.1
  have hfL := nativeCoordinates.choose_spec.choose_spec.2
  exact exists_graph_fredholm_realization (E := EvenG) (F := OddG)
    L hLc hLrange ρ τ hρ hτ ρI τI hρI hτI
    hLcov J T hJ hGraphSobolev κ χ eL fL heL hfL

end AtiyahSinger
