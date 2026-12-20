/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.ClosedGraphRepresentation
public import LeanPool.AtiyahSinger.Analysis.EquivariantCoordinateCutoffIndex
public import LeanPool.AtiyahSinger.Analysis.EquivariantGeometricTensorFredholm
public import LeanPool.AtiyahSinger.Analysis.EquivariantNativeSumL2
public import LeanPool.AtiyahSinger.Analysis.GradedBundleL2Realization
public import LeanPool.AtiyahSinger.Analysis.GradedTensorCutoffApproximation
public import LeanPool.AtiyahSinger.Analysis.SmoothSectionBundleSum
public import LeanPool.AtiyahSinger.Analysis.SobolevBundleSum

/-!
# Averaged native graded cutoffs on the specified Hilbert graph

Public module ID: M0516.

The specified smooth source and target sums give fixed native Sobolev and
integral L² coordinates. A signed four-block cutoff close to the original
graph realization has, after actual elliptic averaging, that graph's full
representation-valued index. All metrics, actions, smooth projections and
presentations are retained; the native sum metrics need not be orthogonal.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory PseudodifferentialOperator
open scoped Manifold ContDiff


private theorem WithLp.prodContinuousLinearEquiv_symm_comp_core_apply
    {A B C X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (I : Z ≃L[ℂ] X × Y) (e : A × B ≃ C) (f : C → Z) (left : A → X) (right : B → Y)
    (h : ∀ w, I (f w) = (left (e.symm w).1, right (e.symm w).2)) (u : A) (v : B) :
    (I.trans (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm) (f (e (u, v))) =
      WithLp.toLp 2 (left u, right v) :=
  congrArg (WithLp.toLp 2)
    ((h (e (u, v))).trans (congrArg (fun p ↦ (left p.1, right p.2)) (e.symm_apply_apply (u, v))))

private theorem norm_comp_symm_sub_lt_of_coordinates
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : U ≃L[ℂ] V) (A : U →L[ℂ] W) (B S T : V →L[ℂ] W) {ε : ℝ}
    (hA : A = S.comp e.toContinuousLinearMap) (hB : B = T)
    (h : ‖S - T‖ < ε) : ‖A.comp e.symm.toContinuousLinearMap - B‖ < ε := by
  rw [hA, ContinuousLinearMap.comp_assoc, e.coe_comp_coe_symm, ContinuousLinearMap.comp_id, hB]
  exact h

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
  {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [LieGroup IG ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (E F : SmoothFiniteComplexBundle (n := n) M)
  (A B : Fin 2 → SmoothFiniteComplexBundle (n := n) M)
  (σ : (i : Fin 2) →
    letI := modelTopology (EuclideanSpace ℂ (Fin (A i).rank)) (A i).Fiber
    EquivariantStructure G (A i).Fiber)
  (hσ : ∀ i : Fin 2, (σ i).IsSmooth (n := n) (r := (A i).rank) IG)
  (τ : (i : Fin 2) →
    letI := modelTopology (EuclideanSpace ℂ (Fin (B i).rank)) (B i).Fiber
    EquivariantStructure G (B i).Fiber)
  (hτ : ∀ i : Fin 2, (τ i).IsSmooth (n := n) (r := (B i).rank) IG)
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    EquivariantStructure G E.Fiber)
  (hσE : σE.IsSmooth (n := n) (r := E.rank) IG)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure G F.Fiber)
  (hσF : σF.IsSmooth (n := n) (r := F.rank) IG)
  (h : (i : Fin 2) → SmoothHermitianMetric (n := n) (r := (A i).rank) (A i).Fiber)
  (hInvariant : ∀ i : Fin 2,
    letI := modelTopology (EuclideanSpace ℂ (Fin (A i).rank)) (A i).Fiber
    ∀ (g : G) (x : M) (u v : (A i).Fiber x),
      (h i).pairing (g • x) ((σ i).linearMap g x u) ((σ i).linearMap g x v) =
        (h i).pairing x u v)
  (k : (i : Fin 2) → SmoothHermitianMetric (n := n) (r := (B i).rank) (B i).Fiber)
  (kInvariant : ∀ i : Fin 2,
    letI := modelTopology (EuclideanSpace ℂ (Fin (B i).rank)) (B i).Fiber
    ∀ (g : G) (x : M) (u v : (B i).Fiber x),
      (k i).pairing (g • x) ((τ i).linearMap g x u) ((τ i).linearMap g x v) =
        (k i).pairing x u v)
  (hE : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
  (hEInvariant : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    ∀ (g : G) (x : M) (u v : E.Fiber x),
      hE.pairing (g • x) (σE.linearMap g x u) (σE.linearMap g x v) =
        hE.pairing x u v)
  (hF : SmoothHermitianMetric (n := n) (r := F.rank) F.Fiber)
  (hFInvariant : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ (g : G) (x : M) (u v : F.Fiber x),
      hF.pairing (g • x) (σF.linearMap g x u) (σF.linearMap g x v) =
        hF.pairing x u v)
  (hμInvariant : ∀ g : G, Measure.map (fun x : M ↦ g • x) μ = μ)
  (e : ∀ x, ((A 0).Fiber x × (A 1).Fiber x) ≃ₗ[ℂ] E.Fiber x)
  (he₀ : IsSmoothBundleMap (n := n) (r := (A 0).rank) (q := E.rank)
    (fun x ↦ (e x).toLinearMap.comp (LinearMap.inl ℂ ((A 0).Fiber x) ((A 1).Fiber x))))
  (he₁ : IsSmoothBundleMap (n := n) (r := (A 1).rank) (q := E.rank)
    (fun x ↦ (e x).toLinearMap.comp (LinearMap.inr ℂ ((A 0).Fiber x) ((A 1).Fiber x))))
  (he : letI := modelTopology (EuclideanSpace ℂ (Fin (A 0).rank)) (A 0).Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin (A 1).rank)) (A 1).Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    ∀ (g : G) (x : M) (v : (A 0).Fiber x × (A 1).Fiber x),
      e (g • x) ((σ 0).linearMap g x v.1, (σ 1).linearMap g x v.2) =
        σE.linearMap g x (e x v))
  (f : ∀ x, ((B 0).Fiber x × (B 1).Fiber x) ≃ₗ[ℂ] F.Fiber x)
  (hf₀ : IsSmoothBundleMap (n := n) (r := (B 0).rank) (q := F.rank)
    (fun x ↦ (f x).toLinearMap.comp (LinearMap.inl ℂ ((B 0).Fiber x) ((B 1).Fiber x))))
  (hf₁ : IsSmoothBundleMap (n := n) (r := (B 1).rank) (q := F.rank)
    (fun x ↦ (f x).toLinearMap.comp (LinearMap.inr ℂ ((B 0).Fiber x) ((B 1).Fiber x))))
  (hf : letI := modelTopology (EuclideanSpace ℂ (Fin (B 0).rank)) (B 0).Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin (B 1).rank)) (B 1).Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ (g : G) (x : M) (v : (B 0).Fiber x × (B 1).Fiber x),
      f (g • x) ((τ 0).linearMap g x v.1, (τ 1).linearMap g x v.2) =
        σF.linearMap g x (f x v))

include hEInvariant hFInvariant he hf

-- Use the same native sums and fixed graph before selecting the four-block cutoff.
/-- Close native graded cutoffs have the full index of their specified invariant graph. -/
theorem exists_radius_smoothEquivariantAnalyticIndex_average_eq_of_graded_graph :
    let Even := WithLp 2 ((h 0).L2SectionSpace μ × (h 1).L2SectionSpace μ)
    let Odd := WithLp 2 ((k 0).L2SectionSpace μ × (k 1).L2SectionSpace μ)
    let R (i : Fin 2) := (h i).l2ContRepresentation μ IG (σ i) (hσ i) (hInvariant i) hμInvariant
    let S (i : Fin 2) := (k i).l2ContRepresentation μ IG (τ i) (hτ i) (kInvariant i) hμInvariant
    let Φs := smoothSectionSumEquiv e he₀ he₁
    let Ψs := smoothSectionSumEquiv f hf₀ hf₁
    ∀ (ρ : ContRepresentation ℂ G Even) (η : ContRepresentation ℂ G Odd)
      (_hρ : Continuous (fun p : G × Even ↦ ρ p.1 p.2))
      (hη : Continuous (fun p : G × Odd ↦ η p.1 p.2))
      (_hρapp : ∀ g v, ρ g v = WithLp.toLp 2
        (R 0 g (WithLp.ofLp v).1, R 1 g (WithLp.ofLp v).2))
      (_hηapp : ∀ g v, η g v = WithLp.toLp 2
        (S 0 g (WithLp.ofLp v).1, S 1 g (WithLp.ofLp v).2))
      (D : Even →ₗ.[ℂ] Odd) (_hD : D.IsClosed)
      (C : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber)
      (H : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (B i).rank) (B i).Fiber)
      (_AE : SmoothBundlePresentation (n := n) (r := E.rank) E.Fiber)
      (_AF : SmoothBundlePresentation (n := n) (r := F.rank) F.Fiber)
      (T : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ] Odd),
    let J₀ := ((h 0).sobolevZeroEquivL2 (μ := μ) (C 0)).toContinuousLinearMap.comp
      ((C 0).sobolevInclusion 1 0 (by norm_num))
    let J₁ := ((h 1).sobolevZeroEquivL2 (μ := μ) (C 1)).toContinuousLinearMap.comp
      ((C 1).sobolevInclusion 1 0 (by norm_num))
    let J := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((J₀.prodMap J₁).comp (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)
    let Γ := D.graph.comap (WithLp.linearEquiv 2 ℂ (Even × Odd)).toLinearMap
    let FΓ := (WithLp.sndL 2 ℂ Even Odd).comp Γ.subtypeL
    ∀ (γ : ContRepresentation ℂ G Γ)
      (hγ : Continuous (fun p : G × Γ ↦ γ p.1 p.2))
      (γI : G →* (Γ ≃ₗᵢ[ℂ] Γ)) (_hγI : ∀ g v, γI g v = γ g v)
      (_hγv : ∀ g v, (γ g v).val = WithLp.toLp 2
        (ρ g (WithLp.ofLp v.val).1, η g (WithLp.ofLp v.val).2))
      (Φ : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) ≃L[ℂ] Γ)
      (_hΦ : ∀ x, (Φ x).val = WithLp.toLp 2 (J x, T x))
      (hFg : ∀ g, FΓ.comp (γ g) = (η g).comp FΓ) (hFred : FΓ.IsFredholm),
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (U : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 0).rank)
          (A 0).Fiber (B 0).Fiber μ 1)
        (V : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 1).rank)
          (A 0).Fiber (B 1).Fiber μ 1)
        (W : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 0).rank)
          (A 1).Fiber (B 0).Fiber μ 1)
        (Z : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 1).rank)
          (A 1).Fiber (B 1).Fiber μ 1)
        (K : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank)
          E.Fiber F.Fiber μ 1)
        (_hK : ∀ u v, K.toLinearMap (Φs (u, v)) =
          Ψs (U.toLinearMap u - W.toLinearMap v, V.toLinearMap u + Z.toLinearMap v))
        (hKell : (K.average IG σE σF hσE hσF).IsElliptic),
        ‖gradedBlockOperator
          (((k 0).sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
            (U.sobolevRealization (C 0) (H 0) 1 0 (by norm_num)))
          (((k 1).sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
            (V.sobolevRealization (C 0) (H 1) 1 0 (by norm_num)))
          (((k 0).sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
            (W.sobolevRealization (C 1) (H 0) 1 0 (by norm_num)))
          (((k 1).sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
            (Z.sobolevRealization (C 1) (H 1) 1 0 (by norm_num))) - T‖ < ε →
          (K.average IG σE σF hσE hσF).smoothEquivariantAnalyticIndex IG σE σF hσE hσF
            (K.isEquivariant_average IG σE σF hσE hσF) hKell =
              equivariantFredholmIndex γ η hγ hη FΓ hFg hFred := by
  classical
  intro Even Odd R S Φs Ψs ρ η hρ hη hρapp hηapp D hD C H AE AF T
    J₀ J₁ J Γ FΓ γ hγ γI hγI hγv Φ hΦ hFg hFred
  -- Choose all three actual native coordinate equivalences before the cutoff radius.
  let domain := exists_sobolevEquiv_of_smoothBundleSum (μ := μ) e he₀ he₁ (C 0) (C 1) AE 1
  let source := exists_l2Equiv_of_smoothBundleSum (μ := μ) e he₀ he₁ (h 0) (h 1) hE
  let target := exists_l2Equiv_of_smoothBundleSum (μ := μ) f hf₀ hf₁ (k 0) (k 1) hF
  let I₀ := domain.choose
  let U₀ := source.choose
  let O₀ := target.choose
  have hI₀ := domain.choose_spec
  have hU₀ := source.choose_spec
  have hO₀ := target.choose_spec
  let I := I₀.trans (WithLp.prodContinuousLinearEquiv 2 ℂ
    ((C 0).SobolevSpace 1) ((C 1).SobolevSpace 1)).symm
  let U := U₀.trans (WithLp.prodContinuousLinearEquiv 2 ℂ
    ((h 0).L2SectionSpace μ) ((h 1).L2SectionSpace μ)).symm
  let O := O₀.trans (WithLp.prodContinuousLinearEquiv 2 ℂ
    ((k 0).L2SectionSpace μ) ((k 1).L2SectionSpace μ)).symm
  have hI (u : smoothSections (n := n) (r := (A 0).rank) (A 0).Fiber)
      (v : smoothSections (n := n) (r := (A 1).rank) (A 1).Fiber) :
      I (AE.smoothToSobolev 1 (Φs (u, v))) =
        WithLp.toLp 2 ((C 0).smoothToSobolev 1 u, (C 1).smoothToSobolev 1 v) :=
    WithLp.prodContinuousLinearEquiv_symm_comp_core_apply I₀ Φs.toEquiv
      (AE.smoothToSobolev 1) ((C 0).smoothToSobolev 1) ((C 1).smoothToSobolev 1) hI₀ u v
  have hO (u : smoothSections (n := n) (r := (B 0).rank) (B 0).Fiber)
      (v : smoothSections (n := n) (r := (B 1).rank) (B 1).Fiber) :
      O (hF.smoothToL2 μ (Ψs (u, v))) =
        WithLp.toLp 2 ((k 0).smoothToL2 μ u, (k 1).smoothToL2 μ v) :=
    WithLp.prodContinuousLinearEquiv_symm_comp_core_apply O₀ Ψs.toEquiv
      (hF.smoothToL2 μ) ((k 0).smoothToL2 μ) ((k 1).smoothToL2 μ) hO₀ u v
  have hUg := l2Equiv_intertwines_of_smoothBundleSum IG (σ 0) (σ 1) σE
    (hσ 0) (hσ 1) hσE (h 0) (h 1) hE (hInvariant 0) (hInvariant 1) hEInvariant
    hμInvariant e he₀ he₁ he U₀ hU₀
  have hOg := l2Equiv_intertwines_of_smoothBundleSum IG (τ 0) (τ 1) σF
    (hτ 0) (hτ 1) hσF (k 0) (k 1) hF (kInvariant 0) (kInvariant 1) hFInvariant
    hμInvariant f hf₀ hf₁ hf O₀ hO₀
  have hΓclosed : IsClosed (Γ : Set (WithLp 2 (Even × Odd))) :=
    hD.preimage (WithLp.prod_continuous_ofLp 2 Even Odd)
  let : CompleteSpace Γ := hΓclosed.completeSpace_coe
  let JΓ := (WithLp.fstL 2 ℂ Even Odd).comp Γ.subtypeL
  have hJΓ : Function.Injective JΓ := by
    intro x y hxy
    apply Subtype.ext
    apply WithLp.ofLp_injective
    exact Prod.ext hxy (D.mem_graph_snd_inj' x.property y.property hxy)
  have hJΓg (g : G) (x : Γ) : JΓ (γ g x) = U
      (hE.l2ContRepresentation μ IG σE hσE hEInvariant hμInvariant g (U.symm (JΓ x))) := by
    have hu := hUg g (U.symm (JΓ x))
    have hleft : JΓ (γ g x) = ρ g (JΓ x) := congrArg
      (fun z : WithLp 2 (Even × Odd) ↦ (WithLp.ofLp z).1) (hγv g x)
    let coordinateAction (v : Even) : Even :=
      WithLp.toLp 2 (R 0 g (WithLp.ofLp v).1, R 1 g (WithLp.ofLp v).2)
    have hu' : U (hE.l2ContRepresentation μ IG σE hσE hEInvariant hμInvariant g
        (U.symm (JΓ x))) = coordinateAction (U (U.symm (JΓ x))) :=
      congrArg (WithLp.toLp 2) hu
    exact hleft.trans ((hρapp g (JΓ x)).trans
      ((congrArg coordinateAction (U.apply_symm_apply (JΓ x))).symm.trans hu'.symm))
  have hJΓsmooth (u : smoothSections (n := n) (r := E.rank) E.Fiber) :
      JΓ (Φ (I (AE.smoothToSobolev 1 u))) = U (hE.smoothToL2 μ u) := by
    have hfirst := congrArg (fun z : WithLp 2 (Even × Odd) ↦ (WithLp.ofLp z).1)
      (hΦ (I (AE.smoothToSobolev 1 u)))
    change JΓ (Φ (I (AE.smoothToSobolev 1 u))) = J (I (AE.smoothToSobolev 1 u)) at hfirst
    let v := Φs.symm u
    have hsmooth (i : Fin 2) (w : smoothSections (n := n) (r := (A i).rank) (A i).Fiber) :
        (h i).sobolevZeroEquivL2 (μ := μ) (C i)
          ((C i).sobolevInclusion 1 0 (by norm_num) ((C i).smoothToSobolev 1 w)) =
            (h i).smoothToL2 μ w :=
      (congrArg ((h i).sobolevZeroEquivL2 (μ := μ) (C i))
        ((C i).sobolevInclusion_smoothToSobolev 1 0 (by norm_num) w)).trans
          ((h i).sobolevZeroEquivL2_smooth (C i) w)
    have hp := congrArg (fun p ↦ (J₀ p.1, J₁ p.2)) (hI₀ u)
    exact hfirst.trans (congrArg (WithLp.toLp 2)
      (hp.trans ((Prod.ext (hsmooth 0 v.1) (hsmooth 1 v.2)).trans (hU₀ u).symm)))
  have hOη (g : G) (y : hF.L2SectionSpace μ) :
      O (hF.l2ContRepresentation μ IG σF hσF hFInvariant hμInvariant g y) = η g (O y) := by
    exact (congrArg (WithLp.toLp 2) (hOg g y)).trans (hηapp g (O y)).symm
  let stability := exists_radius_smoothEquivariantAnalyticIndex_average_eq_of_coordinates
    IG σE σF hσE hσF hE hF hEInvariant hFInvariant hμInvariant AE AF
    γ hγ γI hγI η hη I Φ U O JΓ hJΓ hJΓg hJΓsmooth hOη FΓ hFg hFred
  let ε := stability.choose
  have hstable := stability.choose_spec.2
  refine ⟨ε, stability.choose_spec.1, ?_⟩
  intro U' V' W' Z' K hK hKell hclose
  have hmatrix := gradedBundleL2Realization_eq E F A B U' V' W' Z' K Φs Ψs hK
    C H AE AF (k 0) (k 1) hF 1 (by norm_num) I O hI hO
  have hFΦ : FΓ.comp Φ.toContinuousLinearMap = T := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun z : WithLp 2 (Even × Odd) ↦ (WithLp.ofLp z).2) (hΦ x)
  exact hstable K hKell
    (norm_comp_symm_sub_lt_of_coordinates I _ _ _ T hmatrix hFΦ hclose)

/-- Every sufficiently close four-block realization has the specified averaged equivariant index. -/
def HasGradedAverageIndexRadius
    (C : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber)
    (H : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (B i).rank) (B i).Fiber)
    (T : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ]
      WithLp 2 ((k 0).L2SectionSpace μ × (k 1).L2SectionSpace μ))
    (index : RepresentationGrothendieckGroup G) : Prop :=
  let Φs := smoothSectionSumEquiv e he₀ he₁
  let Ψs := smoothSectionSumEquiv f hf₀ hf₁
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (U : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 0).rank)
        (A 0).Fiber (B 0).Fiber μ 1)
      (V : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 1).rank)
        (A 0).Fiber (B 1).Fiber μ 1)
      (W : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 0).rank)
        (A 1).Fiber (B 0).Fiber μ 1)
      (Z : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 1).rank)
        (A 1).Fiber (B 1).Fiber μ 1)
      (K : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank)
        E.Fiber F.Fiber μ 1)
      (_hK : ∀ u v, K.toLinearMap (Φs (u, v)) =
        Ψs (U.toLinearMap u - W.toLinearMap v, V.toLinearMap u + Z.toLinearMap v))
      (hKell : (K.average IG σE σF hσE hσF).IsElliptic),
      ‖gradedBlockOperator
        (((k 0).sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
          (U.sobolevRealization (C 0) (H 0) 1 0 (by norm_num)))
        (((k 1).sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
          (V.sobolevRealization (C 0) (H 1) 1 0 (by norm_num)))
        (((k 0).sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
          (W.sobolevRealization (C 1) (H 0) 1 0 (by norm_num)))
        (((k 1).sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
          (Z.sobolevRealization (C 1) (H 1) 1 0 (by norm_num))) - T‖ < ε →
        (K.average IG σE σF hσE hσF).smoothEquivariantAnalyticIndex IG σE σF hσE hσF
          (K.isEquivariant_average IG σE σF hσE hσF) hKell =
            index

/-- The same positive radius stated using the two individual target metrics. -/
def HasGradedAverageIndexRadiusForMetrics
    (g₀ : SmoothHermitianMetric (n := n) (r := (B 0).rank) (B 0).Fiber)
    (g₁ : SmoothHermitianMetric (n := n) (r := (B 1).rank) (B 1).Fiber)
    (C : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber)
    (H : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (B i).rank) (B i).Fiber)
    (T : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ]
      WithLp 2 (g₀.L2SectionSpace μ × g₁.L2SectionSpace μ))
    (index : RepresentationGrothendieckGroup G) : Prop :=
  let Φs := smoothSectionSumEquiv e he₀ he₁
  let Ψs := smoothSectionSumEquiv f hf₀ hf₁
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (U : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 0).rank)
        (A 0).Fiber (B 0).Fiber μ 1)
      (V : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 1).rank)
        (A 0).Fiber (B 1).Fiber μ 1)
      (W : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 0).rank)
        (A 1).Fiber (B 0).Fiber μ 1)
      (Z : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 1).rank)
        (A 1).Fiber (B 1).Fiber μ 1),
      ‖gradedBlockOperator
        (U.sobolevToMetricL2 (C 0) (H 0) g₀)
        (V.sobolevToMetricL2 (C 0) (H 1) g₁)
        (W.sobolevToMetricL2 (C 1) (H 0) g₀)
        (Z.sobolevToMetricL2 (C 1) (H 1) g₁) - T‖ < ε →
      ∀ (K : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank)
        E.Fiber F.Fiber μ 1)
      (_hK : ∀ u v, K.toLinearMap (Φs (u, v)) =
        Ψs (U.toLinearMap u - W.toLinearMap v, V.toLinearMap u + Z.toLinearMap v))
      (hKell : (K.average IG σE σF hσE hσF).IsElliptic),
        (K.average IG σE σF hσE hσF).smoothEquivariantAnalyticIndex IG σE σF hσE hσF
          (K.isEquivariant_average IG σE σF hσE hσF) hKell =
            index

omit hEInvariant hFInvariant he hf in
/-- The radius comparison is unchanged by equal choices of the two target metrics. -/
theorem HasGradedAverageIndexRadius.for_metrics
    (g₀ : SmoothHermitianMetric (n := n) (r := (B 0).rank) (B 0).Fiber)
    (g₁ : SmoothHermitianMetric (n := n) (r := (B 1).rank) (B 1).Fiber)
    (hg₀ : k 0 = g₀) (hg₁ : k 1 = g₁)
    {C : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber}
    {H : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (B i).rank) (B i).Fiber}
    {T : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ]
      WithLp 2 ((k 0).L2SectionSpace μ × (k 1).L2SectionSpace μ)}
    (T' : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ]
      WithLp 2 (g₀.L2SectionSpace μ × g₁.L2SectionSpace μ))
    (hT : HEq T T')
    {index : RepresentationGrothendieckGroup G}
    (radius : HasGradedAverageIndexRadius (μ := μ) IG E F A B σE hσE σF hσF
      k e he₀ he₁ f hf₀ hf₁ C H T index) :
    HasGradedAverageIndexRadiusForMetrics (μ := μ) IG E F A B σE hσE σF hσF
      e he₀ he₁ f hf₀ hf₁ g₀ g₁ C H T' index := by
  subst g₀
  subst g₁
  cases hT
  obtain ⟨ε, hε, hRadius⟩ := radius
  refine ⟨ε, hε, ?_⟩
  intro U V W Z hClose K hK hKell
  exact hRadius U V W Z K hK hKell hClose

omit hEInvariant hFInvariant he hf in
/-- Combine the block approximation and the positive index radius before choosing a cutoff. -/
theorem HasGradedAverageIndexRadiusForMetrics.with_cutoff_approximation
    (g₀ : SmoothHermitianMetric (n := n) (r := (B 0).rank) (B 0).Fiber)
    (g₁ : SmoothHermitianMetric (n := n) (r := (B 1).rank) (B 1).Fiber)
    (C : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber)
    (H : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (B i).rank) (B i).Fiber)
    (T : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ]
      WithLp 2 (g₀.L2SectionSpace μ × g₁.L2SectionSpace μ))
    (index : RepresentationGrothendieckGroup G)
    {q₀ : (ε : ℝ) → 0 < ε → PseudodifferentialOperator (n := n) (r := (A 0).rank)
      (q := (B 0).rank) (A 0).Fiber (B 0).Fiber μ 1 → Prop}
    {q₁ : (ε : ℝ) → 0 < ε → PseudodifferentialOperator (n := n) (r := (A 0).rank)
      (q := (B 1).rank) (A 0).Fiber (B 1).Fiber μ 1 → Prop}
    {q₂ : (ε : ℝ) → 0 < ε → PseudodifferentialOperator (n := n) (r := (A 1).rank)
      (q := (B 0).rank) (A 1).Fiber (B 0).Fiber μ 1 → Prop}
    {q₃ : (ε : ℝ) → 0 < ε → PseudodifferentialOperator (n := n) (r := (A 1).rank)
      (q := (B 1).rank) (A 1).Fiber (B 1).Fiber μ 1 → Prop}
    (approximation : HasGradedCutoffBlockApproximation q₀ q₁ q₂ q₃
      (fun U ↦ U.sobolevToMetricL2 (C 0) (H 0) g₀)
      (fun V ↦ V.sobolevToMetricL2 (C 0) (H 1) g₁)
      (fun W ↦ W.sobolevToMetricL2 (C 1) (H 0) g₀)
      (fun Z ↦ Z.sobolevToMetricL2 (C 1) (H 1) g₁) T)
    (radius : HasGradedAverageIndexRadiusForMetrics (μ := μ) IG E F A B σE hσE σF hσF
      e he₀ he₁ f hf₀ hf₁ g₀ g₁ C H T index) :
    let Φs := smoothSectionSumEquiv e he₀ he₁
    let Ψs := smoothSectionSumEquiv f hf₀ hf₁
    ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → c * ε < δ →
        ∃ U V W Z, q₀ ε hε U ∧ q₁ ε hε V ∧ q₂ ε hε W ∧ q₃ ε hε Z ∧
          ∀ (K : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank)
              E.Fiber F.Fiber μ 1)
            (_hK : ∀ u v, K.toLinearMap (Φs (u, v)) =
              Ψs (U.toLinearMap u - W.toLinearMap v, V.toLinearMap u + Z.toLinearMap v))
            (hKell : (K.average IG σE σF hσE hσF).IsElliptic),
            (K.average IG σE σF hσE hσF).smoothEquivariantAnalyticIndex IG σE σF hσE hσF
              (K.isEquivariant_average IG σE σF hσE hσF) hKell = index := by
  obtain ⟨c, hc, hApprox⟩ := approximation
  obtain ⟨δ, hδ, hIndex⟩ := radius
  refine ⟨c, δ, hc, hδ, ?_⟩
  intro ε hε hεone herr
  obtain ⟨U, V, W, Z, hU, hV, hW, hZ, hclose⟩ := hApprox ε hε hεone
  exact ⟨U, V, W, Z, hU, hV, hW, hZ, hIndex U V W Z (hclose.trans_lt herr)⟩

/-- The same cutoff comparison with the index value carried by the original Fredholm graph. -/
theorem exists_radius_smoothEquivariantAnalyticIndex_average_eq_at_graph_index :
    let Even := WithLp 2 ((h 0).L2SectionSpace μ × (h 1).L2SectionSpace μ)
    let Odd := WithLp 2 ((k 0).L2SectionSpace μ × (k 1).L2SectionSpace μ)
    let R (i : Fin 2) := (h i).l2ContRepresentation μ IG (σ i) (hσ i) (hInvariant i) hμInvariant
    let S (i : Fin 2) := (k i).l2ContRepresentation μ IG (τ i) (hτ i) (kInvariant i) hμInvariant
    ∀ (ρ : ContRepresentation ℂ G Even) (η : ContRepresentation ℂ G Odd)
      (_hρ : Continuous (fun p : G × Even ↦ ρ p.1 p.2))
      (hη : Continuous (fun p : G × Odd ↦ η p.1 p.2))
      (_hρapp : ∀ g v, ρ g v = WithLp.toLp 2
        (R 0 g (WithLp.ofLp v).1, R 1 g (WithLp.ofLp v).2))
      (_hηapp : ∀ g v, η g v = WithLp.toLp 2
        (S 0 g (WithLp.ofLp v).1, S 1 g (WithLp.ofLp v).2))
      (D : Even →ₗ.[ℂ] Odd) (_hD : D.IsClosed)
      (C : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber)
      (H : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (B i).rank) (B i).Fiber)
      (_AE : SmoothBundlePresentation (n := n) (r := E.rank) E.Fiber)
      (_AF : SmoothBundlePresentation (n := n) (r := F.rank) F.Fiber)
      (T : WithLp 2 ((C 0).SobolevSpace 1 × (C 1).SobolevSpace 1) →L[ℂ] Odd),
    let J := gradedNativeInclusion μ (A 0) (A 1) (h 0) (h 1) (C 0) (C 1)
    ∀ index : RepresentationGrothendieckGroup G, HasGraphFredholmIndexValue D ρ η hη J T index →
    HasGradedAverageIndexRadius (μ := μ) IG E F A B σE hσE σF hσF k
      e he₀ he₁ f hf₀ hf₁ C H T index := by
  intro Even Odd leftAction rightAction ρ η hρ hη hρapp hηapp D hD C H AE AF T
    J index graphIndex
  dsimp only [J, gradedNativeInclusion] at graphIndex
  delta HasGraphFredholmIndexValue at graphIndex
  obtain ⟨γ, hγ, γI, hγI, hγv, Φ, hΦ, hFg, hFred, hindex⟩ := graphIndex
  have graphRadius := exists_radius_smoothEquivariantAnalyticIndex_average_eq_of_graded_graph
    IG E F A B σ hσ τ hτ σE hσE σF hσF h hInvariant k kInvariant hE hEInvariant hF hFInvariant
    hμInvariant e he₀ he₁ he f hf₀ hf₁ hf
  have radius := graphRadius ρ η hρ hη hρapp hηapp D hD C H AE AF T γ hγ γI hγI hγv Φ hΦ hFg hFred
  refine ⟨radius.choose, radius.choose_spec.1, ?_⟩
  intro U V W Z K hK hKell hclose
  refine Eq.trans ?_ hindex
  exact radius.choose_spec.2 U V W Z K hK hKell hclose

/-- The positive cutoff radius property for the prescribed native graph comparison. -/
def HasGradedGraphIndexRadius : Prop :=
    type_of% (exists_radius_smoothEquivariantAnalyticIndex_average_eq_at_graph_index
      IG E F A B σ hσ τ hτ σE hσE σF hσF h hInvariant k kInvariant hE hEInvariant hF hFInvariant
      hμInvariant e he₀ he₁ he f hf₀ hf₁ hf)

end AtiyahSinger
