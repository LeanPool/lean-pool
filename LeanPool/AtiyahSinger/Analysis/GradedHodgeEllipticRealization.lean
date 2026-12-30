/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.GradedDifferentialFormBundle

import all LeanPool.AtiyahSinger.Analysis.HodgeEllipticRealization

/-!
# Differential-operator realizations retaining the exterior derivative

Public module ID: M0698.

The original exterior derivatives and their selected metric codifferentials
are realized together in one family of native smooth form bundles. The actual
first-order principal maps are retained, including the factor `i` required by
`D_j = -i ∂_j`. This supplies the degreewise inputs for the finite parity sum.

Source: Lawson--Michelsohn, Spin Geometry, II.5 and III.5. The proof expands
the existing Hodge realization's local coordinate argument into an interface
that retains its derivative and symbol witnesses for the graded operator.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Filter IsManifold MeasureTheory Module Set
open scoped BigOperators Manifold ContDiff ComplexConjugate Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] (g : SmoothTangentMetric (n := n) (M := M))

private theorem exists_alternating_coordinate_contractions (n p : ℕ)
    [FiniteDimensional ℂ (EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℂ)]
    :
    let V := EuclideanSpace ℝ (Fin n)
    let W := V [⋀^Fin p]→L[ℝ] ℂ
    let W' := V [⋀^Fin (p + 1)]→L[ℝ] ℂ
    ∃ K : Fin n → W →L[ℂ] W', ∀ L : V →L[ℝ] W,
      ContinuousAlternatingMap.alternatizeUncurryFin L =
        ∑ j : Fin n, K j (L (EuclideanSpace.single j 1)) := by
  intro V W W'
  let K (j : Fin n) : W →L[ℂ] W' := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ContinuousAlternatingMap.alternatizeUncurryFin
        ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight a)
      map_add' := by
        intro a b
        have heq : (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (a + b) =
            (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight a +
              (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight b := by
          apply ContinuousLinearMap.ext
          intro y
          change (y j : ℝ) • (a + b) = (y j : ℝ) • a + (y j : ℝ) • b
          exact smul_add _ _ _
        rw [heq, ContinuousAlternatingMap.alternatizeUncurryFin_add]
      map_smul' := by
        intro c a
        have heq : (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (c • a) =
            c • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight a := by
          apply ContinuousLinearMap.ext
          intro y
          change (y j : ℝ) • (c • a) = c • ((y j : ℝ) • a)
          exact smul_comm _ _ _
        rw [heq, ContinuousAlternatingMap.alternatizeUncurryFin_smul]
        rfl }
  have hK (L : V →L[ℝ] W) :
      ContinuousAlternatingMap.alternatizeUncurryFin L =
        ∑ j : Fin n, K j (L (EuclideanSpace.single j 1)) := by
    have hL : L = ∑ j : Fin n,
        (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (L (EuclideanSpace.single j 1)) := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [sum_apply]
      change L y = ∑ j : Fin n, y j • L (EuclideanSpace.single j 1)
      calc
        L y = L (∑ j : Fin n, y j • EuclideanSpace.single j 1) := by
          congr 1
          simpa only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
            EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
            ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr y).symm
        _ = ∑ j : Fin n, y j • L (EuclideanSpace.single j 1) := by
          rw [map_sum]
          simp only [map_smul]
    conv_lhs => rw [hL]
    change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ)
      (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (L (EuclideanSpace.single j 1))) = _
    rw [map_sum]
    rfl
  exact ⟨K, hK⟩

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] in
private theorem transported_exteriorDerivative_isDifferentialOperator
    (rank : ℕ → ℕ)
    (core : (p : ℕ) → VectorBundleCore ℂ M (EuclideanSpace ℂ (Fin (rank p)))
      (atlas (EuclideanSpace ℝ (Fin n)) M))
    (coordinates : (p : ℕ) → (EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℂ) ≃L[ℂ]
      EuclideanSpace ℂ (Fin (rank p))) :
    letI : (p : ℕ) → ∀ x, NormedAddCommGroup ((core p).Fiber x) := fun p _ ↦
      inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin (rank p))))
    letI : (p : ℕ) → ∀ x, NormedSpace ℂ ((core p).Fiber x) := fun p _ ↦
      inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin (rank p))))
    (∀ p, IsSmoothComplexBundle (n := n) (r := rank p) (core p).Fiber) →
      (∀ p i, (core p).baseSet i = i.val.source) →
      (∀ p (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
        (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (x : M) (_ : x ∈ c.source)
        (a : DifferentialFormFiber (n := n) p x),
        ((core p).localTriv ⟨c, hc⟩ ⟨x, coordinates p a⟩).2 =
          coordinates p (a.compContinuousLinearMap
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
              𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c.symm (c x)))) →
      ∀ sectionEquiv : (p : ℕ) → SmoothDifferentialForm (n := n) M p ≃ₗ[ℂ]
          smoothSections (n := n) (r := rank p) (core p).Fiber,
        (∀ p u x, (sectionEquiv p u).val x = coordinates p (u.val x)) →
        ∀ p, IsDifferentialOperator (n := n) (r := rank p) (q := rank (p + 1))
          (core p).Fiber (core (p + 1)).Fiber 1
          ((sectionEquiv (p + 1)).toLinearMap.comp
            ((smoothFormExteriorDerivative p).comp (sectionEquiv p).symm.toLinearMap)) := by
  let (p : ℕ) : ∀ x, NormedAddCommGroup ((core p).Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin (rank p))))
  let (p : ℕ) : ∀ x, NormedSpace ℂ ((core p).Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin (rank p))))
  intro hSmooth hbase hchart sectionEquiv hsection p
  exact isDifferentialOperator_transportedExteriorDerivative p (rank p) (rank (p + 1))
    (core p) (core (p + 1)) (coordinates p) (coordinates (p + 1))
    (hSmooth p) (hSmooth (p + 1)) (hbase p) (hbase (p + 1)) (hchart p) (hchart (p + 1))
    (sectionEquiv p) (sectionEquiv (p + 1)) (hsection p) (hsection (p + 1))

-- Keep the complete degreewise coordinate realization in one native family.

/-- Actual exterior derivatives and codifferentials have compatible native first-order models. -/
theorem exists_smoothFormDifferential_bundleRealization :
    letI : IsSmoothPositiveMeasure (n := n) g.riemannianVolume :=
      g.isSmoothPositiveMeasure_riemannianVolume
    ∃ (rank : ℕ → ℕ)
      (core : (p : ℕ) → VectorBundleCore ℂ M (EuclideanSpace ℂ (Fin (rank p)))
        (atlas (EuclideanSpace ℝ (Fin n)) M))
      (coordinates : (p : ℕ) → (EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℂ) ≃L[ℂ]
        EuclideanSpace ℂ (Fin (rank p))),
      letI : (p : ℕ) → ∀ x, NormedAddCommGroup ((core p).Fiber x) := fun p _ ↦
        inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin (rank p))))
      letI : (p : ℕ) → ∀ x, NormedSpace ℂ ((core p).Fiber x) := fun p _ ↦
        inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin (rank p))))
      ∃ hSmooth : ∀ p, IsSmoothComplexBundle (n := n) (r := rank p) (core p).Fiber,
      letI : ∀ p, IsSmoothComplexBundle (n := n) (r := rank p) (core p).Fiber := hSmooth
      (∀ p i, (core p).baseSet i = i.val.source) ∧
      (∀ p (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
        (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (x : M) (_ : x ∈ c.source)
        (a : DifferentialFormFiber (n := n) p x),
        ((core p).localTriv ⟨c, hc⟩ ⟨x, coordinates p a⟩).2 =
          coordinates p (a.compContinuousLinearMap
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
              𝓘(ℝ, EuclideanSpace ℝ (Fin n)) c.symm (c x)))) ∧
      ∃ sectionEquiv : (p : ℕ) → SmoothDifferentialForm (n := n) M p ≃ₗ[ℂ]
          smoothSections (n := n) (r := rank p) (core p).Fiber,
        (∀ p u x, (sectionEquiv p u).val x = coordinates p (u.val x)) ∧
      ∃ metric : (p : ℕ) → SmoothHermitianMetric (n := n) (r := rank p) (core p).Fiber,
        (∀ p x a b, (metric p).pairing x a b =
          differentialFormInner g p x ((coordinates p).symm a) ((coordinates p).symm b)) ∧
      ∃ P : (p : ℕ) → DifferentialOperator (n := n) (r := rank p) (q := rank (p + 1))
          (core p).Fiber (core (p + 1)).Fiber 1,
        (∀ p u, (P p).toLinearMap (sectionEquiv p u) =
          sectionEquiv (p + 1) (smoothFormExteriorDerivative p u)) ∧
        (∀ p (x : M) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ)
          (a : DifferentialFormFiber (n := n) p x),
          (P p).principalSymbol x ξ (coordinates p a) = Complex.I •
            coordinates (p + 1) (ContinuousAlternatingMap.alternatizeUncurryFin
              (ξ.smulRight a))) ∧
        (∀ p u, ((P p).metricFormalAdjoint (μ := g.riemannianVolume)
            (metric p) (metric (p + 1))).toLinearMap (sectionEquiv (p + 1) u) =
          sectionEquiv p (smoothFormCodifferential g p u)) := by
  classical
  -- Stage 1: choose all degrees together, retaining the same sections and induced metrics.
  choose rank core coordinates hdata using
    (fun p : ℕ ↦ exists_smoothDifferentialForm_bundleModel g p)
  let normedGroup (p : ℕ) : ∀ x, NormedAddCommGroup ((core p).Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin (rank p))))
  let normedSpace (p : ℕ) : ∀ x, NormedSpace ℂ ((core p).Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin (rank p))))
  choose hSmooth hbase hchart sectionEquiv hsection metric hmetric using hdata
  have hdifferential :=
    transported_exteriorDerivative_isDifferentialOperator rank core coordinates
      hSmooth hbase hchart sectionEquiv hsection
  -- Stage 2: identify the actual first-order symbol by its scalar commutator.
  let P (p : ℕ) : DifferentialOperator (n := n) (r := rank p) (q := rank (p + 1))
      (core p).Fiber (core (p + 1)).Fiber 1 :=
    ⟨_, hdifferential p⟩
  let wedge (p : ℕ) (ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
      (EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℂ]
        (EuclideanSpace ℝ (Fin n) [⋀^Fin (p + 1)]→L[ℝ] ℂ) :=
    { toFun := fun a ↦ ContinuousAlternatingMap.alternatizeUncurryFin (ξ.smulRight a)
      map_add' := by
        intro a b
        have heq : ξ.smulRight (a + b) = ξ.smulRight a + ξ.smulRight b := by
          ext v w
          exact smul_add _ _ _
        rw [heq, ContinuousAlternatingMap.alternatizeUncurryFin_add]
      map_smul' := by
        intro c a
        have heq : ξ.smulRight (c • a) = c • ξ.smulRight a := by
          ext v w
          exact smul_comm _ _ _
        rw [heq, ContinuousAlternatingMap.alternatizeUncurryFin_smul]
        rfl }
  let A (p : ℕ) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ) :
      (core p).Fiber x →ₗ[ℂ] (core (p + 1)).Fiber x :=
    (coordinates (p + 1)).toLinearMap.comp
      ((wedge p ξ).comp (coordinates p).symm.toLinearMap)
  have hP (p : ℕ) (u : SmoothDifferentialForm (n := n) M p) :
      (P p).toLinearMap (sectionEquiv p u) =
        sectionEquiv (p + 1) (smoothFormExteriorDerivative p u) := by
    change sectionEquiv (p + 1)
      (smoothFormExteriorDerivative p ((sectionEquiv p).symm (sectionEquiv p u))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hsymbol (p : ℕ) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ) :
      (P p).principalSymbol x ξ = Complex.I • A p x ξ := by
    apply (P p).principalSymbol_eq_smul_of_leibniz (A p)
    intro φ hφ s t hst y
    let u := (sectionEquiv p).symm s
    let v := (sectionEquiv p).symm t
    have hu : sectionEquiv p u = s := (sectionEquiv p).apply_symm_apply s
    have hv : sectionEquiv p v = t := (sectionEquiv p).apply_symm_apply t
    have hvu (z : M) : v.val z = φ z • u.val z := by
      apply (coordinates p).injective
      change coordinates p (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℂ from
        v.val z) = coordinates p ((φ z : ℂ) •
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℂ from u.val z))
      exact (hsection p v z).symm.trans ((congrArg (fun w ↦ w.val z) hv).trans
        ((hst z).trans ((congrArg ((φ z : ℂ) • ·)
          ((congrArg (fun w ↦ w.val z) hu).symm.trans (hsection p u z))).trans
            ((coordinates p).map_smul (φ z : ℂ) _).symm)))
    have h := smoothFormExteriorDerivative_leibniz p φ hφ u v hvu y
    let dφ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ] ℝ :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) φ y
    rw [← hv, ← hu, hP, hP, hsection, hsection, hsection]
    change coordinates (p + 1) ((smoothFormExteriorDerivative p v).val y) =
      coordinates (p + 1) (wedge p dφ
        ((coordinates p).symm (coordinates p (u.val y)))) +
        (φ y : ℂ) • coordinates (p + 1) ((smoothFormExteriorDerivative p u).val y)
    have hc := congrArg (coordinates (p + 1)) h
    let applyWedge (w : DifferentialFormFiber (n := n) p y) :=
      coordinates (p + 1) (wedge p dφ w)
    let tail := (φ y : ℂ) • coordinates (p + 1) ((smoothFormExteriorDerivative p u).val y)
    have hsum := ((coordinates (p + 1)).map_add (wedge p dφ (u.val y))
      ((φ y : ℂ) • (smoothFormExteriorDerivative p u).val y)).trans
      (congrArg (applyWedge (u.val y) + ·) ((coordinates (p + 1)).map_smul (φ y : ℂ)
        ((smoothFormExteriorDerivative p u).val y)))
    exact (hc.trans hsum).trans (congrArg (fun w ↦ applyWedge w + tail)
      ((coordinates p).symm_apply_apply (u.val y)).symm)
  -- Stage 3: use the same normed fiber structures as in the chosen bundle models.
  let pairing (p : ℕ) := @SmoothHermitianMetric.sectionPairing n (rank p) M _ _
    (core p).Fiber (normedGroup p) (normedSpace p) _ _ _ (metric p) _ g.riemannianVolume
  have hpair (p : ℕ) (u v : SmoothDifferentialForm (n := n) M p) :
      pairing p (sectionEquiv p u) (sectionEquiv p v) = smoothFormPairing g p u v := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      have hu := (congrArg (coordinates p).symm (hsection p u x)).trans
        ((coordinates p).symm_apply_apply (u.val x))
      have hv := (congrArg (coordinates p).symm (hsection p v x)).trans
        ((coordinates p).symm_apply_apply (v.val x))
      exact (hmetric p x _ _).trans (congrArg₂ (differentialFormInner g p x) hu hv)
  have measureSmooth : IsSmoothPositiveMeasure (n := n) g.riemannianVolume :=
    g.isSmoothPositiveMeasure_riemannianVolume
  let Q (p : ℕ) := @DifferentialOperator.metricFormalAdjoint n (rank p) (rank (p + 1)) M _ _
    (core p).Fiber (normedGroup p) (normedSpace p) _ _ _
    (core (p + 1)).Fiber (normedGroup (p + 1)) (normedSpace (p + 1)) _ _ _
    _ _ _ _ _ _ (hSmooth p) g.riemannianVolume measureSmooth (metric p) (metric (p + 1)) 1 (P p)
  have hQ (p : ℕ) (u : SmoothDifferentialForm (n := n) M (p + 1)) :
      (Q p).toLinearMap (sectionEquiv (p + 1) u) =
        sectionEquiv p (smoothFormCodifferential g p u) := by
    let δ : SmoothDifferentialForm (n := n) M (p + 1) →ₗ[ℂ]
        SmoothDifferentialForm (n := n) M p :=
      (sectionEquiv p).symm.toLinearMap.comp
        ((Q p).toLinearMap.comp (sectionEquiv (p + 1)).toLinearMap)
    have hδ (v : SmoothDifferentialForm (n := n) M (p + 1)) :
        (Q p).toLinearMap (sectionEquiv (p + 1) v) = sectionEquiv p (δ v) :=
      ((sectionEquiv p).apply_symm_apply _).symm
    have heq : δ = smoothFormCodifferential g p := by
      apply (existsUnique_smoothFormCodifferential g p).unique
      · intro v w _hv
        have hadj := @DifferentialOperator.isMetricFormalAdjoint_metricFormalAdjoint
          n (rank p) (rank (p + 1)) M _ _
          (core p).Fiber (normedGroup p) (normedSpace p) _ _ _
          (core (p + 1)).Fiber (normedGroup (p + 1)) (normedSpace (p + 1)) _ _ _
          _ _ _ _ _ _ (hSmooth p) g.riemannianVolume measureSmooth (metric p) (metric (p + 1))
          1 (P p) (sectionEquiv p v) (sectionEquiv (p + 1) w)
        change pairing (p + 1) ((P p).toLinearMap (sectionEquiv p v)) (sectionEquiv (p + 1) w) =
          pairing p (sectionEquiv p v) ((Q p).toLinearMap (sectionEquiv (p + 1) w)) at hadj
        rw [hP, hδ, hpair, hpair] at hadj
        exact hadj
      · exact (existsUnique_smoothFormCodifferential g p).exists.choose_spec
    rw [← heq]
    exact hδ u
  refine ⟨rank, core, coordinates, hSmooth, hbase, hchart, sectionEquiv, hsection,
    metric, hmetric, P, hP, ?_, ?_⟩
  · intro p x ξ a
    rw [hsymbol]
    change Complex.I • coordinates (p + 1)
      (wedge p ξ ((coordinates p).symm (coordinates p a))) = _
    exact congrArg (fun w : DifferentialFormFiber (n := n) p x ↦
      Complex.I • coordinates (p + 1) (wedge p ξ w)) ((coordinates p).symm_apply_apply a)
  · intro p u
    exact hQ p u

end AtiyahSinger
