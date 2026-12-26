/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.GradedHodgePrincipalAssembly
public import LeanPool.AtiyahSinger.Geometry.DifferentialFormExteriorAdjoint

/-!
# A native first-order realization of the original positive Hodge operator

Public module ID: M0858.

The finite even and odd form bundles retain the original total-form grading,
pointwise coordinates and normalized metrics. Their adjacent-degree blocks are
the actual exterior derivatives and their actual metric formal adjoints. Finite
matrix assembly realizes precisely the already defined positive Hodge operator
as an order-one PDO, with its actual homogeneous symbol on those same witnesses.
The independently proved normalized wedge/contraction adjunction fixes the
lowering term, and no additional symbol or adjunction hypothesis is assumed.

Source: Lawson--Michelsohn, Spin Geometry, II.5 and III.5, with the native finite
bundle and operator transport spelled out as an implementation supplement.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped BigOperators DirectSum Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] (g : SmoothTangentMetric (n := n) (M := M))

private theorem zero_operator_principal_regularized
    (A B : SmoothFiniteComplexBundle (n := n) M)
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ] (m : ℝ)
    (R : QuantizationPresentation (n := n) (r := A.rank) (q := B.rank) A.Fiber B.Fiber) :
    let P : PseudodifferentialOperator (n := n) (r := A.rank) (q := B.rank) A.Fiber B.Fiber μ m :=
      ⟨0, isPseudodifferentialOperator_zero _ _ _ m⟩
    let a : homogeneousGlobalSymbolSpace (n := n) (r := A.rank) (q := B.rank)
        A.Fiber B.Fiber m := 0
    P.principalSymbol = globalPrincipalSymbolClass A.Fiber B.Fiber m
      (R.regularizedSymbol m a.val a.property.1 a.property.2) := by
  intro P a
  have hs : R.regularizedSymbol m a.val a.property.1 a.property.2 = 0 := by
    apply Subtype.ext
    change R.regularizedSymbolFunction 0 = 0
    simpa only [zero_smul] using R.regularizedSymbolFunction_smul 0
      (0 : GlobalSymbolFunction (n := n) A.Fiber B.Fiber)
  change (principalSymbolLinearMap A.Fiber B.Fiber μ m) 0 = _
  rw [map_zero, hs, map_zero]

private theorem transported_pairing_apply {A B : Type*} (e : A ≃ B)
    (p : B → B → ℂ) (q : A → A → ℂ)
    (h : ∀ a b, p a b = q (e.symm a) (e.symm b)) (u v : A) :
    p (e u) (e v) = q u v :=
  (h (e u) (e v)).trans (congrArg₂ q (e.symm_apply_apply u) (e.symm_apply_apply v))

private theorem eq_of_same_hermitian_pairing {W : Type*} [AddCommGroup W] [Module ℂ W]
    (form : InnerProductSpace.Core ℂ W) (a b : W)
    (h : ∀ w, form.inner w a = form.inner w b) : a = b := by
  let : InnerProductSpace.Core ℂ W := form
  apply sub_eq_zero.mp
  apply form.definite
  exact (InnerProductSpace.Core.inner_sub_right (a - b) a b).trans
    (sub_eq_zero.mpr (h (a - b)))

/-- The degreewise principal map of d plus its metric adjoint, at the specified metric covector. -/
def differentialFormHodgeSymbolComponent (p q : ℕ) (x : M)
    (v : EuclideanSpace ℝ (Fin n))
    (α : DifferentialFormFiber (n := n) p x) : DifferentialFormFiber (n := n) q x :=
  if hraise : q = p + 1 then by
    subst q
    exact Complex.I • ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (n := p) ((g.inner x v).smulRight α)
  else if hlower : p = q + 1 then by
    subst p
    exact -Complex.I • α.curryLeft v
  else 0

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem differentialFormHodgeSymbolComponent_raise (p : ℕ) (x : M)
    (v : EuclideanSpace ℝ (Fin n)) (α : DifferentialFormFiber (n := n) p x) :
    differentialFormHodgeSymbolComponent g p (p + 1) x v α =
      Complex.I • ContinuousAlternatingMap.alternatizeUncurryFin
        (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (n := p)
        ((g.inner x v).smulRight α) := by
  simp [differentialFormHodgeSymbolComponent]
  rfl

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem differentialFormHodgeSymbolComponent_lower (p : ℕ) (x : M)
    (v : EuclideanSpace ℝ (Fin n)) (α : DifferentialFormFiber (n := n) (p + 1) x) :
    differentialFormHodgeSymbolComponent g (p + 1) p x v α =
      -Complex.I • α.curryLeft v := by
  have h : p ≠ p + 1 + 1 := by omega
  simp [differentialFormHodgeSymbolComponent, h]
  rfl

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem differentialFormHodgeSymbolComponent_of_ne (p q : ℕ) (x : M)
    (v : EuclideanSpace ℝ (Fin n)) (α : DifferentialFormFiber (n := n) p x)
    (hraise : q ≠ p + 1) (hlower : p ≠ q + 1) :
    differentialFormHodgeSymbolComponent g p q x v α = 0 := by
  simp only [differentialFormHodgeSymbolComponent, dite_eq_right hraise, dite_eq_right hlower]

private theorem firstOrderPrincipalSymbol_of_equal_operator
    (A B : SmoothFiniteComplexBundle (n := n) M)
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ] (t : ℝ) (ht : t = 1)
    (P₀ : PseudodifferentialOperator (n := n) (r := A.rank) (q := B.rank)
      A.Fiber B.Fiber μ t)
    (a₀ : homogeneousGlobalSymbolSpace (n := n) (r := A.rank) (q := B.rank)
      A.Fiber B.Fiber t)
    (P₁ : PseudodifferentialOperator (n := n) (r := A.rank) (q := B.rank)
      A.Fiber B.Fiber μ 1)
    (a₁ : homogeneousGlobalSymbolSpace (n := n) (r := A.rank) (q := B.rank)
      A.Fiber B.Fiber 1)
    (hP : P₀.toLinearMap = P₁.toLinearMap) (ha : a₀.val = a₁.val)
    (R : QuantizationPresentation (n := n) (r := A.rank) (q := B.rank)
      A.Fiber B.Fiber)
    (hprincipal : P₀.principalSymbol =
      globalPrincipalSymbolClass A.Fiber B.Fiber t
        (R.regularizedSymbol t a₀.val a₀.property.1 a₀.property.2)) :
    P₁.principalSymbol = globalPrincipalSymbolClass A.Fiber B.Fiber 1
      (R.regularizedSymbol 1 a₁.val a₁.property.1 a₁.property.2) := by
  subst t
  have haa : a₀ = a₁ := Subtype.ext ha
  subst a₀
  exact (P₁.principalSymbol_eq_of_toLinearMap_eq μ P₀ hP.symm).trans hprincipal

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem pairing_exterior_eq_pairing_interior
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {p : ℕ} (x : M) (v : EuclideanSpace ℝ (Fin n))
    (α : DifferentialFormFiber (n := n) p x) (β : DifferentialFormFiber (n := n) (p + 1) x)
    (e : DifferentialFormFiber (n := n) p x ≃ₗ[ℂ] U)
    (f : DifferentialFormFiber (n := n) (p + 1) x ≃ₗ[ℂ] W)
    (metricE : InnerProductSpace.Core ℂ U) (metricF : InnerProductSpace.Core ℂ W)
    (he : ∀ u w, metricE.inner u w = differentialFormInner g p x (e.symm u) (e.symm w))
    (hf : ∀ u w, metricF.inner u w = differentialFormInner g (p + 1) x (f.symm u) (f.symm w)) :
    let exterior : DifferentialFormFiber (n := n) (p + 1) x :=
      ContinuousAlternatingMap.alternatizeUncurryFin
        (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (n := p) ((g.inner x v).smulRight α)
    let interior : DifferentialFormFiber (n := n) p x := β.curryLeft v
    metricF.inner (Complex.I • f exterior) (f β) =
      metricE.inner (e α) (e (-Complex.I • interior)) := by
  intro exterior interior
  let : InnerProductSpace.Core ℂ U := metricE
  rw [metricF.smul_left, Complex.conj_I, e.map_smul, InnerProductSpace.Core.inner_smul_right]
  congr 1
  rw [hf, he, f.symm_apply_apply, f.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
  exact differentialFormInner_alternatizeUncurryFin g p x v α β

private theorem exists_HodgeDirac_degree_entries :
    letI : IsSmoothPositiveMeasure (n := n) g.riemannianVolume :=
      g.isSmoothPositiveMeasure_riemannianVolume
    ∃ A : ℕ → SmoothFiniteComplexBundle (n := n) M,
      ∃ coordinates : ∀ (p : ℕ) (x : M),
          DifferentialFormFiber (n := n) p x ≃L[ℂ] (A p).Fiber x,
        ∃ sectionEquiv : ∀ p, SmoothDifferentialForm (n := n) M p ≃ₗ[ℂ]
            smoothSections (n := n) (r := (A p).rank) (A p).Fiber,
          (∀ p u x, (sectionEquiv p u).val x = coordinates p x (u.val x)) ∧
          ∃ edge : ∀ p q, PseudodifferentialOperator (n := n) (r := (A p).rank) (q := (A q).rank)
              (A p).Fiber (A q).Fiber g.riemannianVolume 1,
            ∃ symbol : ∀ p q, homogeneousGlobalSymbolSpace (n := n) (r := (A p).rank)
                (q := (A q).rank) (A p).Fiber (A q).Fiber 1,
              (∀ p q (R : QuantizationPresentation (n := n) (r := (A p).rank) (q := (A q).rank)
                    (A p).Fiber (A q).Fiber),
                (edge p q).principalSymbol = globalPrincipalSymbolClass (A p).Fiber (A q).Fiber 1
                  (R.regularizedSymbol 1 (symbol p q).val (symbol p q).property.1
                    (symbol p q).property.2)) ∧
              (∀ p q x v α, (symbol p q).val x (g.inner x v) (coordinates p x α) =
                coordinates q x (differentialFormHodgeSymbolComponent g p q x v α)) ∧
              ∀ p q u, (edge p q).toLinearMap (sectionEquiv p u) =
                sectionEquiv q ((totalFormHodgeDirac g
                  (DirectSum.lof ℂ ℕ (SmoothDifferentialForm (n := n) M) p u)) q) := by
  classical
  let : IsSmoothPositiveMeasure (n := n) g.riemannianVolume :=
    g.isSmoothPositiveMeasure_riemannianVolume
  -- Choose one actual degreewise family containing both d and its selected adjoint.
  obtain ⟨rank, core, coordinates, hdata⟩ := exists_smoothFormDifferential_bundleRealization g
  let normedGroup (p : ℕ) : ∀ x, NormedAddCommGroup ((core p).Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin (rank p))))
  let normedSpace (p : ℕ) : ∀ x, NormedSpace ℂ ((core p).Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin (rank p))))
  obtain ⟨hSmooth, _, _, sectionEquiv, hsection, metric, hmetric, D, hD, hDsymbol, hAdj⟩ := hdata
  let smoothBundle (p : ℕ) : IsSmoothComplexBundle (n := n) (r := rank p) (core p).Fiber :=
    hSmooth p
  let A (p : ℕ) : SmoothFiniteComplexBundle (n := n) M :=
    { rank := rank p
      Fiber := (core p).Fiber }
  -- Each matrix entry is an original adjacent derivative, its original adjoint, or zero.
  let adjoint (p : ℕ) := @DifferentialOperator.metricFormalAdjoint
    n (rank p) (rank (p + 1)) M _ _
    (core p).Fiber (normedGroup p) (normedSpace p) _ _ _
    (core (p + 1)).Fiber (normedGroup (p + 1)) (normedSpace (p + 1)) _ _ _
    _ _ _ _ _ _ (hSmooth p) g.riemannianVolume _ (metric p) (metric (p + 1)) 1 (D p)
  have hSymbolAdjoint (p : ℕ) := @DifferentialOperator.principalSymbol_metricFormalAdjoint_pairing
    n (rank p) (rank (p + 1)) M _ _
    (core p).Fiber (normedGroup p) (normedSpace p) _ _ _
    (core (p + 1)).Fiber (normedGroup (p + 1)) (normedSpace (p + 1)) _ _ _ _ _ _ _ _ _
    (hSmooth p) (hSmooth (p + 1)) g.riemannianVolume _ (metric p) (metric (p + 1)) 1 (D p)
  let pair (p : ℕ) := @SmoothHermitianMetric.pairing n (rank p) M _ _
    (core p).Fiber (normedGroup p) (normedSpace p) _ _ _ (metric p)
  let pointMetric (p : ℕ) := @SmoothHermitianMetric.toCore n (rank p) M _ _
    (core p).Fiber (normedGroup p) (normedSpace p) _ _ _ (metric p)
  let Dpdo (p : ℕ) : PseudodifferentialOperator (n := n) (r := rank p)
      (q := rank (p + 1)) (core p).Fiber (core (p + 1)).Fiber g.riemannianVolume 1 :=
    ⟨(D p).toLinearMap, by
      simpa only [Nat.cast_one] using
        (D p).isPseudodifferentialOperator (μ := g.riemannianVolume)⟩
  let Qpdo (p : ℕ) : PseudodifferentialOperator (n := n) (r := rank (p + 1))
      (q := rank p) (core (p + 1)).Fiber (core p).Fiber g.riemannianVolume 1 :=
    ⟨(adjoint p).toLinearMap, by
      simpa only [Nat.cast_one] using (adjoint p).isPseudodifferentialOperator
        (μ := g.riemannianVolume)⟩
  let edge (p q : ℕ) : PseudodifferentialOperator (n := n) (r := rank p)
      (q := rank q) (core p).Fiber (core q).Fiber g.riemannianVolume 1 :=
    if hraise : q = p + 1 then by
      subst q
      exact Dpdo p
    else if hlower : p = q + 1 then by
      subst p
      exact Qpdo q
    else ⟨0, isPseudodifferentialOperator_zero _ _ _ 1⟩
  -- Identify the adjoint symbol by the same normalized metric, fixing the lowering sign.
  have hQsymbol (p : ℕ) (x : M)
      (v : EuclideanSpace ℝ (Fin n))
      (β : DifferentialFormFiber (n := n) (p + 1) x) :
      (adjoint p).principalSymbol x (g.inner x v) (coordinates (p + 1) β) =
          coordinates p (-Complex.I • β.curryLeft v) := by
    let adj := (adjoint p).principalSymbol x (g.inner x v) (coordinates (p + 1) β)
    let target : (core p).Fiber x := coordinates p (-Complex.I • β.curryLeft v)
    have hpair (w : (core p).Fiber x) :
        pair p x w adj = pair p x w target := by
      obtain ⟨α, rfl⟩ := (coordinates p).surjective w
      rw [show pair p x (coordinates p α) adj =
        pair (p + 1) x
          ((D p).principalSymbol x (g.inner x v) (coordinates p α))
          (coordinates (p + 1) β) from
            (hSymbolAdjoint p x (g.inner x v) (coordinates p α) (coordinates (p + 1) β)).symm]
      refine (congrArg (fun a ↦ pair (p + 1) x a (coordinates (p + 1) β))
        (hDsymbol p x (g.inner x v) α)).trans ?_
      exact pairing_exterior_eq_pairing_interior g x v α β (coordinates p).toLinearEquiv
        (coordinates (p + 1)).toLinearEquiv (pointMetric p x) (pointMetric (p + 1) x)
        (hmetric p x) (hmetric (p + 1) x)
    exact eq_of_same_hermitian_pairing (pointMetric p x) adj target hpair
  let dsymbol (p : ℕ) : homogeneousGlobalSymbolSpace (n := n) (r := rank p)
      (q := rank (p + 1)) (core p).Fiber (core (p + 1)).Fiber 1 :=
    ⟨(D p).principalSymbolFunction, (D p).isSmoothOffZeroGlobalSymbol_principalSymbolFunction,
      by simpa only [Nat.cast_one] using (D p).isHomogeneousGlobalSymbol_principalSymbolFunction⟩
  let qsymbol (p : ℕ) : homogeneousGlobalSymbolSpace (n := n) (r := rank (p + 1))
      (q := rank p) (core (p + 1)).Fiber (core p).Fiber 1 :=
    ⟨(adjoint p).principalSymbolFunction,
      (adjoint p).isSmoothOffZeroGlobalSymbol_principalSymbolFunction,
      by simpa only [Nat.cast_one] using
        (adjoint p).isHomogeneousGlobalSymbol_principalSymbolFunction⟩
  let asymbol (p q : ℕ) : homogeneousGlobalSymbolSpace (n := n) (r := rank p)
      (q := rank q) (core p).Fiber (core q).Fiber 1 :=
    if hraise : q = p + 1 then by
      subst q
      exact dsymbol p
    else if hlower : p = q + 1 then by
      subst p
      exact qsymbol q
    else 0
  have hasymbol (p q : ℕ) (R : QuantizationPresentation (n := n)
      (r := rank p) (q := rank q) (core p).Fiber (core q).Fiber) :
      (edge p q).principalSymbol = globalPrincipalSymbolClass (core p).Fiber (core q).Fiber 1
        (R.regularizedSymbol 1 (asymbol p q).val
          (asymbol p q).property.1 (asymbol p q).property.2) := by
    by_cases hraise : q = p + 1
    · subst q
      simp only [edge, asymbol, dite_eq_left rfl]
      exact firstOrderPrincipalSymbol_of_equal_operator (A p) (A (p + 1))
        g.riemannianVolume ((1 : ℕ) : ℝ) (Nat.cast_one)
        ((D p).toPseudodifferentialOperator g.riemannianVolume)
        ⟨(D p).principalSymbolFunction, (D p).isSmoothOffZeroGlobalSymbol_principalSymbolFunction,
          (D p).isHomogeneousGlobalSymbol_principalSymbolFunction⟩
        (Dpdo p) (dsymbol p) rfl rfl R
        ((D p).principalSymbol_eq_regularizedSymbol g.riemannianVolume R)
    · by_cases hlower : p = q + 1
      · subst p
        simp only [edge, asymbol, dite_eq_right hraise, dite_true]
        let Q := adjoint q
        exact firstOrderPrincipalSymbol_of_equal_operator (A (q + 1)) (A q)
          g.riemannianVolume ((1 : ℕ) : ℝ) (Nat.cast_one)
          (Q.toPseudodifferentialOperator g.riemannianVolume)
          ⟨Q.principalSymbolFunction, Q.isSmoothOffZeroGlobalSymbol_principalSymbolFunction,
            Q.isHomogeneousGlobalSymbol_principalSymbolFunction⟩
          (Qpdo q) (qsymbol q) rfl rfl R
          (Q.principalSymbol_eq_regularizedSymbol g.riemannianVolume R)
      · simp only [edge, asymbol, dite_eq_right hraise, dite_eq_right hlower]
        exact zero_operator_principal_regularized (A p) (A q) g.riemannianVolume 1 R
  have hasymbolValue (p q : ℕ) (x : M)
      (v : EuclideanSpace ℝ (Fin n))
      (α : DifferentialFormFiber (n := n) p x) :
      (asymbol p q).val x (g.inner x v) (coordinates p α) =
        coordinates q (differentialFormHodgeSymbolComponent g p q x v α) := by
    by_cases hraise : q = p + 1
    · subst q
      let exterior := ContinuousAlternatingMap.alternatizeUncurryFin
        (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (n := p) ((g.inner x v).smulRight α)
      have hcomponent : differentialFormHodgeSymbolComponent g p (p + 1) x v α =
          Complex.I • exterior := differentialFormHodgeSymbolComponent_raise g p x v α
      simp only [asymbol, dite_eq_left rfl]
      exact (hDsymbol p x (g.inner x v) α).trans
        (((coordinates (p + 1)).map_smul Complex.I exterior).symm.trans
          (congrArg (coordinates (p + 1)) hcomponent.symm))
    · by_cases hlower : p = q + 1
      · subst p
        have hcomponent : differentialFormHodgeSymbolComponent g (q + 1) q x v α =
            -Complex.I • α.curryLeft v := differentialFormHodgeSymbolComponent_lower g q x v α
        simp only [asymbol, dite_eq_right hraise, dite_true]
        exact (hQsymbol q x v α).trans (congrArg (coordinates q) hcomponent.symm)
      · have hcomponent : differentialFormHodgeSymbolComponent g p q x v α = 0 :=
          differentialFormHodgeSymbolComponent_of_ne g p q x v α hraise hlower
        simp only [asymbol, dite_eq_right hraise, dite_eq_right hlower]
        exact ((coordinates q).map_zero).symm.trans (congrArg (coordinates q) hcomponent.symm)
  let lof (p : ℕ) := DirectSum.lof ℂ ℕ (SmoothDifferentialForm (n := n) M) p
  have hedge (p q : ℕ) (u : SmoothDifferentialForm (n := n) M p) :
      (edge p q).toLinearMap (sectionEquiv p u) =
        sectionEquiv q ((totalFormHodgeDirac g (lof p u)) q) := by
    have hsectionZero (j : ℕ) : sectionEquiv j 0 = 0 :=
      (sectionEquiv j).toLinearMap.map_zero
    simp only [lof, totalFormHodgeDirac, LinearMap.add_apply, totalFormExteriorDerivative,
      totalFormCodifferential, DirectSum.toModule_lof, LinearMap.comp_apply]
    cases p with
    | zero =>
        by_cases hq : q = 1
        · subst q
          simpa [edge, Dpdo, DirectSum.lof_eq_of] using hD 0 u
        · simp [edge, hq, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hsectionZero]
    | succ p =>
        by_cases hq : q = (p + 1) + 1
        · subst q
          have hne : p ≠ (p + 1) + 1 := by omega
          simpa [edge, Dpdo, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne,
            Ne.symm hne] using hD (p + 1) u
        · by_cases hqp : q = p
          · subst q
            have hn : ¬p = p + 1 + 1 := by omega
            have h := hAdj p u
            change (adjoint p).toLinearMap (sectionEquiv (p + 1) u) =
              sectionEquiv p (smoothFormCodifferential g p u) at h
            simpa [edge, hn, Qpdo, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne] using h
          · simp [edge, hq, Ne.symm hqp,
              DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hqp, hsectionZero]
  exact ⟨A, fun p _ ↦ coordinates p, sectionEquiv, hsection,
    edge, asymbol, hasymbol, hasymbolValue, hedge⟩

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem evenSmoothDifferentialForm_eq_sum
    (u : evenSmoothDifferentialForms (n := n) (M := M)) :
    let EvenDegree := {p : Fin (n + 1) // Even p.val}
    let lof (p : ℕ) := DirectSum.lof ℂ ℕ (SmoothDifferentialForm (n := n) M) p
    u.val = ∑ p : EvenDegree, lof p.val.val (u.val p.val.val) := by
  classical
  intro EvenDegree lof
  have hhigh (p : ℕ) (hp : n < p) (u : SmoothDifferentialForm (n := n) M p) : u = 0 := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext_alternating
    intro v hv
    have hcard := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin] at hcard
    omega
  apply DFinsupp.ext
  intro q
  change (DirectSum.component ℂ ℕ (SmoothDifferentialForm (n := n) M) q) u.val =
    (DirectSum.component ℂ ℕ (SmoothDifferentialForm (n := n) M) q)
      (∑ p : EvenDegree, lof p.val.val (u.val p.val.val))
  rw [map_sum]
  change u.val q = ∑ p : EvenDegree, (lof p.val.val (u.val p.val.val)) q
  by_cases hq : q < n + 1
  · by_cases he : Even q
    · let p₀ : EvenDegree := ⟨⟨q, hq⟩, he⟩
      rw [Finset.sum_eq_single p₀]
      · simp [lof, p₀]
      · intro p _ hp
        change (DirectSum.of (SmoothDifferentialForm (n := n) M) p.val.val
          (u.val p.val.val)) q = 0
        apply DirectSum.of_eq_of_ne
        intro heq
        apply hp
        apply Subtype.ext
        exact Fin.ext heq.symm
      · simp
    · rw [u.property q (Nat.not_even_iff_odd.mp he)]
      symm
      apply Finset.sum_eq_zero
      intro p _
      change (DirectSum.of (SmoothDifferentialForm (n := n) M) p.val.val
        (u.val p.val.val)) q = 0
      apply DirectSum.of_eq_of_ne
      intro hp
      exact he (hp ▸ p.property)
  · rw [hhigh q (by omega) (u.val q)]
    symm
    apply Finset.sum_eq_zero
    intro p _
    change (DirectSum.of (SmoothDifferentialForm (n := n) M) p.val.val
      (u.val p.val.val)) q = 0
    apply DirectSum.of_eq_of_ne
    have hp := p.val.isLt
    omega

-- Retain dependent degree coordinates, the two native sums and the original total operator.
/-- The original positive Hodge operator is an actual first-order PDO on its finite form bundles. -/
theorem exists_positiveHodgeDirac_nativeRealization :
    letI : IsSmoothPositiveMeasure (n := n) g.riemannianVolume :=
      g.isSmoothPositiveMeasure_riemannianVolume
    ∃ E F : SmoothFiniteComplexBundle (n := n) M,
    ∃ e : ∀ x, ((p : {p : Fin (n + 1) // Even p.val}) →
        DifferentialFormFiber (n := n) p.val.val x) ≃ₗ[ℂ] E.Fiber x,
    ∃ f : ∀ x, ((p : {p : Fin (n + 1) // Odd p.val}) →
        DifferentialFormFiber (n := n) p.val.val x) ≃ₗ[ℂ] F.Fiber x,
    ∃ Φ : evenSmoothDifferentialForms (n := n) (M := M) ≃ₗ[ℂ]
        smoothSections (n := n) (r := E.rank) E.Fiber,
      (∀ u x, (Φ u).val x = e x (fun p ↦ (u.val p.val.val).val x)) ∧
    ∃ Ψ : oddSmoothDifferentialForms (n := n) (M := M) ≃ₗ[ℂ]
        smoothSections (n := n) (r := F.rank) F.Fiber,
      (∀ u x, (Ψ u).val x = f x (fun p ↦ (u.val p.val.val).val x)) ∧
    ∃ h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber,
    ∃ k : SmoothHermitianMetric (n := n) (r := F.rank) F.Fiber,
      (∀ x a b, h.pairing x (e x a) (e x b) =
        ∑ p, differentialFormInner g p.val.val x (a p) (b p)) ∧
      (∀ x a b, k.pairing x (f x a) (f x b) =
        ∑ p, differentialFormInner g p.val.val x (a p) (b p)) ∧
    ∃ P : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank)
        E.Fiber F.Fiber g.riemannianVolume 1,
      (∀ u, P.toLinearMap (Φ u) = Ψ (positiveHodgeDirac g u)) ∧
    ∃ b : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
        E.Fiber F.Fiber 1,
      (∀ (x : M) (v : EuclideanSpace ℝ (Fin n)) u,
        b.val x (g.inner x v) (e x u) = f x (fun q ↦ ∑ p,
          differentialFormHodgeSymbolComponent g p.val.val q.val.val x v (u p))) ∧
      ∀ R : QuantizationPresentation (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber,
        P.principalSymbol = globalPrincipalSymbolClass E.Fiber F.Fiber 1
          (R.regularizedSymbol 1 b.val b.property.1 b.property.2) := by
  classical
  let : IsSmoothPositiveMeasure (n := n) g.riemannianVolume :=
    g.isSmoothPositiveMeasure_riemannianVolume
  let EvenDegree := {p : Fin (n + 1) // Even p.val}
  let OddDegree := {p : Fin (n + 1) // Odd p.val}
  obtain ⟨A, coordinates, sectionEquiv, hsection, edge, asymbol, hasymbol, hasymbolValue, hedge⟩ :=
    exists_HodgeDirac_degree_entries g
  have hsectionInv (p : ℕ) (u : smoothSections (n := n) (r := (A p).rank) (A p).Fiber)
      (x : M) : ((sectionEquiv p).symm u).val x = (coordinates p x).symm (u.val x) := by
    have h := hsection p ((sectionEquiv p).symm u) x
    rw [(sectionEquiv p).apply_symm_apply] at h
    exact ((coordinates p x).symm_apply_apply _).symm.trans (congrArg (coordinates p x).symm h.symm)
  -- Both finite native bundles keep all original homogeneous coordinates and pairings.
  obtain ⟨r, Z, c, hZ⟩ :=
    exists_finiteDifferentialForm_bundleModel g (fun p : EvenDegree ↦ p.val.val)
  let : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin r)))
  let : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin r)))
  obtain ⟨hZS, _, _, Φ₀, hΦ₀, h, hh⟩ := hZ
  let : IsSmoothComplexBundle (n := n) (r := r) Z.Fiber := hZS
  obtain ⟨q, Y, d, hY⟩ :=
    exists_finiteDifferentialForm_bundleModel g (fun p : OddDegree ↦ p.val.val)
  let : ∀ x, NormedAddCommGroup (Y.Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin q)))
  let : ∀ x, NormedSpace ℂ (Y.Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin q)))
  obtain ⟨hYS, _, _, Ψ₀, hΨ₀, k, hk⟩ := hY
  let : IsSmoothComplexBundle (n := n) (r := q) Y.Fiber := hYS
  let E : SmoothFiniteComplexBundle (n := n) M := { rank := r, Fiber := Z.Fiber }
  let F : SmoothFiniteComplexBundle (n := n) M := { rank := q, Fiber := Y.Fiber }
  obtain ⟨⟨evenEquiv, hEvenEquiv⟩, ⟨oddEquiv, hOddEquiv⟩⟩ :=
    exists_finiteParityDifferentialForm_equiv (n := n) (M := M)
  let Φ := evenEquiv.trans Φ₀
  let Ψ := oddEquiv.trans Ψ₀
  let e (x : M) : ((p : EvenDegree) → DifferentialFormFiber (n := n) p.val.val x) ≃ₗ[ℂ] E.Fiber x :=
    c.toLinearEquiv
  let f (x : M) : ((p : OddDegree) → DifferentialFormFiber (n := n) p.val.val x) ≃ₗ[ℂ] F.Fiber x :=
    d.toLinearEquiv
  let Φsum := (LinearEquiv.piCongrRight (fun p : EvenDegree ↦
    (sectionEquiv p.val.val).symm)).trans Φ₀
  let Ψsum := (LinearEquiv.piCongrRight (fun p : OddDegree ↦
    (sectionEquiv p.val.val).symm)).trans Ψ₀
  let esum (x : M) : ((p : EvenDegree) → (A p.val.val).Fiber x) ≃ₗ[ℂ] E.Fiber x :=
    (LinearEquiv.piCongrRight (fun p : EvenDegree ↦
      (coordinates p.val.val x).symm.toLinearEquiv)).trans (e x)
  let fsum (x : M) : ((p : OddDegree) → (A p.val.val).Fiber x) ≃ₗ[ℂ] F.Fiber x :=
    (LinearEquiv.piCongrRight (fun p : OddDegree ↦
      (coordinates p.val.val x).symm.toLinearEquiv)).trans (f x)
  have hΦsum : ∀ u x, (Φsum u).val x = esum x (fun p ↦ (u p).val x) := by
    intro u x
    change (Φ₀ (fun p ↦ (sectionEquiv p.val.val).symm (u p))).val x = _
    rw [hΦ₀]
    apply congrArg c
    funext p
    exact hsectionInv p.val.val (u p) x
  have hΨsum : ∀ u x, (Ψsum u).val x = fsum x (fun p ↦ (u p).val x) := by
    intro u x
    change (Ψ₀ (fun p ↦ (sectionEquiv p.val.val).symm (u p))).val x = _
    rw [hΨ₀]
    apply congrArg d
    funext p
    exact hsectionInv p.val.val (u p) x
  have hΦactual (u : evenSmoothDifferentialForms (n := n) (M := M)) :
      Φ u = Φsum (fun p ↦ sectionEquiv p.val.val (u.val p.val.val)) := by
    apply congrArg Φ₀
    funext p
    exact (hEvenEquiv u p).trans ((sectionEquiv p.val.val).symm_apply_apply _).symm
  have hΨactual (u : oddSmoothDifferentialForms (n := n) (M := M)) :
      Ψ u = Ψsum (fun p ↦ sectionEquiv p.val.val (u.val p.val.val)) := by
    apply congrArg Ψ₀
    funext p
    exact (hOddEquiv u p).trans ((sectionEquiv p.val.val).symm_apply_apply _).symm
  let lof (p : ℕ) := DirectSum.lof ℂ ℕ (SmoothDifferentialForm (n := n) M) p
  let P := finiteMatrixPseudodifferentialOperator E F
    (fun p : EvenDegree ↦ A p.val.val) (fun q : OddDegree ↦ A q.val.val)
    esum fsum Φsum Ψsum hΦsum hΨsum (fun q p ↦ edge p.val.val q.val.val)
  obtain ⟨b, hb, hPprincipal⟩ := exists_finiteMatrixPseudodifferentialOperator_homogeneous
    E F (fun p : EvenDegree ↦ A p.val.val) (fun q : OddDegree ↦ A q.val.val)
    esum fsum Φsum Ψsum hΦsum hΨsum (fun q p ↦ edge p.val.val q.val.val)
    (fun q p ↦ asymbol p.val.val q.val.val) (fun q p ↦ hasymbol p.val.val q.val.val)
  have hsum := evenSmoothDifferentialForm_eq_sum (n := n) (M := M)
  refine ⟨E, F, e, f, Φ, ?_, Ψ, ?_, h, k, ?_, ?_, P, ?_, b, ?_, hPprincipal⟩
  · intro u x
    change (Φ₀ (evenEquiv u)).val x = _
    rw [hΦ₀]
    apply congrArg c
    funext p
    rw [hEvenEquiv]
  · intro u x
    change (Ψ₀ (oddEquiv u)).val x = _
    rw [hΨ₀]
    apply congrArg d
    funext p
    rw [hOddEquiv]
  · intro x a b
    let q (u v : ∀ p : EvenDegree, DifferentialFormFiber (n := n) p.val.val x) :=
      ∑ p, differentialFormInner g p.val.val x (u p) (v p)
    let p := @SmoothHermitianMetric.pairing n r M _ _ Z.Fiber
      E.normedAddCommGroup E.normedSpace _ _ _ h x
    exact transported_pairing_apply c.toLinearEquiv.toEquiv p q (hh x) a b
  · intro x a b
    let form (u v : ∀ p : OddDegree, DifferentialFormFiber (n := n) p.val.val x) :=
      ∑ p, differentialFormInner g p.val.val x (u p) (v p)
    let pairing := @SmoothHermitianMetric.pairing n q M _ _ Y.Fiber
      F.normedAddCommGroup F.normedSpace _ _ _ k x
    exact transported_pairing_apply d.toLinearEquiv.toEquiv pairing form (hk x) a b
  · intro u
    rw [hΦactual, finiteMatrixPseudodifferentialOperator_apply, hΨactual]
    apply congrArg Ψsum
    funext q
    change (∑ p : EvenDegree, (edge p.val.val q.val.val).toLinearMap
      (sectionEquiv p.val.val (u.val p.val.val))) =
      sectionEquiv q.val.val ((positiveHodgeDirac g u).val q.val.val)
    simp_rw [hedge]
    change (∑ p : EvenDegree, (sectionEquiv q.val.val).toLinearMap
      ((totalFormHodgeDirac g (lof p.val.val (u.val p.val.val))) q.val.val)) =
      (sectionEquiv q.val.val).toLinearMap ((positiveHodgeDirac g u).val q.val.val)
    rw [← map_sum (sectionEquiv q.val.val).toLinearMap]
    apply congrArg (sectionEquiv q.val.val)
    have hu := congrArg ((DirectSum.component ℂ ℕ (SmoothDifferentialForm (n := n) M)
      q.val.val).comp (totalFormHodgeDirac g)) (hsum u)
    rw [map_sum] at hu
    exact hu.symm
  · intro x v u
    have he : e x u = esum x (fun p ↦ coordinates p.val.val x (u p)) := by
      apply congrArg (e x)
      funext p
      exact ((coordinates p.val.val x).symm_apply_apply (u p)).symm
    rw [he, hb]
    change f x (fun q : OddDegree ↦ (coordinates q.val.val x).symm
      (∑ p : EvenDegree, (asymbol p.val.val q.val.val).val x (g.inner x v)
        (coordinates p.val.val x (u p)))) = _
    apply congrArg (f x)
    funext q
    have hterms := Finset.sum_congr rfl (fun p (_ : p ∈ Finset.univ) ↦
      hasymbolValue p.val.val q.val.val x v (u p))
    let component (p : EvenDegree) :=
      differentialFormHodgeSymbolComponent g p.val.val q.val.val x v (u p)
    let coordinate := coordinates q.val.val x
    have hmapSum := map_sum coordinate.toLinearMap component Finset.univ
    exact (congrArg coordinate.symm (hterms.trans hmapSum.symm)).trans
      (coordinate.symm_apply_apply _)

end AtiyahSinger
