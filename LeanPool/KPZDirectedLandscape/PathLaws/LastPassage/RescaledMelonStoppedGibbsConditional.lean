/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppedBoundaryData
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonGibbsBoundaryKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonGibbsTransfer
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.KernelBorelTests
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Stopped boundary bridge predictions for rescaled finite melons. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws.DL

/-- The stopped boundary data select the literal finite bridge family in (57). -/
private theorem stopped_bridge_kernel_exists {N k : ℕ} (hk : k ≤ N + 1) {A B : ℝ}
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    ∃ K : @Kernel (Fin (N + 1) → C(Icc A B, ℝ)) (Fin k → C(Icc (0 : ℝ) 1, ℝ))
        (rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop)
          inferInstance,
      IsFiniteKernel K ∧ ∀ X, K X = rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩ := by
  classical
  let : MeasurableSpace (Fin (N + 1) → C(Icc A B, ℝ)) :=
    rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  -- The clock and endpoint vectors are measurable in the stopped field.
  have hl := (rescaledMelonStoppingExterior_left_measurable (rescaledMelonTopBlock N k) A B left
    right hg hstop)
  have hr := (rescaledMelonStoppingExterior_right_measurable (rescaledMelonTopBlock N k) A B left
    right hg hstop)
  have he := (rescaledMelonStoppingExterior_endpointVectors_measurable hk A B left right hguard
    hstop)
  let p : (Fin (N + 1) → C(Icc A B, ℝ)) → ({l : ℝ // 0 < l} × ((Fin k → ℝ) × (Fin k → ℝ))) := fun X
    => (⟨right X - left X, sub_pos.mpr (hguard X).2.1⟩,
    (fun i : Fin k => X (rescaledMelonTopRow hk i).val
      ⟨left X, (hguard X).1.le, ((hguard X).2.1.trans (hguard X).2.2).le⟩,
     fun i : Fin k => X (rescaledMelonTopRow hk i).val
      ⟨right X, ((hguard X).1.trans (hguard X).2.1).le, (hguard X).2.2.le⟩))
  have hp : Measurable p := (Measurable.subtype_mk (hr.sub hl)).prodMk he
  -- Select the proper or full boundary kernel according to the block.
  by_cases hb : k < N + 1
  · let wall := fun X => rescaledMelonAffineReadout (X (rescaledMelonLowerRow hb).val)
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    have hw : Measurable wall := (rescaledMelonStoppingExterior_lowerWall_measurable hb A B left
      right hguard hstop)
    refine ⟨(rescaledMelonProperBridgeKernel k).comap (fun X => (p X, wall X)) (hp.prodMk hw),
      inferInstance, ?_⟩
    intro X
    simpa [p, wall, rescaledMelonAffineReadout] using
      rescaledMelonProperBridgeKernel_eq_windowLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩ hb
  · refine ⟨(rescaledMelonFullBridgeKernel k).comap p hp, inferInstance, ?_⟩
    intro X
    simpa [p, rescaledMelonAffineReadout] using
      rescaledMelonFullBridgeKernel_eq_windowLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩ hb

/-- The fixed stopped-event form of `rescaledMelon_stopping_gibbs_integral`
(Corwin–Hammond §6 (57)). -/
theorem rescaledMelon_stopping_gibbs_fixed_event {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (E : Set (Fin (N + 1) → C(Icc A B, ℝ)))
    (hE : MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k)
      A B left right hstop] E)
    (F : BoundedContinuousFunction
      ({j // j ∈ rescaledMelonTopBlock N k} → C(Icc (0 : ℝ) 1, ℝ)) ℝ) :
    let P := (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let q := fun X => ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
    let f := fun (z : Fin k → C(Icc (0 : ℝ) 1, ℝ)) => F (fun j => z ((rescaledMelonTopRowEquiv
      hk).symm j))
    let U := fun X => F (fun j => rescaledMelonAffineReadout (X j.val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩)
    let V := fun X => ∫ z, f z ∂rescaledMelonTopBlockBridgeLaw hk X (q X)
    (∀ X, Integrable f (rescaledMelonTopBlockBridgeLaw hk X (q X))) ∧
      IntegrableOn U E P ∧ IntegrableOn V E P ∧
      (∫ X in E, U X ∂P) = ∫ X in E, V X ∂P := by
  classical
  have hEambient := rescaledMelonStoppingExterior_le (rescaledMelonTopBlock N k)
    A B left right hguard hstop E hE
  let H := E.indicator (fun _ => (1 : ℝ))
  have hH : Measurable[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k)
      A B left right hstop] H := measurable_const.indicator hE
  -- Insert the event indicator into the signed stopping-domain identity.
  have h := rescaledMelon_stopping_gibbs_integral hk hkpos hA left right hguard hstop H
    (rescaledMelonStoppingExterior_indicator (rescaledMelonTopBlock N k) A B left right
      (fun X => ⟨(hguard X).1, (hguard X).2.2⟩) hstop H hH)
    F F.continuous (show (0 : ℝ) ≤ 1 by norm_num)
    (fun X => by by_cases hx : X ∈ E <;> simp [H, hx]) F.norm_coe_le_norm
  -- The two indicator integrals are exactly the event restrictions.
  have hm (g : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ) :
      (fun X => H X * g X) = E.indicator g := by
    funext X
    by_cases hx : X ∈ E <;> simp [H, hx]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · simpa only [hm, integrable_indicator_iff hEambient] using! h.2.1
  · simpa only [hm, integrable_indicator_iff hEambient] using! h.2.2.1
  · simpa only [hm, integral_indicator hEambient] using! h.2.2.2

/-- The stopped-event identity (57), extended to bounded Borel path tests by
`kernel_borel_test_integral_eq_of_bounded_continuous`. -/
theorem rescaledMelon_stopping_gibbs_fixed_event_borel {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (E : Set (Fin (N + 1) → C(Icc A B, ℝ)))
    (hE : MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k)
      A B left right hstop] E)
    (F : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
    let P := (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    let Q := fun X => rescaledMelonTopBlockBridgeLaw hk X
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
    (∀ X, Integrable F (Q X)) ∧ IntegrableOn (fun X => F (Y X)) E P ∧
      IntegrableOn (fun X => ∫ z, F z ∂Q X) E P ∧
      (∫ X in E, F (Y X) ∂P) = ∫ X in E, (∫ z, F z ∂Q X) ∂P := by
  classical
  let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) := (rescaledBrownianMelonLaw ⟨N + 1,
    by omega⟩).toMeasure.map
    (rescaledMelonNormalizedWindow A B)
  let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
    ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
  obtain ⟨κ, hκ, hκ_eq⟩ := stopped_bridge_kernel_exists hk left right hguard hstop
  let : IsFiniteKernel κ := hκ
  have hm := rescaledMelonStoppingExterior_le (rescaledMelonTopBlock N k) A B left right hguard
    hstop
  -- Transport the same fibers along the inclusion of the stopped field.
  let K := κ.comap id (measurable_id.mono le_rfl hm)
  have hK_eq : ∀ X, K X = _ := hκ_eq
  let : IsFiniteMeasure P := by
    dsimp [P]
    exact Measure.isFiniteMeasure_map (rescaledBrownianMelonLaw (⟨N + 1, by omega⟩ : ℕ+)).toMeasure
      (rescaledMelonNormalizedWindow A B)
  -- The selected rows form the literal stopped interior observation.
  have hY : Measurable[MeasurableSpace.pi] Y := rescaledMelonStoppingInterior_readout_measurable hk
    A B left right hguard hstop
  -- Reindex continuous tests to apply the signed fixed-event identity.
  have hcont (f : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) 1, ℝ)) ℝ) :
      (∫ X in E, f (Y X) ∂P) = ∫ X in E, (∫ z, f z ∂K X) ∂P := by
    let reindex : C(({j // j ∈ rescaledMelonTopBlock N k} → C(Icc (0 : ℝ) 1, ℝ)),
        (Fin k → C(Icc (0 : ℝ) 1, ℝ))) :=
      ⟨fun z i => z (rescaledMelonTopRowEquiv hk i), by fun_prop⟩
    have h := rescaledMelon_stopping_gibbs_fixed_event hk hkpos hA left right hguard hstop E hE
      (f.compContinuous reindex)
    simp only [BoundedContinuousFunction.compContinuous_apply] at h
    simp_rw [hK_eq]
    simpa only [P, Y, reindex, ContinuousMap.coe_mk, Equiv.symm_apply_apply] using! h.2.2.2
  -- Finite-measure uniqueness extends the identity to this bounded Borel test.
  have h := PathLaws.kernel_borel_test_integral_eq_of_bounded_continuous P K Y hY E hcont F hF C hC
  -- A bounded test is integrable on the event and in every finite fiber.
  have hi : Integrable F (K ∘ₘ P.restrict E) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hp := (Measure.integrable_comp_iff hi.1).mp hi
  have hresult : (∀ X, Integrable F (K X)) ∧ IntegrableOn (fun X => F (Y X)) E P ∧
      IntegrableOn (fun X => ∫ z, F z ∂K X) E P ∧
      (∫ X in E, F (Y X) ∂P) = ∫ X in E, (∫ z, F z ∂K X) ∂P :=
    ⟨fun X => Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC),
    Integrable.of_bound (hF.comp hY).aestronglyMeasurable C (Filter.Eventually.of_forall fun X => hC
      (Y X)),
    hp.2.mono' (hF.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => norm_integral_le_integral_norm _), h⟩
  simpa only [hK_eq, P, Y] using! hresult

/-- The bounded Borel conditional expectation for the actual stopped interior,
using the fixed-event identity (57) and conditional-expectation uniqueness. -/
theorem rescaledMelon_stopping_gibbs_condExp {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (F : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
    let P := (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    let G := fun X => ∫ z, F z ∂rescaledMelonTopBlockBridgeLaw hk X
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
    Integrable (fun X => F (Y X)) P ∧ Integrable G P ∧
      (∀ X, Integrable F (rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩)) ∧
      G =ᵐ[P] P[fun X => F (Y X) | m] := by
  classical
  let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map (rescaledMelonNormalizedWindow A B)
  let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
  let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
    ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
  let G := fun X => ∫ z, F z ∂rescaledMelonTopBlockBridgeLaw hk X
    ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
  let : IsFiniteMeasure P := by
    dsimp [P]
    exact Measure.isFiniteMeasure_map (rescaledBrownianMelonLaw (⟨N + 1, by omega⟩ : ℕ+)).toMeasure
      (rescaledMelonNormalizedWindow A B)
  obtain ⟨K, hK, hK_eq⟩ := stopped_bridge_kernel_exists hk left right hguard hstop
  let : IsFiniteKernel K := hK
  have hm : m ≤ MeasurableSpace.pi := rescaledMelonStoppingExterior_le _ A B left right hguard hstop
  have hY : Measurable[MeasurableSpace.pi] Y := rescaledMelonStoppingInterior_readout_measurable hk
    A B left right hguard hstop
  have hG : Measurable[m] G := by
    simpa only [G, ← hK_eq] using (hF.stronglyMeasurable.integral_kernel (κ := K)).measurable
  -- Normalized restrictions have total mass at most one, including zero acceptance.
  have hmass (X : Fin (N + 1) → C(Icc A B, ℝ)) : K X univ ≤ 1 := by
    rw [hK_eq]
    unfold rescaledMelonTopBlockBridgeLaw
    change ProbabilityTheory.cond _ _ univ ≤ 1
    exact MeasureTheory.prob_le_one
  have hC0 : 0 ≤ C := (norm_nonneg (F (fun _ => 0))).trans (hC _)
  -- Boundedness gives integrability under each bridge and under the ambient law.
  have hinner (X : Fin (N + 1) → C(Icc A B, ℝ)) :
      Integrable F (rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩) := by
    rw [← hK_eq X]
    exact Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hbound (X : Fin (N + 1) → C(Icc A B, ℝ)) : ‖G X‖ ≤ C := by
    have hreal : (K X).real univ ≤ 1 := by
      simp only [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal (measure_ne_top (K X) univ) ENNReal.one_ne_top).2 (hmass X)
    calc
      ‖G X‖ = ‖∫ z, F z ∂K X‖ := by rw [hK_eq]
      _ ≤ C * (K X).real univ := norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hC)
      _ ≤ C := by nlinarith
  have hfi : Integrable (fun X => F (Y X)) P :=
    Integrable.of_bound (hF.comp hY).aestronglyMeasurable C (Filter.Eventually.of_forall fun X => hC
      (Y X))
  have hgi : Integrable G P :=
    Integrable.of_bound (hG.mono hm le_rfl).aestronglyMeasurable C (Filter.Eventually.of_forall
      hbound)
  refine ⟨hfi, hgi, hinner, ?_⟩
  -- Equality on every stopped event characterizes the conditional expectation.
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hfi
  · intro s hs hfin
    exact hgi.integrableOn
  · intro s hs hfin
    exact (rescaledMelon_stopping_gibbs_fixed_event_borel hk hkpos hA left right hguard hstop s hs F
      hF C hC).2.2.2.symm
  · exact hG.aestronglyMeasurable

/-- An endpoint-height product corollary of the stopped path identity (§6 (57)),
using `rescaledMelon_stopping_gibbs_condExp` and the stopped endpoint readout.
The endpoint and interior factors may be arbitrary bounded Borel functions. -/
theorem rescaledMelon_stopping_gibbs_endpoint_product_condExp {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (E : ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ) (hE : Measurable E)
    (D : ℝ) (hD : ∀ x, ‖E x‖ ≤ D)
    (F : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
    let P := (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
    let V := fun (X : Fin (N + 1) → C(Icc A B, ℝ)) => (fun i : Fin k => X (rescaledMelonTopRow hk
      i).val
      ⟨left X, (hguard X).1.le, ((hguard X).2.1.trans (hguard X).2.2).le⟩,
      fun i : Fin k => X (rescaledMelonTopRow hk i).val
      ⟨right X, ((hguard X).1.trans (hguard X).2.1).le, (hguard X).2.2.le⟩)
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    let Q := fun X => rescaledMelonTopBlockBridgeLaw hk X
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
    Integrable (fun X => E (V X) * F (Y X)) P ∧
      (∀ X, Integrable (fun z => E (V X) * F z) (Q X)) ∧
      (fun X => ∫ z, E (V X) * F z ∂Q X) =ᵐ[P]
        P[fun X => E (V X) * F (Y X) | m] := by
  classical
  let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map (rescaledMelonNormalizedWindow A B)
  let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
  let V := fun (X : Fin (N + 1) → C(Icc A B, ℝ)) => (fun i : Fin k => X
      (rescaledMelonTopRow hk i).val
    ⟨left X, (hguard X).1.le, ((hguard X).2.1.trans (hguard X).2.2).le⟩,
    fun i : Fin k => X (rescaledMelonTopRow hk i).val
    ⟨right X, ((hguard X).1.trans (hguard X).2.1).le, (hguard X).2.2.le⟩)
  let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
    ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
  let Q := fun X => rescaledMelonTopBlockBridgeLaw hk X
    ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
  let : IsFiniteMeasure P := by
    dsimp [P]
    exact Measure.isFiniteMeasure_map (rescaledBrownianMelonLaw (⟨N + 1, by omega⟩ : ℕ+)).toMeasure
      (rescaledMelonNormalizedWindow A B)
  -- The endpoint factor is measurable in the stopped exterior field.
  have hm : m ≤ MeasurableSpace.pi := rescaledMelonStoppingExterior_le _ A B left right hguard hstop
  have hV : Measurable[m] V := rescaledMelonStoppingExterior_endpointVectors_measurable hk A B left
    right hguard hstop
  have hEV : Measurable[m] (fun X => E (V X)) := hE.comp hV
  have hY : Measurable[MeasurableSpace.pi] Y := rescaledMelonStoppingInterior_readout_measurable hk
    A B left right hguard hstop
  -- Boundedness makes the product integrable under the ambient law.
  have hprod : Integrable (fun X => E (V X) * F (Y X)) P := by
    apply Integrable.of_bound ((hEV.mono hm le_rfl).mul (hF.comp hY)).aestronglyMeasurable (D * C)
    filter_upwards with X
    exact (norm_mul_le _ _).trans (mul_le_mul (hD _) (hC _) (norm_nonneg _) ((norm_nonneg (E (V
      X))).trans (hD (V X))))
  -- Pull the stopped endpoint factor out, then substitute the interior prediction.
  obtain ⟨hfi, _, hinner, hce⟩ := rescaledMelon_stopping_gibbs_condExp hk hkpos hA left right hguard
    hstop F hF C hC
  refine ⟨hprod, fun X => (hinner X).const_mul _, ?_⟩
  change (fun X => ∫ z, E (V X) * F z ∂Q X) =ᵐ[P] P[fun X => E (V X) * F (Y X) | m]
  have hpull := condExp_mul_of_stronglyMeasurable_left hEV.stronglyMeasurable hprod hfi
  filter_upwards [hpull, hce] with X hp hc
  simp only [Pi.mul_apply] at hp
  rw [integral_const_mul]
  exact (congrArg (fun t => E (V X) * t) hc).trans hp.symm

/-- Corwin–Hammond Lemma 2.5 and §6 (57), for the actual pair of stopping times
and normalized interior rows. The stopped kernel has the literal bridge fibers,
is a probability law almost surely, and gives the joint law on every stopped event. -/
theorem rescaledMelon_stopping_gibbs_joint_law {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    let Ω := Fin (N + 1) → C(Icc A B, ℝ)
    let S := Fin k → C(Icc (0 : ℝ) 1, ℝ)
    let P : @Measure Ω MeasurableSpace.pi := (rescaledBrownianMelonLaw ⟨N + 1,
      by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
    let times := fun X => (left X, right X)
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    ∃ (κ : @Kernel Ω S m inferInstance) (ht : Measurable[m] times)
        (hm : m ≤ MeasurableSpace.pi),
      IsFiniteKernel κ ∧
      (∀ X, κ X = rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩) ∧
      (∀ᵐ X ∂P, IsProbabilityMeasure (κ X)) ∧
      let K : @Kernel Ω S MeasurableSpace.pi inferInstance :=
        κ.comap id (fun s hs => hm s hs)
      let ht' : Measurable[MeasurableSpace.pi] times := ht.mono hm le_rfl
      ∀ (E : Set Ω), MeasurableSet[m] E →
        @Measure.map Ω ((ℝ × ℝ) × S) MeasurableSpace.pi inferInstance
          (fun X => (times X, Y X)) (P.restrict E) =
          (Kernel.deterministic times ht' ×ₖ K) ∘ₘ P.restrict E ∧
        ∀ (F : ((ℝ × ℝ) × S) → ℝ), Measurable F →
          ∀ C : ℝ, (∀ z, ‖F z‖ ≤ C) →
          (∀ X, Integrable (fun z => F (times X, z)) (κ X)) ∧
          IntegrableOn (fun X => F (times X, Y X)) E P ∧
          IntegrableOn (fun X => ∫ z, F (times X, z) ∂κ X) E P ∧
          (∫ X in E, F (times X, Y X) ∂P) =
            ∫ X in E, (∫ z, F (times X, z) ∂κ X) ∂P := by
  classical
  intro Ω S P m times Y
  let : MeasurableSpace Ω := MeasurableSpace.pi
  have hm : m ≤ MeasurableSpace.pi := rescaledMelonStoppingExterior_le _ A B left right hguard hstop
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  -- Each actual clock endpoint is measurable in the stopped field.
  have ht : Measurable[m] times :=
    (rescaledMelonStoppingExterior_left_measurable _ A B left right hg hstop).prodMk
      (rescaledMelonStoppingExterior_right_measurable _ A B left right hg hstop)
  have hY : Measurable[MeasurableSpace.pi] Y :=
    rescaledMelonStoppingInterior_readout_measurable hk A B left right hguard hstop
  -- Transport the stopped bridge along the inclusion without changing its fibers.
  obtain ⟨κ, hκ, hκeq⟩ := stopped_bridge_kernel_exists hk left right hguard hstop
  let K : @Kernel Ω S MeasurableSpace.pi inferInstance := κ.comap id (fun s hs => hm s hs)
  let : IsFiniteKernel K := ⟨hκ.exists_univ_le⟩
  have hKeq (X : Ω) : K X = _ := hκeq X
  have ht' : Measurable[MeasurableSpace.pi] times := ht.mono hm le_rfl
  let J := Kernel.deterministic times ht' ×ₖ K
  have hJread := ht'.prodMk hY
  let : IsFiniteMeasure P := Measure.isFiniteMeasure_map
    (rescaledBrownianMelonLaw (⟨N + 1, by omega⟩ : ℕ+)).toMeasure (rescaledMelonNormalizedWindow A
      B)
  refine ⟨κ, ht, hm, hκ, hκeq, ?_, ?_⟩
  · -- Simultaneous order gives positive acceptance on the actual stopped window.
    filter_upwards [rescaledMelonNormalizedWindow_ordered ⟨N + 1, by omega⟩ hA (B := B)] with X hX
    rw [hκeq]
    exact rescaledMelonTopBlockBridgeLaw_isProbability_of_ordered hk hkpos X hX
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
  · dsimp only
    intro E hE
    suffices hlaw : @Measure.map Ω ((ℝ × ℝ) × S) MeasurableSpace.pi inferInstance
        (fun X => (times X, Y X)) (P.restrict E) = J ∘ₘ P.restrict E by
      refine ⟨hlaw, ?_⟩
      intro F hF C hC
      -- Integrate the joint test against the common finite measure.
      have hi : Integrable F (J ∘ₘ P.restrict E) :=
        Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
      have hmk (X : Ω) : Measurable (Prod.mk (times X) : S → (ℝ × ℝ) × S) :=
        measurable_const.prodMk measurable_id
      -- Each joint fiber attaches the fixed clock pair to a bridge sample.
      have hmap (X : Ω) : J X = (κ X).map (Prod.mk (times X)) := by
        ext U hU
        rw [Kernel.deterministic_prod_apply' ht' K X hU,
          Measure.map_apply (hmk X) hU]
        rfl
      have hfiber (X : Ω) :
          (∫ z, F z ∂J X) = ∫ z, F (times X, z) ∂κ X := by
        rw [hmap, integral_map (hmk X).aemeasurable
          hF.aestronglyMeasurable]
      -- The integral of the absolute test controls the stopped prediction.
      have hpred : Integrable (fun X => ∫ z, F z ∂J X) (P.restrict E) :=
        ((Measure.integrable_comp_iff hi.1).mp hi).2.mono'
          (hF.stronglyMeasurable.integral_kernel (κ := J)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun X => norm_integral_le_integral_norm F)
      refine ⟨fun X => Integrable.of_bound
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z => hC (times X, z)),
        Integrable.of_bound (hF.comp hJread).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun X => hC (times X, Y X)), ?_, ?_⟩
      · exact hpred.congr (Filter.Eventually.of_forall hfiber)
      · rw [← integral_map hJread.aemeasurable hF.aestronglyMeasurable, hlaw]
        rw [Measure.comp_eq_comp_const_apply] at hi ⊢
        rw [Kernel.integral_comp hi, Kernel.const_apply]
        simp only [hfiber]
        rfl
    let : IsFiniteMeasure (@Measure.map Ω ((ℝ × ℝ) × S) MeasurableSpace.pi inferInstance
        (fun X => (times X, Y X)) (P.restrict E)) :=
      Measure.isFiniteMeasure_map _ _
    -- Absorb the time rectangle into the stopped event and test the interior indicator.
    apply Measure.ext_prod
    intro D T hD hT
    have hED : MeasurableSet[m] (E ∩ times ⁻¹' D) := hE.inter (ht hD)
    have htest := (rescaledMelon_stopping_gibbs_fixed_event_borel hk hkpos hA
      left right hguard hstop _ hED (T.indicator (1 : S → ℝ))
      (measurable_const.indicator hT) 1 (fun z => by
        by_cases hz : z ∈ T <;> simp [hz])).2.2.2
    have hleft :
        ((P.restrict E).map (fun X => (times X, Y X))).real (D ×ˢ T) =
          ∫ X in E ∩ times ⁻¹' D, T.indicator (1 : S → ℝ) (Y X) ∂P := by
      have hind : (fun X => T.indicator (1 : S → ℝ) (Y X)) =
          (Y ⁻¹' T).indicator (1 : Ω → ℝ) := rfl
      rw [hind, integral_indicator_one (hY hT), measureReal_def, measureReal_def,
        Measure.map_apply hJread (hD.prod hT), Set.mk_preimage_prod,
        Measure.restrict_apply ((ht' hD).inter (hY hT)),
        Measure.restrict_apply (hY hT)]
      congr 1
      ac_rfl
    -- On a rectangle the deterministic factor selects the time event.
    have hselect (X : Ω) : (J X (D ×ˢ T)).toReal =
        (times ⁻¹' D).indicator (fun X => ∫ z, T.indicator (1 : S → ℝ) z ∂K X) X := by
      rw [Kernel.deterministic_prod_apply' ht' K X (hD.prod hT), Set.mk_preimage_prod_right_eq_if]
      by_cases hX : times X ∈ D
      · simp only [hX, ite_true, indicator_of_mem (show X ∈ times ⁻¹' D from hX),
          integral_indicator_one hT, measureReal_def]
      · simp only [hX, ite_false, measure_empty, ENNReal.toReal_zero,
          indicator_of_notMem (show X ∉ times ⁻¹' D from hX)]
    have hright : (J ∘ₘ P.restrict E).real (D ×ˢ T) =
        ∫ X in E ∩ times ⁻¹' D, (∫ z, T.indicator (1 : S → ℝ) z ∂K X) ∂P := by
      rw [measureReal_def, Measure.bind_apply (hD.prod hT) J.aemeasurable,
        ← integral_toReal (J.measurable_coe (hD.prod hT)).aemeasurable
          (Filter.Eventually.of_forall fun X => measure_lt_top (J X) _)]
      simp_rw [hselect]
      rw [integral_indicator (ht' hD), Measure.restrict_restrict (ht' hD), inter_comm]
    -- The two restricted laws are finite, so equality of real masses suffices.
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine hleft.trans (Eq.trans ?_ hright.symm)
    simp_rw [hKeq]
    exact htest

end PathLaws.DL
