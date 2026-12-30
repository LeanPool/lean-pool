/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppedGibbsConditional

/-! Joint stopped-exterior tests for Corwin–Hammond Proposition 3.5. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws.DL

/-- The actual stopped bridge law extends to bounded joint tests of any
stopped-exterior observation, by `rescaledMelon_stopping_gibbs_fixed_event_borel`. -/
theorem rescaledMelon_stopping_gibbs_exterior_joint_test {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    {T : Type*} [MeasurableSpace T]
    (obs : (Fin (N + 1) → C(Icc A B, ℝ)) → T)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (hobs : Measurable[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right
      hstop] obs) :
    let Ω := Fin (N + 1) → C(Icc A B, ℝ)
    let S := Fin k → C(Icc (0 : ℝ) 1, ℝ)
    let P : @Measure Ω MeasurableSpace.pi := (rescaledBrownianMelonLaw ⟨N + 1,
      by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
    let observation := obs
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    ∃ (κ : @Kernel Ω S m inferInstance) (ht : Measurable[m] observation)
        (hm : m ≤ MeasurableSpace.pi),
      IsFiniteKernel κ ∧
      (∀ X, κ X = rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩) ∧
      (∀ᵐ X ∂P, IsProbabilityMeasure (κ X)) ∧
      let K : @Kernel Ω S MeasurableSpace.pi inferInstance :=
        κ.comap id (fun s hs => hm s hs)
      let ht' : Measurable[MeasurableSpace.pi] observation := ht.mono hm le_rfl
      ∀ (E : Set Ω), MeasurableSet[m] E →
        @Measure.map Ω (T × S) MeasurableSpace.pi inferInstance
          (fun X => (observation X, Y X)) (P.restrict E) =
          (Kernel.deterministic observation ht' ×ₖ K) ∘ₘ P.restrict E ∧
        ∀ (F : (T × S) → ℝ), Measurable F →
          ∀ C : ℝ, (∀ z, ‖F z‖ ≤ C) →
          (∀ X, Integrable (fun z => F (observation X, z)) (κ X)) ∧
          IntegrableOn (fun X => F (observation X, Y X)) E P ∧
          IntegrableOn (fun X => ∫ z, F (observation X, z) ∂κ X) E P ∧
          (∫ X in E, F (observation X, Y X) ∂P) =
            ∫ X in E, (∫ z, F (observation X, z) ∂κ X) ∂P := by
  classical
  intro Ω S P m observation Y
  let : MeasurableSpace Ω := MeasurableSpace.pi
  have hm : m ≤ MeasurableSpace.pi := rescaledMelonStoppingExterior_le _ A B left right hguard hstop
  have ht : Measurable[m] observation := hobs
  have hY : Measurable[MeasurableSpace.pi] Y :=
    rescaledMelonStoppingInterior_readout_measurable hk A B left right hguard hstop
  obtain ⟨κ, _, _, hκ, hκeq, hprob, _⟩ :=
    rescaledMelon_stopping_gibbs_joint_law hk hkpos hA left right hguard hstop
  let K : @Kernel Ω S MeasurableSpace.pi inferInstance := κ.comap id (fun s hs => hm s hs)
  let : IsFiniteKernel K := ⟨hκ.exists_univ_le⟩
  have hKeq (X : Ω) : K X = _ := hκeq X
  have ht' : Measurable[MeasurableSpace.pi] observation := ht.mono hm le_rfl
  let J := Kernel.deterministic observation ht' ×ₖ K
  have hJread := ht'.prodMk hY
  let : IsFiniteMeasure P := Measure.isFiniteMeasure_map
    (rescaledBrownianMelonLaw (⟨N + 1, by omega⟩ : ℕ+)).toMeasure (rescaledMelonNormalizedWindow A
      B)
  refine ⟨κ, ht, hm, hκ, hκeq, ?_, ?_⟩
  · exact hprob
  · dsimp only
    intro E hE
    suffices hlaw : @Measure.map Ω (T × S) MeasurableSpace.pi inferInstance
        (fun X => (observation X, Y X)) (P.restrict E) = J ∘ₘ P.restrict E by
      refine ⟨hlaw, ?_⟩
      intro F hF C hC
      -- Integrate the joint test against the common finite measure.
      have hi : Integrable F (J ∘ₘ P.restrict E) :=
        Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
      have hmk (X : Ω) : Measurable (Prod.mk (observation X) : S → T × S) :=
        measurable_const.prodMk measurable_id
      -- Each joint fiber attaches the fixed exterior observation to a bridge sample.
      have hmap (X : Ω) : J X = (κ X).map (Prod.mk (observation X)) := by
        ext U hU
        rw [Kernel.deterministic_prod_apply' ht' K X hU,
          Measure.map_apply (hmk X) hU]
        rfl
      have hfiber (X : Ω) :
          (∫ z, F z ∂J X) = ∫ z, F (observation X, z) ∂κ X := by
        rw [hmap, integral_map (hmk X).aemeasurable
          hF.aestronglyMeasurable]
      -- The integral of the absolute test controls the stopped prediction.
      have hpred : Integrable (fun X => ∫ z, F z ∂J X) (P.restrict E) :=
        ((Measure.integrable_comp_iff hi.1).mp hi).2.mono'
          (hF.stronglyMeasurable.integral_kernel (κ := J)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun X => norm_integral_le_integral_norm F)
      refine ⟨fun X => Integrable.of_bound
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z => hC (observation X, z)),
        Integrable.of_bound (hF.comp hJread).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun X => hC (observation X, Y X)), ?_, ?_⟩
      · exact hpred.congr (Filter.Eventually.of_forall hfiber)
      · rw [← integral_map hJread.aemeasurable hF.aestronglyMeasurable, hlaw]
        rw [Measure.comp_eq_comp_const_apply] at hi ⊢
        rw [Kernel.integral_comp hi, Kernel.const_apply]
        simp only [hfiber]
        rfl
    let : IsFiniteMeasure (@Measure.map Ω (T × S) MeasurableSpace.pi inferInstance
        (fun X => (observation X, Y X)) (P.restrict E)) :=
      Measure.isFiniteMeasure_map _ _
    -- Absorb the observation rectangle into the stopped event and test the interior indicator.
    apply Measure.ext_prod
    intro D T hD hT
    have hED : MeasurableSet[m] (E ∩ observation ⁻¹' D) := hE.inter (ht hD)
    have htest := (rescaledMelon_stopping_gibbs_fixed_event_borel hk hkpos hA
      left right hguard hstop _ hED (T.indicator (1 : S → ℝ))
      (measurable_const.indicator hT) 1 (fun z => by
        by_cases hz : z ∈ T <;> simp [hz])).2.2.2
    have hleft :
        ((P.restrict E).map (fun X => (observation X, Y X))).real (D ×ˢ T) =
          ∫ X in E ∩ observation ⁻¹' D, T.indicator (1 : S → ℝ) (Y X) ∂P := by
      have hind : (fun X => T.indicator (1 : S → ℝ) (Y X)) =
          (Y ⁻¹' T).indicator (1 : Ω → ℝ) := rfl
      rw [hind, integral_indicator_one (hY hT), measureReal_def, measureReal_def,
        Measure.map_apply hJread (hD.prod hT), Set.mk_preimage_prod,
        Measure.restrict_apply ((ht' hD).inter (hY hT)),
        Measure.restrict_apply (hY hT)]
      congr 1
      ac_rfl
    -- On a rectangle the deterministic factor selects the observation event.
    have hselect (X : Ω) : (J X (D ×ˢ T)).toReal =
        (observation ⁻¹' D).indicator (fun X => ∫ z, T.indicator (1 : S → ℝ) z ∂K X) X := by
      rw [Kernel.deterministic_prod_apply' ht' K X (hD.prod hT), Set.mk_preimage_prod_right_eq_if]
      by_cases hX : observation X ∈ D
      · simp only [hX, ite_true, indicator_of_mem (show X ∈ observation ⁻¹' D from hX),
          integral_indicator_one hT, measureReal_def]
      · simp only [hX, ite_false, measure_empty, ENNReal.toReal_zero,
          indicator_of_notMem (show X ∉ observation ⁻¹' D from hX)]
    have hright : (J ∘ₘ P.restrict E).real (D ×ˢ T) =
        ∫ X in E ∩ observation ⁻¹' D, (∫ z, T.indicator (1 : S → ℝ) z ∂K X) ∂P := by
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


/-- The joint test for the stopped support times, endpoint vectors and lower wall,
using `rescaledMelonStoppingExterior_endpointVectors_measurable` and
`rescaledMelonStoppingExterior_lowerWall_measurable`. -/
theorem rescaledMelon_stopping_gibbs_boundary_joint_test {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B : ℝ}
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hproper : k < N + 1)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    :
    let T := (ℝ × ℝ) × ((Fin k → ℝ) × (Fin k → ℝ)) × C(Icc (0 : ℝ) 1, ℝ)
    let Ω := Fin (N + 1) → C(Icc A B, ℝ)
    let S := Fin k → C(Icc (0 : ℝ) 1, ℝ)
    let P : @Measure Ω MeasurableSpace.pi := (rescaledBrownianMelonLaw ⟨N + 1,
      by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
    let observation := fun X : Ω => ((left X, right X),
      ((fun i : Fin k => X (rescaledMelonTopRow hk i).val
        ⟨left X, (hguard X).1.le, ((hguard X).2.1.trans (hguard X).2.2).le⟩),
       (fun i : Fin k => X (rescaledMelonTopRow hk i).val
        ⟨right X, ((hguard X).1.trans (hguard X).2.1).le, (hguard X).2.2.le⟩)),
      rescaledMelonAffineReadout (X (rescaledMelonLowerRow hproper).val)
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩)
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩
    ∃ (κ : @Kernel Ω S m inferInstance) (ht : Measurable[m] observation)
        (hm : m ≤ MeasurableSpace.pi),
      IsFiniteKernel κ ∧
      (∀ X, κ X = rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩) ∧
      (∀ᵐ X ∂P, IsProbabilityMeasure (κ X)) ∧
      let K : @Kernel Ω S MeasurableSpace.pi inferInstance :=
        κ.comap id (fun s hs => hm s hs)
      let ht' : Measurable[MeasurableSpace.pi] observation := ht.mono hm le_rfl
      ∀ (E : Set Ω), MeasurableSet[m] E →
        @Measure.map Ω (T × S) MeasurableSpace.pi inferInstance
          (fun X => (observation X, Y X)) (P.restrict E) =
          (Kernel.deterministic observation ht' ×ₖ K) ∘ₘ P.restrict E ∧
        ∀ (F : (T × S) → ℝ), Measurable F →
          ∀ C : ℝ, (∀ z, ‖F z‖ ≤ C) →
          (∀ X, Integrable (fun z => F (observation X, z)) (κ X)) ∧
          IntegrableOn (fun X => F (observation X, Y X)) E P ∧
          IntegrableOn (fun X => ∫ z, F (observation X, z) ∂κ X) E P ∧
          (∫ X in E, F (observation X, Y X) ∂P) =
            ∫ X in E, (∫ z, F (observation X, z) ∂κ X) ∂P := by
  dsimp only
  apply rescaledMelon_stopping_gibbs_exterior_joint_test hk hkpos hA left right hguard _ hstop
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  exact ((rescaledMelonStoppingExterior_left_measurable _ A B left right hg hstop).prodMk
    (rescaledMelonStoppingExterior_right_measurable _ A B left right hg hstop)).prodMk
    ((rescaledMelonStoppingExterior_endpointVectors_measurable hk A B left right hguard
      hstop).prodMk
      (rescaledMelonStoppingExterior_lowerWall_measurable hproper A B left right hguard hstop))

end PathLaws.DL
