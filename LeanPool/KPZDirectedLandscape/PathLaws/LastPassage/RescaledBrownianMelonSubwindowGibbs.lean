/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonSubwindowObserve

/-! # Bridge transport for a rescaled Brownian melon subwindow -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- On a physical relative-clock subinterval, the affine DOV transformation
maps a free bridge to a standard spatial bridge, by `rescaledMelon_free_bridge`. -/
theorem rescaledMelonSubwindow_free_bridge (n : ℕ+) {A L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (u v x z : ℝ) :
    let c : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)), by positivity⟩
    let hc : 0 < (c : ℝ) := by change 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)); positivity
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg hc.le (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg hc.le (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    let hab : (a : ℝ) < b := mul_lt_mul_of_pos_left (sub_lt_sub_right hLR A) hc
    let hk : rescaledMelonScale n / Real.sqrt 2 ≠ 0 := by
      rw [rescaledMelon_normalized_scale n]
      positivity
    (brownianBridgeLaw hab x z standardWienerPathLaw : Measure C(Set.Icc (a : ℝ) b, ℝ)).map
      (rescaledMelonPathEquiv _ _ (rescaledMelonSubwindowTime A L R c hc)
        (rescaledMelonScale n / Real.sqrt 2) hk ⟨fun y => u + v * y.val, by fun_prop⟩) =
    (brownianBridgeLaw hLR (rescaledMelonScale n / Real.sqrt 2 * x + u + v * L)
      (rescaledMelonScale n / Real.sqrt 2 * z + u + v * R) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ)) := by
  intro c hc a b hab hk
  let e : ℝ := -(c : ℝ) * A
  have ha : (a : ℝ) = e + c * L := by change (c : ℝ) * (L - A) = -(c : ℝ) * A + c * L; ring
  have hb : (b : ℝ) = e + c * R := by change (c : ℝ) * (R - A) = -(c : ℝ) * A + c * R; ring
  -- Identify the physical interval with the affine interval in the bridge law.
  have htransport (P Q : ℝ) (hPQ : P < Q) (hP : P = e + c * L) (hQ : Q = e + c * R) :
      (brownianBridgeLaw hPQ x z standardWienerPathLaw : Measure C(Set.Icc P Q, ℝ)).map
        (fun p => BrownianBridgeGibbs.affineBridgeRescale (a := L) (b := R) c e u v
          (p.comp ⟨fun t => ⟨t.val, hP.symm ▸ hQ.symm ▸ t.property⟩, by fun_prop⟩)) =
      (brownianBridgeLaw hLR (rescaledMelonScale n / Real.sqrt 2 * x + u + v * L)
        (rescaledMelonScale n / Real.sqrt 2 * z + u + v * R) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ)) := by
    subst P Q
    exact rescaledMelon_free_bridge n hLR e u v x z
  rw [← htransport a b hab ha hb]
  -- Both transformations evaluate at c * (y - A) with the same height scale.
  congr 1
  funext p
  ext y
  have ht : (rescaledMelonSubwindowTime A L R c hc y : Set.Icc (a : ℝ) b) =
      ⟨e + (c : ℝ) * y, show e + (c : ℝ) * y.val ∈ Set.Icc (a : ℝ) b from
        ha.symm ▸ hb.symm ▸ (BrownianBridgeGibbs.affineIntervalTime c e y).property⟩ := by
    apply Subtype.ext
    change (c : ℝ) * (y.val - A) = e + c * y.val
    dsimp [e]
    ring
  change rescaledMelonScale n / Real.sqrt 2 * p (rescaledMelonSubwindowTime A L R c hc y) +
    (u + v * y.val) = (Real.sqrt c)⁻¹ * p _ + u + v * y.val
  rw [rescaledMelon_normalized_scale n, ht, add_assoc]
  rfl

/-- The affine subwindow map carries the ordered product of physical endpoint
bridges to the ordered product of spatial standard bridges, by
`rescaledMelonSubwindow_free_bridge` and `rescaledMelonSubwindowOrder_iff`. -/
theorem rescaledMelonSubwindowRestrictedBridges (N : ℕ) (I : Finset (Fin (N + 1)))
    (n : ℕ+) {A B L R : ℝ} (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B) (u v : ℝ) :
    let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
    let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans (hLR.le.trans
      hRB)))⟩
    let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg (by positivity) (sub_nonneg.mpr hAL)⟩
    let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg (by positivity) (sub_nonneg.mpr (hAL.trans hLR.le))⟩
    let hab : a < b := NNReal.coe_lt_coe.mp (mul_lt_mul_of_pos_left (sub_lt_sub_right hLR A) (by
      positivity))
    let hbt : b ≤ T := NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right hRB A) (by
      positivity))
    ∀ o : Polymer.OCY.InteriorBlockObservation I T a b,
    let e := rescaledMelonSubwindowObservationEquiv N I n hAL hLR hRB u v
    let f := rescaledMelonSubwindowSelectedEquiv N I n hAL hLR u v
    let F := Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab)
        (Polymer.OCY.interiorBlockEndpoints hab hbt o i).1
        (Polymer.OCY.interiorBlockEndpoints hab hbt o i).2 standardWienerPathLaw :
        Measure (Polymer.OCY.InteriorBlockWindow a b))
    let G := Measure.pi fun i =>
      (brownianBridgeLaw hLR ((e o).1 i ⟨L, Or.inl le_rfl, hAL, hLR.le.trans hRB⟩)
        ((e o).1 i ⟨R, Or.inr le_rfl, hAL.trans hLR.le, hRB⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    (F.restrict {z | melonBlockInteriorOrder hbt o z}).map f =
      G.restrict {z | rescaledMelonSubwindowOrder hAL hRB (e o) z} := by
  intro c T a b hab hbt o e f F G
  -- Pull the spatial ordering event back to physical relative time.
  have hpre : f ⁻¹' {z | rescaledMelonSubwindowOrder hAL hRB (e o) z} =
      {z | melonBlockInteriorOrder hbt o z} := by
    ext z
    exact rescaledMelonSubwindowOrder_iff N I n hAL hLR hRB u v o z
  erw [← hpre, ← MeasurableEquiv.restrict_map]
  congr 1
  -- Map the independent bridges coordinatewise and match their endpoints.
  have hc : 0 < c := by dsimp [c]; positivity
  unfold F G
  change (Measure.pi _).map (fun z i =>
    rescaledMelonPathEquiv _ _ (rescaledMelonSubwindowTime A L R c hc)
      (rescaledMelonScale n / Real.sqrt 2) (by rw [rescaledMelon_normalized_scale n]; positivity)
      ⟨fun y => u + v * y.val, by fun_prop⟩ (z i)) = _
  erw [Measure.pi_map_pi (hμ := fun i => @IsFiniteMeasure.toSigmaFinite _ _ _
    (@Measure.isFiniteMeasure_map _ _ _ _ _ ⟨(brownianBridgeLaw (show (a : ℝ) < b from hab)
      (Polymer.OCY.interiorBlockEndpoints hab hbt o i).1
      (Polymer.OCY.interiorBlockEndpoints hab hbt o i).2
        standardWienerPathLaw).prop.measure_univ.trans_lt
        ENNReal.one_lt_top⟩ _))
    (fun _ => (rescaledMelonPathEquiv _ _ (rescaledMelonSubwindowTime A L R c hc)
      (rescaledMelonScale n / Real.sqrt 2) (by rw [rescaledMelon_normalized_scale n]; positivity)
      ⟨fun y => u + v * y.val, by fun_prop⟩).measurable.aemeasurable)]
  · congr 1
    funext i
    erw [rescaledMelonSubwindow_free_bridge n hAL hLR]
    apply congrArg₂ (fun x z => (brownianBridgeLaw hLR x z standardWienerPathLaw :
      Measure C(Set.Icc L R, ℝ)))
    · erw [add_assoc]; rfl
    · erw [add_assoc]; rfl

/-- On any deterministic subinterval of an outer window with positive starting
clock, the rescaled melon has the full-exterior block Gibbs law. This is
`brownianMelon_block_gibbs` transported as in DOV `T:airy-line` and
Corwin–Hammond Definition 2.2 and H1. -/
private theorem rescaledBrownianMelon_subwindow_block_gibbs_fullOrder (N : ℕ)
    (I : Finset (Fin (N + 1))) {A B L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A) :
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
    let O := rescaledMelonSubwindowObserve I A B L R
    let U := rescaledMelonSubwindowSegment I hAL hRB
    let G := fun o : RescaledMelonSubwindowObservation I A B L R => Measure.pi fun i =>
      (brownianBridgeLaw hLR (o.1 i ⟨L, Or.inl le_rfl, hAL, hLR.le.trans hRB⟩)
        (o.1 i ⟨R, Or.inr le_rfl, hAL.trans hLR.le, hRB⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    let E := fun o => {z | rescaledMelonSubwindowOrder hAL hRB o z}
    ∃ K : Kernel (RescaledMelonSubwindowObservation I A B L R)
        ({i // i ∈ I} → C(Set.Icc L R, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂P.map O, 0 < G o (E o) ∧ K o = (G o (E o))⁻¹ • (G o).restrict (E o)) ∧
      P.map (fun X => (O X, U X)) = (P.map O) ⊗ₘ K ∧
      condDistrib U O P =ᵐ[P.map O] K := by
  classical
  intro P O U G E
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  let n : ℕ+ := ⟨N + 1, by omega⟩
  have hAB : A < B := lt_of_le_of_lt hAL (lt_of_lt_of_le hLR hRB)
  let c := 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  let T : ℝ≥0 := ⟨c * (B - A), mul_nonneg hc.le (sub_nonneg.mpr hAB.le)⟩
  let a : ℝ≥0 := ⟨c * (L - A), mul_nonneg hc.le (sub_nonneg.mpr hAL)⟩
  let b : ℝ≥0 := ⟨c * (R - A), mul_nonneg hc.le (sub_nonneg.mpr (hAL.trans hLR.le))⟩
  have hab : a < b := NNReal.coe_lt_coe.mp (mul_lt_mul_of_pos_left (sub_lt_sub_right hLR A) hc)
  have hbt : b ≤ T := NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left (sub_le_sub_right hRB A)
    hc.le)
  let s : ℝ≥0 := ⟨rescaledMelonTime n A, hA.le⟩
  have hs : 0 < s := by exact_mod_cast hA
  let u := -(rescaledMelonScale n * (2 * Real.sqrt (n : ℝ))) / Real.sqrt 2
  let v := -(rescaledMelonScale n * (2 * rescaledMelonScale n)) / Real.sqrt 2
  let Q := (brownianMelonLaw (N + 1) : Measure (Fin (N + 1) → NonnegativePath)).map
    (fun w => brownianChamberEntranceGlobalRestrict s T hs
      (brownianChamberEntrancePositiveRestrict w))
  let O₀ := chamberBlockObserve I T a b
  let U₀ := chamberBlockSegment (a := a) I hbt
  let F := fun o : Polymer.OCY.InteriorBlockObservation I T a b => Measure.pi fun i =>
    (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (Polymer.OCY.interiorBlockEndpoints hab hbt o i).1
      (Polymer.OCY.interiorBlockEndpoints hab hbt o i).2 standardWienerPathLaw :
      Measure (Polymer.OCY.InteriorBlockWindow a b))
  let E₀ := fun o : Polymer.OCY.InteriorBlockObservation I T a b => {z | melonBlockInteriorOrder hbt
    o z}
  let e := rescaledMelonSubwindowObservationEquiv N I n hAL hLR hRB u v
  let f := rescaledMelonSubwindowSelectedEquiv N I n hAL hLR u v
  let H := fun X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => rescaledMelonWindowEquiv n A B u v (X i)
  have hH : Measurable H := Measurable.of_eval fun i =>
    (rescaledMelonWindowEquiv n A B u v).measurable.comp (measurable_pi_apply i)
  have hO : Measurable O := measurable_rescaledMelonSubwindowObserve I A B L R
  have hU : Measurable U := measurable_rescaledMelonSubwindowSegment I hAL hRB
  have hO₀ : Measurable O₀ := measurable_chamberBlockObserve I T a b
  have hU₀ : Measurable U₀ := measurable_chamberBlockSegment I hbt
  -- The actual normalized outer-window law is the affine physical melon law.
  have hP : P = Q.map H := rescaledMelonNormalizedWindow_law n hAB hA
  have hObs (X) : O (H X) = e (O₀ X) :=
    (rescaledMelonSubwindowObservationEquiv_observe N I n hAL hLR hRB u v X).symm
  have hSeg (X) : U (H X) = f (U₀ X) :=
    (rescaledMelonSubwindowSelectedEquiv_segment N I n hAL hLR hRB u v X).symm
  have hmarg : P.map O = (Q.map O₀).map e := by
    rw [hP, Measure.map_map hO hH, Measure.map_map e.measurable hO₀]
    exact congrArg (fun g => Q.map g) (funext hObs)
  have hjmap : P.map (fun X => (O X, U X)) =
      (Q.map (fun X => (O₀ X, U₀ X))).map (fun p => (e p.1, f p.2)) := by
    rw [hP, Measure.map_map (hO.prodMk hU) hH,
      Measure.map_map (show Measurable (fun p => (e p.1, f p.2)) from
        (e.measurable.comp measurable_fst).prodMk (f.measurable.comp measurable_snd)) (hO₀.prodMk
          hU₀)]
    exact congrArg (fun g => Q.map g) (funext fun X => Prod.ext (hObs X) (hSeg X))
  -- Transport the physical block kernel and its composition product.
  obtain ⟨K₀, hK₀, hpos₀, hj₀, _⟩ := brownianMelon_block_gibbs N I hab hbt hs
  let : IsMarkovKernel K₀ := hK₀
  let K := (K₀.comap e.symm e.symm.measurable).map f
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ f.measurable
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    ((measurable_brownianChamberEntranceGlobalRestrict s T hs).comp
      (measurable_brownianChamberEntrancePositiveRestrict (N + 1))).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (Q.map O₀) :=
    (Measure.isProbabilityMeasure_map_iff hO₀.aemeasurable).2 inferInstance
  have hκ : K₀.map f = K.comap e e.measurable := by
    ext x t ht
    rw [Kernel.comap_apply, show K = (K₀.comap e.symm e.symm.measurable).map f from rfl,
      Kernel.map_apply _ f.measurable, Kernel.map_apply _ f.measurable,
      Kernel.comap_apply, e.symm_apply_apply]
  have hjoint : P.map (fun X => (O X, U X)) = (P.map O) ⊗ₘ K := by
    rw [hjmap, hj₀]
    change (Q.map O₀ ⊗ₘ K₀).map (Prod.map e f) = (P.map O) ⊗ₘ K
    rw [map_compProd_of_map_kernel_eq (Q.map O₀) K₀ K e.measurable f.measurable hκ, ← hmarg]
  -- Pull the positive acceptance certificate through the exterior bijection.
  have hpos : ∀ᵐ o ∂P.map O, 0 < F (e.symm o) (E₀ (e.symm o)) ∧
      K₀ (e.symm o) = (F (e.symm o) (E₀ (e.symm o)))⁻¹ •
        (F (e.symm o)).restrict (E₀ (e.symm o)) := by
    have hh : ∀ᵐ x ∂(P.map O).map e.symm, 0 < F x (E₀ x) ∧
        K₀ x = (F x (E₀ x))⁻¹ • (F x).restrict (E₀ x) := by
      rw [hmarg, Measure.map_map e.symm.measurable e.measurable]
      have hid : e.symm ∘ e = id := funext e.symm_apply_apply
      rw [hid, Measure.map_id]
      exact hpos₀
    exact ae_of_ae_map e.symm.measurable.aemeasurable hh
  refine ⟨K, inferInstance, ?_, hjoint, ?_⟩
  · -- Evaluate the restricted bridge transport to preserve the acceptance mass.
    filter_upwards [hpos] with o ho
    have hr := rescaledMelonSubwindowRestrictedBridges N I n hAL hLR hRB u v (e.symm o)
    change ((F (e.symm o)).restrict (E₀ (e.symm o))).map f =
      (G (e (e.symm o))).restrict (E (e (e.symm o))) at hr
    rw [e.apply_symm_apply] at hr
    have hmass : F (e.symm o) (E₀ (e.symm o)) = G o (E o) := by
      have hh := congrArg (fun μ : Measure ({i // i ∈ I} → C(Set.Icc L R, ℝ)) => μ Set.univ) hr
      rw [Measure.map_apply f.measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Set.univ_inter] at hh
      exact hh
    refine ⟨by rw [← hmass]; exact ho.1, ?_⟩
    change ((K₀.comap e.symm e.symm.measurable).map f) o = _
    rw [Kernel.map_apply _ f.measurable, Kernel.comap_apply, ho.2,
      Measure.map_smul _ f.measurable.aemeasurable, hmass, hr]
  · -- The joint law identifies the conditional distribution.
    exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hU hjoint

/-- The full-exterior Gibbs kernel uses only adjacent selected-row comparisons,
by Corwin–Hammond Definition 2.2 and H1 and the full-order transport. -/
theorem rescaledBrownianMelon_subwindow_block_gibbs (N : ℕ)
    (I : Finset (Fin (N + 1))) {A B L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A) :
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
    let O := rescaledMelonSubwindowObserve I A B L R
    let U := rescaledMelonSubwindowSegment I hAL hRB
    let G := fun o : RescaledMelonSubwindowObservation I A B L R => Measure.pi fun i =>
      (brownianBridgeLaw hLR (o.1 i ⟨L, Or.inl le_rfl, hAL, hLR.le.trans hRB⟩)
        (o.1 i ⟨R, Or.inr le_rfl, hAL.trans hLR.le, hRB⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    let E := fun o => {z | rescaledMelonSubwindowBoundaryOrder hAL hRB o z}
    ∃ K : Kernel (RescaledMelonSubwindowObservation I A B L R)
        ({i // i ∈ I} → C(Set.Icc L R, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂P.map O, 0 < G o (E o) ∧ K o = (G o (E o))⁻¹ • (G o).restrict (E o)) ∧
      P.map (fun X => (O X, U X)) = (P.map O) ⊗ₘ K ∧
      condDistrib U O P =ᵐ[P.map O] K := by
  classical
  intro P O U G E
  -- The established full-order kernel retains the entire exterior observation.
  obtain ⟨K, hK, hpos, hjoint, hcond⟩ :=
    rescaledBrownianMelon_subwindow_block_gibbs_fullOrder N I hAL hLR hRB hA
  refine ⟨K, hK, ?_, hjoint, hcond⟩
  -- Positive full-order mass supplies an ordered candidate for each observation.
  filter_upwards [hpos] with o ho
  have hne : {z | rescaledMelonSubwindowOrder hAL hRB o z}.Nonempty := by
    by_contra h
    have hempty : {z | rescaledMelonSubwindowOrder hAL hRB o z} = ∅
      := Set.not_nonempty_iff_eq_empty.mp h
    rw [hempty, measure_empty] at ho
    exact (lt_irrefl 0) ho.1
  obtain ⟨w, hw⟩ := hne
  have hevent : {z | rescaledMelonSubwindowOrder hAL hRB o z} = E o := by
    ext z
    exact rescaledMelonSubwindowOrder_iff_boundary hAL hRB o w z hw
  rw [← hevent]
  exact ho

end PathLaws.DL
