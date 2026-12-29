/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHRandomWindowBridgeModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppedGibbsConditional

/-! # CH stopped melon compact modulus -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped ENNReal NNReal

namespace PathLaws.DL

/-- This Lean derivation supplies the conditioned fiber map used to apply Corwin–Hammond
Proposition 3.6 (11)–(15). The free pushforward is
`physicalBridgeProduct_eq_unit`. The acceptance event transfers by
`rescaledMelon_map_normalized_restricted_law`. -/
theorem stopped_physical_bridge_conditioning_eq_unit (k : ℕ) {l r : ℝ} (h : l < r)
    (x y : Fin k → ℝ) (E : Set (Fin k → C(Icc (0 : ℝ) 1, ℝ)))
    (hE : MeasurableSet E) :
    let P := Measure.pi (fun i : Fin k =>
      (brownianBridgeLaw h (x i) (y i) standardWienerPathLaw : Measure C(Icc l r, ℝ)))
    let F := Measure.pi (fun i : Fin k => unitBridgeKernel standardWienerPathLaw
      (⟨r - l, sub_pos.mpr h⟩, (x i, y i)))
    let f := fun (z : Fin k → C(Icc l r, ℝ)) i => bridgeTimeChange h (z i)
    P (f ⁻¹' E) = F E ∧
      Measure.map f ((P (f ⁻¹' E))⁻¹ • P.restrict (f ⁻¹' E)) =
        (F E)⁻¹ • F.restrict E := by
  intro P F f
  have hf : Measurable f := Measurable.of_eval (fun i =>
    (continuous_bridgeTimeChange h).measurable.comp (measurable_pi_apply i))
  -- Independent physical bridges push forward to the unit bridge product.
  have hfree : P.map f = F := physicalBridgeProduct_eq_unit h x y
  -- The acceptance mass and the restricted measure transfer together.
  have hmass : P (f ⁻¹' E) = F E := by
    rw [← Measure.map_apply hf hE, hfree]
  have htransport := rescaledMelon_map_normalized_restricted_law P f hf E hE
  refine ⟨hmass, ?_⟩
  rw [hfree] at htransport
  exact htransport

/-- This Lean derivation specializes `stopped_physical_bridge_conditioning_eq_unit`
to the actual stopped kernel supplied by `rescaledMelon_stopping_gibbs_joint_law`.
It supplies the bridge input to Corwin–Hammond Proposition 3.6 (11)–(15),
where the source uses a common zero-to-zero bridge coupling and the inverse
acceptance-mass bound. -/
theorem stopped_melon_bridge_fiber_eq_physical {N k : ℕ} (hk : k < N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Icc A B, ℝ))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B}) :
    let q := ⟨p.val, p.property.1, p.property.2.1.le, p.property.2.2⟩
    let z := fun i : Fin k => rescaledMelonAffineReadout
      (X (rescaledMelonTopRow hk.le i).val) q
    let x := fun i => z i ⟨0, by norm_num⟩
    let y := fun i => z i ⟨1, by norm_num⟩
    let w := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) q
    let E : Set (Fin k → C(Icc (0 : ℝ) 1, ℝ)) :=
      {z | (∀ i u, w u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
    let f := fun (z : Fin k → C(Icc p.val.1 p.val.2, ℝ)) i =>
      bridgeTimeChange p.property.2.1 (z i)
    let P := Measure.pi (fun i : Fin k =>
      (brownianBridgeLaw p.property.2.1 (x i) (y i) standardWienerPathLaw :
        Measure C(Icc p.val.1 p.val.2, ℝ)))
    rescaledMelonTopBlockBridgeLaw hk.le X p =
        Measure.map f ((P (f ⁻¹' E))⁻¹ • P.restrict (f ⁻¹' E)) := by
  intro q z x y w E f P
  -- The literal wall-and-order event is a measurable section of the joint event.
  have hE : MeasurableSet E :=
    (measurableSet_joint_normalizedBridge_avoiding k).preimage
      (measurable_const.prodMk measurable_id)
  have h := stopped_physical_bridge_conditioning_eq_unit k p.property.2.1 x y E hE
  have hd : (⟨((⟨p.val.2 - p.val.1, (sub_pos.mpr p.property.2.1).le⟩ : ℝ≥0) : ℝ),
      sub_pos.mpr p.property.2.1⟩ : {t : ℝ // 0 < t}) =
      ⟨p.val.2 - p.val.1, sub_pos.mpr p.property.2.1⟩ := by
    apply Subtype.ext
    rfl
  -- Match durations before comparing the normalized restrictions.
  unfold rescaledMelonTopBlockBridgeLaw
  dsimp only
  cases hd
  simp only [dite_eq_left hk]
  exact h.2.symm

/-- The exterior event in Corwin–Hammond Proposition 3.6 (11) is measurable:
the endpoint vectors and wall are stopped-measurable, and the acceptance mass
is the measurable section of `rescaledMelonProperBridgeEvent`. -/
theorem stopped_melon_good_event_measurable {N k : ℕ} (hk : k < N + 1)
    {A B : ℝ} (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) (M η : ℝ) :
    let p := fun X => ⟨(left X, right X), (hguard X).1.le,
      (hguard X).2.1.le, (hguard X).2.2.le⟩
    let z := fun X (i : Fin k) => rescaledMelonAffineReadout
      (X (rescaledMelonTopRow hk.le i).val) (p X)
    let x := fun X i => z X i ⟨0, by norm_num⟩
    let y := fun X i => z X i ⟨1, by norm_num⟩
    let w := fun X => rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) (p X)
    let F := fun X => Measure.pi (fun i : Fin k => unitBridgeKernel standardWienerPathLaw
      (⟨right X - left X, sub_pos.mpr (hguard X).2.1⟩, (x X i, y X i)))
    let E := fun X => {z : Fin k → C(Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
    MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k)
      A B left right hstop] {X | (∀ i, |x X i| ≤ M) ∧ (∀ i, |y X i| ≤ M) ∧
      ENNReal.ofReal η ≤ F X (E X)} := by
  intro p z x y w F E
  let Ω := Fin (N + 1) → C(Icc A B, ℝ)
  let : MeasurableSpace Ω := rescaledMelonStoppingExterior
    (rescaledMelonTopBlock N k) A B left right hstop
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hl := rescaledMelonStoppingExterior_left_measurable _ A B left right hg hstop
  have hr := rescaledMelonStoppingExterior_right_measurable _ A B left right hg hstop
  -- The affine endpoint evaluations are the stopped exterior endpoint vectors.
  have he := rescaledMelonStoppingExterior_endpointVectors_measurable hk.le A B left right hguard
    hstop
  have hx : Measurable x := by
    convert he.fst using 1
    funext X i
    simp [x, z, p, rescaledMelonAffineReadout]
  have hy : Measurable y := by
    convert he.snd using 1
    funext X i
    simp [y, z, p, rescaledMelonAffineReadout]
  have hw : Measurable w := rescaledMelonStoppingExterior_lowerWall_measurable hk A B left right
    hguard hstop
  let param : Ω → ({t : ℝ // 0 < t} × ((Fin k → ℝ) × (Fin k → ℝ))) :=
    fun X => (⟨right X - left X, sub_pos.mpr (hguard X).2.1⟩, (x X, y X))
  have hp : Measurable param := (Measurable.subtype_mk (hr.sub hl)).prodMk (hx.prodMk hy)
  let K : Kernel (({t : ℝ // 0 < t} × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      C(Icc (0 : ℝ) 1, ℝ)) (Fin k → C(Icc (0 : ℝ) 1, ℝ)) :=
    (rescaledMelonFreeBridgeKernel k).comap Prod.fst measurable_fst
  -- Evaluate the free kernel on the varying measurable acceptance section.
  have ha := Kernel.measurable_kernel_prodMk_left (κ := K)
    (measurableSet_rescaledMelonProperBridgeEvent k)
  have ha' : Measurable (fun X => F X (E X)) := by
    convert ha.comp (hp.prodMk hw) using 1
    funext X
    simp only [K, Kernel.comap_apply, rescaledMelonFreeBridgeKernel_apply,
      rescaledMelonProperBridgeEvent, param, F, E]
    rfl
  -- The finite endpoint bounds and the acceptance cutoff form the good event.
  have hxM : MeasurableSet {X | ∀ i, |x X i| ≤ M} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply i).comp hx).abs measurable_const
  have hyM : MeasurableSet {X | ∀ i, |y X i| ≤ M} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply i).comp hy).abs measurable_const
  exact hxM.inter (hyM.inter (measurableSet_le measurable_const ha'))

/-- Corwin–Hammond Proposition 3.6 (11)–(15): a bound on the bad stopped
exterior mass implies a uniform compact modulus bound at DOV height scale.
The fiber transfer is `stopped_melon_bridge_fiber_eq_physical`; the inverse-clock
transfer uses the lower duration bound and the exact normalized height. -/
theorem rescaledMelon_compact_modulus_of_stopped_good_event
    (k : ℕ) (hkpos : 0 < k) (T M ρ η ε : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M) (hρ : 0 < ρ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {N : ℕ} (hk : k < N + 1) {U V : ℝ}
        (_hU : 0 < rescaledMelonTime ⟨N + 1, Nat.succ_pos N⟩ U)
        (left right : (Fin (N + 1) → C(Icc U V, ℝ)) → ℝ)
        (hguard : ∀ X, U < left X ∧ left X < right X ∧ right X < V)
        (_hstop : ∀ l r, U < l → l < r → r < V →
          MeasurableSet[MeasurableSpace.comap
            (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) U V l r)
            inferInstance] {X | left X ≤ l ∧ r ≤ right X})
        (_hwin : ∀ X, left X ∈ Icc (-T - 2) (-T) ∧ right X ∈ Icc T (T + 2)),
        let Ω := Fin (N + 1) → C(Icc U V, ℝ)
        let S := Fin k → C(Icc (0 : ℝ) 1, ℝ)
        let μ := (rescaledBrownianMelonLaw ⟨N + 1, Nat.succ_pos N⟩).toMeasure
        let P : Measure Ω := μ.map (rescaledMelonNormalizedWindow U V)
        let p := fun X : Ω =>
          (⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le,
            (hguard X).2.2.le⟩ :
            {z : ℝ × ℝ // U ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ V})
        let Y := fun X : Ω => fun i : Fin k =>
          rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) (p X)
        let w := fun X : Ω =>
          rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) (p X)
        let x := fun X : Ω => fun i : Fin k => Y X i ⟨0, by norm_num⟩
        let y := fun X : Ω => fun i : Fin k => Y X i ⟨1, by norm_num⟩
        let F := fun X : Ω => Measure.pi (fun i : Fin k =>
          unitBridgeKernel standardWienerPathLaw
            (⟨right X - left X, sub_pos.mpr (hguard X).2.1⟩, (x X i, y X i)))
        let E := fun X : Ω => {z : S |
          (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
        let G := {X : Ω | (∀ i, |x X i| ≤ M) ∧ (∀ i, |y X i| ≤ M) ∧
          ENNReal.ofReal η ≤ F X (E X)}
        ∀ q : ℝ≥0∞, P Gᶜ ≤ q →
          μ {f | ∃ i : Fin k, ∃ s t : Icc (-T) T,
            dist s t ≤ d ∧
              ρ < dist (f (rescaledMelonTopRow hk.le i).val s.val)
                (f (rescaledMelonTopRow hk.le i).val t.val)} ≤ ENNReal.ofReal ε + q
 := by
  -- Choose the unit scale before the index, stopping clocks and outer law.
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨δ, hδ, hbound⟩ := integrated_normalized_conditioned_bridge_modulus_windows_product
    standardWienerPathLaw standardWienerPathLaw_isBrownian k T M (ρ / Real.sqrt 2) η ε
    hT hM (div_pos hρ hsqrt) hη hε
  refine ⟨2 * T * δ, mul_pos (by linarith) hδ, ?_⟩
  intro N hk U V hU left right hguard hstop hwin Ω S μ P p Y w x y F E G q hq
  let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) U V left right hstop
  have hG : MeasurableSet[m] G := stopped_melon_good_event_measurable hk left right hguard hstop M η
  -- Obtain the actual stopped fibers, their joint law and their probability certificate.
  obtain ⟨κ, ht, hm, hκfin, hκeq, hprob, hjoint⟩ :=
    rescaledMelon_stopping_gibbs_joint_law hk.le hkpos hU left right hguard hstop
  let K : @Kernel Ω S MeasurableSpace.pi inferInstance := κ.comap id (fun s hs => hm s hs)
  let : IsFiniteKernel K := ⟨hκfin.exists_univ_le⟩
  let : MeasurableSpace Ω := MeasurableSpace.pi
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (μ := μ)
    (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2 inferInstance
  let B : Set S := {z | ∃ i : Fin k, ∃ u v : Icc (0 : ℝ) 1,
    dist u v ≤ δ ∧ ρ / Real.sqrt 2 < dist (z i u) (z i v)}
  -- The strict value inequality makes the unit modulus failure event open.
  have hB : MeasurableSet B := by
    have heq : B = ⋃ i : Fin k, ⋃ u : Icc (0 : ℝ) 1, ⋃ v : Icc (0 : ℝ) 1,
        ⋃ (_ : dist u v ≤ δ), {z : S | ρ / Real.sqrt 2 < dist (z i u) (z i v)} := by
      ext z
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact (isOpen_iUnion fun i => isOpen_iUnion fun u => isOpen_iUnion fun v =>
      isOpen_iUnion fun _ => isOpen_lt continuous_const
        (((continuous_eval_const u).comp (continuous_apply i)).dist
          ((continuous_eval_const v).comp (continuous_apply i)))).measurableSet
  -- Transfer each stopped fiber and its acceptance mass, then mix; the
  -- integrated theorem charges the bad exterior mass once.
  have hgood : (P ⊗ₘ K) (univ ×ˢ B) ≤ ENNReal.ofReal ε + q := by
    let ep := fun X : Ω => (fun (z : Fin k → C(Icc (left X) (right X), ℝ)) i =>
      bridgeTimeChange (hguard X).2.1 (z i)) ⁻¹' E X
    have hKprob : ∀ᵐ X ∂P, IsProbabilityMeasure (K X) := by
      change ∀ᵐ X ∂P, IsProbabilityMeasure (κ X)
      exact hprob
    apply hbound P K G (hm G hG) hKprob
      left right (fun X => (hguard X).2.1) x y ep q hq
    intro X hX
    have hEX : MeasurableSet (E X) :=
      (measurableSet_joint_normalizedBridge_avoiding k).preimage
        (measurable_const.prodMk measurable_id)
    have hmap : Measurable (fun (z : Fin k → C(Icc (left X) (right X), ℝ)) i =>
        bridgeTimeChange (hguard X).2.1 (z i)) :=
      Measurable.of_eval (fun i => (continuous_bridgeTimeChange _).measurable.comp
        (measurable_pi_apply i))
    have hmasses := (stopped_physical_bridge_conditioning_eq_unit k
      (hguard X).2.1 (x X) (y X) (E X) hEX).1
    refine ⟨(hwin X).1, (hwin X).2, hX.1, hX.2.1,
      hEX.preimage hmap, ?_, ?_⟩
    · simpa only [ep, hmasses] using hX.2.2
    · change κ X = _
      rw [hκeq X]
      exact stopped_melon_bridge_fiber_eq_physical hk X
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
  -- Test the whole-base stopped joint law and project out the clock pair.
  have hY : Measurable Y :=
    rescaledMelonStoppingInterior_readout_measurable hk.le U V left right hguard hstop
  have ht' : Measurable (fun X : Ω => (left X, right X)) := ht.mono hm le_rfl
  have hlaw := (hjoint univ MeasurableSet.univ).1
  have hproject : P (Y ⁻¹' B) = (P ⊗ₘ K) (univ ×ˢ B) := by
    have hmap := Measure.map_apply (μ := P) (ht'.prodMk hY) (MeasurableSet.univ.prod hB)
    rw [Measure.restrict_univ] at hlaw
    rw [hlaw, Measure.bind_apply (MeasurableSet.univ.prod hB)] at hmap
    · have htest (X : Ω) :
          (Kernel.deterministic (fun X => (left X, right X)) ht' ×ₖ K) X (univ ×ˢ B) = K X B := by
        rw [Kernel.deterministic_prod_apply' ht' K X (MeasurableSet.univ.prod hB)]
        simp only [Set.mk_preimage_prod_right_eq_if, mem_univ, ite_true]
      change (∫⁻ X, (Kernel.deterministic (fun X => (left X, right X)) ht' ×ₖ K)
        X (univ ×ˢ B) ∂P) = _ at hmap
      simp_rw [htest] at hmap
      rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
      simpa only [Set.mk_preimage_prod, preimage_univ, univ_inter] using hmap.symm
    · fun_prop
  have hunit : P (Y ⁻¹' B) ≤ ENNReal.ofReal ε + q := hproject ▸ hgood
  -- Pull the unit failure event back to the original DOV law.
  have hpush : μ ((rescaledMelonNormalizedWindow U V) ⁻¹' (Y ⁻¹' B)) ≤
      ENNReal.ofReal ε + q := by
    calc
      _ = P (Y ⁻¹' B) := (Measure.map_apply (μ := μ)
        (measurable_rescaledMelonNormalizedWindow (n := N + 1) U V) (hY hB)).symm
      _ ≤ _ := hunit
  apply (measure_mono ?_).trans hpush
  intro f hf
  obtain ⟨i, s, t, hst, hheight⟩ := hf
  let X : Ω := rescaledMelonNormalizedWindow U V f
  have hl : left X ≤ -T := (hwin X).1.2
  have hr : T ≤ right X := (hwin X).2.1
  have hdur : 0 < right X - left X := sub_pos.mpr (hguard X).2.1
  have hmin : 2 * T ≤ right X - left X := by linarith
  have hsL : left X ≤ (s : ℝ) := hl.trans s.property.1
  have hsR : (s : ℝ) ≤ right X := s.property.2.trans hr
  have htL : left X ≤ (t : ℝ) := hl.trans t.property.1
  have htR : (t : ℝ) ≤ right X := t.property.2.trans hr
  -- The inverse clock maps both compact-window points into the unit interval.
  let u : Icc (0 : ℝ) 1 := ⟨((s : ℝ) - left X) / (right X - left X),
    div_nonneg (sub_nonneg.mpr hsL) hdur.le,
    (div_le_one hdur).2 (sub_le_sub_right hsR _)⟩
  let v : Icc (0 : ℝ) 1 := ⟨((t : ℝ) - left X) / (right X - left X),
    div_nonneg (sub_nonneg.mpr htL) hdur.le,
    (div_le_one hdur).2 (sub_le_sub_right htR _)⟩
  have hsU : U ≤ (s : ℝ) := (hguard X).1.le.trans hsL
  have hsV : (s : ℝ) ≤ V := hsR.trans (hguard X).2.2.le
  have htU : U ≤ (t : ℝ) := (hguard X).1.le.trans htL
  have htV : (t : ℝ) ≤ V := htR.trans (hguard X).2.2.le
  -- Affine readout at the inverse clock recovers the normalized DOV height.
  have hread_s : Y X i u = f (rescaledMelonTopRow hk.le i).val s.val / Real.sqrt 2 := by
    change X (rescaledMelonTopRow hk.le i).val
      ⟨left X + (right X - left X) * u.val, _⟩ = _
    have hc : left X + (right X - left X) * u.val = (s : ℝ) := by
      dsimp [u]
      field_simp
      ring
    have he : (⟨left X + (right X - left X) * u.val, by rw [hc]; exact ⟨hsU,
                                                          hsV⟩⟩ : Icc U V) = ⟨s.val,
      hsU, hsV⟩ := Subtype.ext hc
    rw [he]
    rfl
  have hread_t : Y X i v = f (rescaledMelonTopRow hk.le i).val t.val / Real.sqrt 2 := by
    change X (rescaledMelonTopRow hk.le i).val
      ⟨left X + (right X - left X) * v.val, _⟩ = _
    have hc : left X + (right X - left X) * v.val = (t : ℝ) := by
      dsimp [v]
      field_simp
      ring
    have he : (⟨left X + (right X - left X) * v.val, by rw [hc]; exact ⟨htU,
                                                          htV⟩⟩ : Icc U V) = ⟨t.val,
      htU, htV⟩ := Subtype.ext hc
    rw [he]
    rfl
  -- Unit distances divide by the duration, which is at least 2T.
  have hdist : dist u v = dist s t / (right X - left X) := by
    simp only [Subtype.dist_eq, Real.dist_eq, u, v]
    rw [← sub_div, show ((s : ℝ) - left X) - ((t : ℝ) - left X) = (s : ℝ) - (t : ℝ) by ring,
      abs_div, abs_of_pos hdur]
  have hsmall : dist u v ≤ δ := by
    rw [hdist, div_le_iff₀ hdur]
    exact hst.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmin hδ.le)
  have hlarge : ρ / Real.sqrt 2 < dist (Y X i u) (Y X i v) := by
    rw [hread_s, hread_t, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hsqrt, ← Real.dist_eq]
    exact (div_lt_div_iff_of_pos_right hsqrt).2 hheight
  exact ⟨i, u, v, hsmall, hlarge⟩
end PathLaws.DL
