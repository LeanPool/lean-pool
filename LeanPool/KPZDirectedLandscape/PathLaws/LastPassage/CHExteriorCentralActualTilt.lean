/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralStripFactor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralReconstruction
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralAcceptanceCompletedTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! # CH exterior central actual tilt -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal

namespace PathLaws.DL

/-- The affine bridge map translates the centered bridge law to the chord-pinned
law. This is a Lean derivation used to express the central section mass in
physical coordinates in Corwin–Hammond Lemma 5.15. -/
theorem ch_centered_bridge_add_chord_law {a b : ℝ} (h : a < b) (x y : ℝ) :
    (brownianBridgeLaw h 0 0 standardWienerPathLaw : Measure C(Icc a b, ℝ)).map
      (fun p => p + brownianBridgePath h x y (ContinuousMap.const NNReal 0)) =
    (brownianBridgeLaw h x y standardWienerPathLaw : Measure C(Icc a b, ℝ)) := by
  have hm : Measurable (fun p : C(Icc a b, ℝ) =>
      p + brownianBridgePath h x y (ContinuousMap.const NNReal 0)) :=
    measurable_id.add measurable_const
  -- The same Wiener path constructs both bridges; only their chords differ.
  change ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h 0 0)).map _ =
    (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h x y)
  rw [Measure.map_map hm (measurable_brownianBridgePath h 0 0)]
  apply Measure.map_congr
  filter_upwards with w
  ext u
  change (w ⟨u.val-a, sub_nonneg.mpr u.property.1⟩ - (u.val-a)/(b-a)*w ⟨b-a,
      sub_nonneg.mpr h.le⟩ + 0 +
    (u.val-a)/(b-a)*(0-0)) +
    (0 - (u.val-a)/(b-a)*0 + x + (u.val-a)/(b-a)*(y-x)) =
    w ⟨u.val-a, sub_nonneg.mpr u.property.1⟩ - (u.val-a)/(b-a)*w ⟨b-a, sub_nonneg.mpr h.le⟩ + x +
      (u.val-a)/(b-a)*(y-x)
  ring

/-- Rowwise chord translation preserves the independent bridge rows. This is a
Lean derivation used to express the central section mass in physical
coordinates in Corwin–Hammond Lemma 5.15. -/
theorem ch_centered_bridge_product_add_chord_law {a b : ℝ} (h : a < b)
    (n : ℕ) (x y : Fin (n + 1) → ℝ) :
    (Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw h 0 0 standardWienerPathLaw : Measure C(Icc a b, ℝ))).map
        (fun p i => p i + brownianBridgePath h (x i) (y i) (ContinuousMap.const NNReal 0)) =
    Measure.pi (fun i =>
      (brownianBridgeLaw h (x i) (y i) standardWienerPathLaw : Measure C(Icc a b, ℝ))) := by
  -- Translate each independent row by its own observed chord.
  rw [Measure.pi_map_pi (f := fun i (p : C(Icc a b, ℝ)) => p + brownianBridgePath h (x i) (y i)
    (ContinuousMap.const NNReal 0)) (fun i => (measurable_id.add
    (measurable_const : Measurable (fun _ : C(Icc a b, ℝ) =>
      brownianBridgePath h (x i) (y i) (ContinuousMap.const NNReal 0)))).aemeasurable)]
  congr 1
  funext i
  exact ch_centered_bridge_add_chord_law h (x i) (y i)


/-- The existing wall-conditioning and reconstruction results provide the
measurable representative and transfer to observed coordinates. Completion
measurability is a Lean derivation used for the two-stage physical sampling
in Corwin–Hammond Proposition 5.6. -/
theorem ch_central_graph_nullMeasurable
    (T : ℝ≥0) (hT : (2 : ℝ) < T) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, (by linarith : (0 : ℝ) ≤ T)⟩ < x 0)
    (hyg : g ⟨T, (by linarith : (0 : ℝ) ≤ T), le_rfl⟩ < y 0) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hst : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let htT : (T : ℝ) - 1 < T := by linarith
    let μ : Measure (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      Measure.pi (fun i => (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    let S : Set (Icc (0 : ℝ) (T : ℝ)) := {t | (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t}
    let A := {p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
    let Q := (cond μ A).map (chExteriorCentralObserve (n := n) hs hst htT)
    let G : Set (CHExteriorCentralCoordinates n 1 ((T : ℝ) - 1) T) := {q |
      (∀ u : Icc (1 : ℝ) ((T : ℝ) - 1), StrictMono (fun i =>
        q.2 i u + brownianBridgePath hst ((q.1 i).1 ⟨1, hs.le, le_rfl⟩)
          ((q.1 i).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u)) ∧
      ∀ u : Icc (1 : ℝ) ((T : ℝ) - 1),
        f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ <
          q.2 0 u + brownianBridgePath hst ((q.1 0).1 ⟨1, hs.le, le_rfl⟩)
            ((q.1 0).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u}
    NullMeasurableSet G Q := by
  classical
  intro hs hst htT μ S A Q G
  let C : Set (Icc (0 : ℝ) (T : ℝ)) := {u | (1 : ℝ) ≤ u ∧ (u : ℝ) ≤ (T : ℝ) - 1}
  have hC : IsCompact C := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)
  let E : Set (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ u ∈ C, StrictMono (fun i => p i u)) ∧ ∀ u ∈ C, f u < p 0 u}
  let H : Set (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ u ∈ C, StrictMono (fun i => p i u)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ C, f u + δ ≤ p 0 u}
  -- Obtain the physical center's measurable clearance representative.
  obtain ⟨hH, _, hEH, _, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy C hC f g hfg hxg hyg
  change MeasurableSet H at hH
  change E =ᵐ[μ] H at hEH
  have hEH' : E =ᵐ[cond μ A] H := cond_absolutelyContinuous.ae_le hEH
  obtain ⟨R, hR, hcompat, hleft⟩ :=
    exists_measurable_chExteriorCentral_leftInverse (n := n) hs hst htT
  have hF : Measurable (chExteriorCentralObserve (n := n) hs hst htT) := by
    have h := (ch_brownian_bridge_vector_exterior_central_split_law hs hst htT x y).1
    exact h
  -- The reconstruction pushes the split law back to the physical strip law.
  have hmap : Q.map R = cond μ A := by
    dsimp [Q]
    rw [Measure.map_map hR hF]
    have he : R ∘ chExteriorCentralObserve (n := n) hs hst htT = id := by
      funext p
      exact hleft p
    rw [he, Measure.map_id]
  have hpre : (R ⁻¹' E) =ᵐ[Q] (R ⁻¹' H) := by
    have hp : ∀ᵐ q ∂Q, R q ∈ E ↔ R q ∈ H := by
      apply ae_of_ae_map (μ := Q) (p := fun p => p ∈ E ↔ p ∈ H) hR.aemeasurable
      rw [hmap]
      filter_upwards [hEH'] with p hp
      exact hp
    filter_upwards [hp] with q hq
    exact hq
  -- Observed coordinates are compatible, and the middle cell reads as chord plus residual.
  have hqc : ∀ᵐ q ∂Q, CHExteriorCentralCompatible hst q := by
    apply (ae_map_iff hF.aemeasurable
      (measurableSet_chExteriorCentralCompatible hst)).2
    exact Filter.Eventually.of_forall (chExteriorCentralObserve_compatible hs hst htT)
  have hGE : G =ᵐ[Q] (R ⁻¹' E) := by
    filter_upwards [hqc] with q hq
    have hr := hcompat ⟨q, hq⟩
    change q ∈ G ↔ R q ∈ E
    rw [hr]
    change ((∀ u : Icc (1 : ℝ) ((T : ℝ) - 1), StrictMono (fun i => _)) ∧ _) ↔ _
    constructor
    · rintro ⟨ho, hw⟩
      constructor
      · intro u hu
        have hh := ho ⟨u, hu.1, hu.2⟩
        simpa only [chExteriorCentralReconstruct_middle hs hst htT _ _ u hu.1 hu.2] using hh
      · intro u hu
        have hh := hw ⟨u, hu.1, hu.2⟩
        simpa only [chExteriorCentralReconstruct_middle hs hst htT _ _ u hu.1 hu.2] using hh
    · rintro ⟨ho, hw⟩
      constructor
      · intro u
        let v : Icc (0 : ℝ) (T : ℝ) := ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩
        have hh := ho v ⟨u.property.1, u.property.2⟩
        simpa only [chExteriorCentralReconstruct_middle hs hst htT _ _ v u.property.1 u.property.2]
            using hh
      · intro u
        let v : Icc (0 : ℝ) (T : ℝ) := ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩
        have hh := hw v ⟨u.property.1, u.property.2⟩
        simpa only [chExteriorCentralReconstruct_middle hs hst htT _ _ v u.property.1 u.property.2]
            using hh
  exact (hH.preimage hR).nullMeasurableSet.congr (hGE.trans hpre).symm


/-- Chord translation identifies the literal central section mass with the middle
acceptance weight in Corwin–Hammond Lemma 5.15. The transport is a Lean derivation. -/
theorem ch_central_section_mass {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T)
    (n : ℕ) (f : Icc s t → ℝ)
    (ω : Fin (n + 1) → C(Icc (0 : ℝ) s, ℝ) × C(Icc t T, ℝ)) :
    let x := fun i => (ω i).1 ⟨s, hs.le, le_rfl⟩
    let y := fun i => (ω i).2 ⟨t, le_rfl, htT.le⟩
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc s t, ℝ))
    let D : Set (Fin (n + 1) → C(Icc s t, ℝ)) :=
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u}
    ν {p | (∀ u, StrictMono (fun i => p i u +
        brownianBridgePath hst (x i) (y i) (ContinuousMap.const NNReal 0) u)) ∧
      ∀ u, f u < p 0 u + brownianBridgePath hst (x 0) (y 0) (ContinuousMap.const NNReal 0) u} =
      (Measure.pi fun i => (brownianBridgeLaw hst (x i) (y i) standardWienerPathLaw :
        Measure C(Icc s t, ℝ))) D := by
  classical
  intro x y ν D
  let chord : Fin (n + 1) → C(Icc s t, ℝ) := fun i =>
    brownianBridgePath hst (x i) (y i) (ContinuousMap.const NNReal 0)
  let e : (Fin (n + 1) → C(Icc s t, ℝ)) ≃ᵐ (Fin (n + 1) → C(Icc s t, ℝ)) :=
    { toFun := fun p i => p i + chord i
      invFun := fun p i => p i - chord i
      left_inv := by intro p; funext i; exact add_sub_cancel_right _ _
      right_inv := by intro p; funext i; exact sub_add_cancel _ _
      measurable_toFun := Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
      measurable_invFun := Measurable.of_eval fun i => (measurable_pi_apply i).sub measurable_const
        }
  have hlaw : ν.map e = Measure.pi (fun i =>
      (brownianBridgeLaw hst (x i) (y i) standardWienerPathLaw : Measure C(Icc s t, ℝ))) := by
    exact ch_centered_bridge_product_add_chord_law hst n x y
  -- A measurable equivalence transfers even the literal, possibly non-Borel event.
  rw [← hlaw, e.map_apply]
  rfl


/-- A Lean completed-event conditioning step for the conditioning identity
used with Corwin–Hammond Definition 5.14: replace the event by a measurable
representative and apply `map_cond_preimage` from
`AvoidingWalkConditioningLimit.lean`. -/
theorem ch_map_cond_completed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (F : α → β) (hF : Measurable F) (G : Set β)
    (hG : NullMeasurableSet G (μ.map F)) :
    (cond μ (F ⁻¹' G)).map F = cond (μ.map F) G := by
  obtain ⟨H, hH, hGH⟩ := hG
  have hpre : F ⁻¹' G =ᵐ[μ] F ⁻¹' H := by
    have he : ∀ᵐ q ∂μ.map F, q ∈ G ↔ q ∈ H := by
      filter_upwards [hGH] with q hq
      exact hq
    have hf := ae_of_ae_map hF.aemeasurable he
    filter_upwards [hf] with p hp
    exact hp
  have hc₁ : cond μ (F ⁻¹' G) = cond μ (F ⁻¹' H) := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hpre,
      Measure.restrict_congr_set hpre]
  have hc₂ : cond (μ.map F) G = cond (μ.map F) H := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hGH,
      Measure.restrict_congr_set hGH]
  rw [hc₁, hc₂, map_cond_preimage μ F hF H hH]


/-- A Lean completed-event step: successive conditioning reduces to the
intersection, using Mathlib's `cond_cond_eq_cond_inter` after measurable
representatives are chosen. -/
theorem ch_cond_cond_completed {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α)
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) :
    cond (cond μ A) B = cond μ (A ∩ B) := by
  obtain ⟨A', hA', hAA'⟩ := hA
  obtain ⟨B', hB', hBB'⟩ := hB
  have hcondA : cond μ A = cond μ A' := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hAA',
      Measure.restrict_congr_set hAA']
  have hBB'' : B =ᵐ[cond μ A'] B' := cond_absolutelyContinuous.ae_le hBB'
  have hcondB : cond (cond μ A') B = cond (cond μ A') B' := by
    let ν := cond μ A'
    change cond ν B = cond ν B'
    change B =ᵐ[ν] B' at hBB''
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hBB'',
      Measure.restrict_congr_set hBB'']
  have hinter : A ∩ B =ᵐ[μ] A' ∩ B' := by
    filter_upwards [hAA', hBB'] with p ha hb
    exact and_congr ha hb
  have hc : cond μ (A ∩ B) = cond μ (A' ∩ B') := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hinter,
      Measure.restrict_congr_set hinter]
  rw [hcondA, hcondB, hc]
  exact cond_cond_eq_cond_inter hA' hB' μ


/-- The closed exterior strips and the closed middle cell cover the whole
interval in Corwin–Hammond Lemma 5.15. The middle observation reconstructs
its physical path by adding the chord at the two observed cut heights. -/
theorem ch_full_avoidance_eq_strips_inter_middle
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T) (n : ℕ)
    (f : Icc (0 : ℝ) T → ℝ) :
    let S : Set (Icc (0 : ℝ) T) := {u | (u : ℝ) ≤ s ∨ t ≤ u}
    let A := {p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) |
      (∀ u ∈ S, StrictMono (fun i => p i u)) ∧ ∀ u ∈ S, f u < p 0 u}
    let G : Set (CHExteriorCentralCoordinates n s t T) := {q |
      (∀ u : Icc s t, StrictMono (fun i => q.2 i u +
        brownianBridgePath hst ((q.1 i).1 ⟨s, hs.le, le_rfl⟩)
          ((q.1 i).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u)) ∧
      ∀ u : Icc s t, f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ <
        q.2 0 u + brownianBridgePath hst ((q.1 0).1 ⟨s, hs.le, le_rfl⟩)
          ((q.1 0).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u}
    A ∩ (chExteriorCentralObserve (n := n) hs hst htT ⁻¹' G) =
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, f u < p 0 u} := by
  classical
  intro S A G
  ext p
  let q := chExteriorCentralObserve (n := n) hs hst htT p
  let q' : {q : CHExteriorCentralCoordinates n s t T // CHExteriorCentralCompatible hst q} :=
    ⟨q, chExteriorCentralObserve_compatible hs hst htT p⟩
  have hp : chExteriorCentralReconstruct hs hst htT q' = p :=
    chExteriorCentralReconstruct_observe hs hst htT p
  have hmiddle (u : Icc s t) (i : Fin (n + 1)) :
      q.2 i u + brownianBridgePath hst ((q.1 i).1 ⟨s, hs.le, le_rfl⟩)
        ((q.1 i).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u =
      p i ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ := by
    let v : Icc (0 : ℝ) T := ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩
    have h := chExteriorCentralReconstruct_middle hs hst htT q' i v u.property.1 u.property.2
    rw [hp] at h
    exact h.symm
  have hG : q ∈ G ↔
      (∀ u : Icc s t, StrictMono (fun i => p i ⟨u, hs.le.trans u.property.1,
          u.property.2.trans htT.le⟩)) ∧
      ∀ u : Icc s t, f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ <
        p 0 ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ := by
    simp only [G, mem_ofPred_eq, hmiddle]
  change (p ∈ A ∧ q ∈ G) ↔ _
  rw [hG]
  constructor
  · rintro ⟨⟨ho, hw⟩, hm, hmw⟩
    constructor
    · intro u
      by_cases hu : (u : ℝ) ≤ s
      · exact ho u (Or.inl hu)
      by_cases hv : t ≤ (u : ℝ)
      · exact ho u (Or.inr hv)
      · exact hm ⟨u, le_of_not_ge hu, le_of_not_ge hv⟩
    · intro u
      by_cases hu : (u : ℝ) ≤ s
      · exact hw u (Or.inl hu)
      by_cases hv : t ≤ (u : ℝ)
      · exact hw u (Or.inr hv)
      · exact hmw ⟨u, le_of_not_ge hu, le_of_not_ge hv⟩
  · rintro ⟨ho, hw⟩
    exact ⟨⟨fun u _ => ho u, fun u _ => hw u⟩, fun u => ho _, fun u => hw _⟩


/-- Corwin–Hammond Proposition 5.6 describes the two-stage sampling of the
exterior paths followed by the central bridges in physical path coordinates.
The centered residual-coordinate product law and completed graph conditioning
here are Lean derivations of that passage. Lemma 5.15 supplies the exterior
marginal tilt and its normalization. -/
theorem ch_exterior_central_full_split
    (T : ℝ≥0) (hT : (2 : ℝ) < T) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, (by linarith : (0 : ℝ) ≤ T)⟩ < x 0)
    (hyg : g ⟨T, (by linarith : (0 : ℝ) ≤ T), le_rfl⟩ < y 0) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hst : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let htT : (T : ℝ) - 1 < T := by linarith
    let μ : Measure (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      Measure.pi (fun i => (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    let S : Set (Icc (0 : ℝ) (T : ℝ)) := {t | (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t}
    let A := {p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
    let D := {p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t, StrictMono (fun i => p i t)) ∧ ∀ t, f t < p 0 t}
    let F := chExteriorCentralObserve (n := n) hs hst htT
    let B := (cond μ A).map (fun p => (F p).1)
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc (1 : ℝ) ((T : ℝ) - 1), ℝ))
    let G : Set (CHExteriorCentralCoordinates n 1 ((T : ℝ) - 1) T) := {q |
      (∀ u : Icc (1 : ℝ) ((T : ℝ) - 1), StrictMono (fun i => q.2 i u +
        brownianBridgePath hst ((q.1 i).1 ⟨1, hs.le, le_rfl⟩)
          ((q.1 i).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u)) ∧
      ∀ u : Icc (1 : ℝ) ((T : ℝ) - 1),
        f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ < q.2 0 u +
          brownianBridgePath hst ((q.1 0).1 ⟨1, hs.le, le_rfl⟩)
            ((q.1 0).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u}
    NullMeasurableSet G (B.prod ν) ∧ 0 < (B.prod ν) G ∧
      (cond μ D).map F = cond (B.prod ν) G := by
  classical
  intro hs hst htT μ S A D F B ν G
  -- Compact strip and center conditioning provide completed events and positive mass.
  have hF : Measurable F := (ch_brownian_bridge_vector_exterior_central_split_law hs hst htT x y).1
  have hS : IsCompact S := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  obtain ⟨_, hAnull, _, hApos, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy S hS f g hfg hxg hyg
  change NullMeasurableSet A μ at hAnull
  change 0 < μ A at hApos
  let C : Set (Icc (0 : ℝ) (T : ℝ)) := {u | (1 : ℝ) ≤ u ∧ (u : ℝ) ≤ (T : ℝ)-1}
  have hC : IsCompact C := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)
  let E : Set (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ u ∈ C, StrictMono (fun i => p i u)) ∧ ∀ u ∈ C, f u < p 0 u}
  obtain ⟨_, hEnull, _, _, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy C hC f g hfg hxg hyg
  change NullMeasurableSet E μ at hEnull
  obtain ⟨_, _, _, hDpos, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy univ isCompact_univ f g hfg hxg hyg
  have hDpos' : 0 < μ D := by simpa only [mem_univ, forall_const] using hDpos
  -- Strip conditioning retains the centered bridge product as an independent factor.
  have hsplit : (cond μ A).map F = B.prod ν := by
    exact ch_exterior_central_strip_factor T hT n x y hx hy f g hfg hxg hyg
  have hG : NullMeasurableSet G (B.prod ν) := by
    rw [← hsplit]
    exact ch_central_graph_nullMeasurable T hT n x y hx hy f g hfg hxg hyg
  -- The central graph pulls back to the literal physical middle event.
  have hGE : F ⁻¹' G = E := by
    ext p
    simp only [E, C, mem_preimage, mem_ofPred_eq]
    -- Read the observed middle through the reconstruction and its left inverse.
    let q := F p
    let q' : {q : CHExteriorCentralCoordinates n 1 ((T : ℝ) - 1) T //
        CHExteriorCentralCompatible hst q} :=
      ⟨q, chExteriorCentralObserve_compatible hs hst htT p⟩
    have hp : chExteriorCentralReconstruct hs hst htT q' = p :=
      chExteriorCentralReconstruct_observe hs hst htT p
    have hm (u : Icc (1 : ℝ) ((T : ℝ) - 1)) (i : Fin (n + 1)) :
        q.2 i u + brownianBridgePath hst ((q.1 i).1 ⟨1, hs.le, le_rfl⟩)
          ((q.1 i).2 ⟨(T : ℝ)-1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u =
        p i ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ := by
      let v : Icc (0 : ℝ) (T : ℝ) := ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩
      have h := chExteriorCentralReconstruct_middle hs hst htT q' i v u.property.1 u.property.2
      rw [hp] at h
      exact h.symm
    change q ∈ G ↔ _
    simp only [G, mem_ofPred_eq, hm]
    constructor <;> rintro ⟨ho, hw⟩ <;> constructor
    · intro u hu; exact ho ⟨u, hu.1, hu.2⟩
    · intro u hu; exact hw ⟨u, hu.1, hu.2⟩
    · intro u; exact ho ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ ⟨u.property.1,
          u.property.2⟩
    · intro u; exact hw ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ ⟨u.property.1,
          u.property.2⟩
  have hfull : A ∩ E = D := by
    have h := ch_full_avoidance_eq_strips_inter_middle hs hst htT n f
    change A ∩ (F ⁻¹' G) = D at h
    simpa only [hGE] using h
  -- Full-event positivity gives a strictly positive normalizer.
  have hZ : (B.prod ν) G = (μ A)⁻¹ * μ D := by
    rw [← hsplit, Measure.map_apply₀ hF.aemeasurable (by rw [hsplit]; exact hG), hGE]
    simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hAnull, inter_comm E A, hfull]
  have hZpos : 0 < (B.prod ν) G := by
    rw [hZ]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ A)) hDpos'.ne'
  -- Condition successively and push through the split observation.
  have hcond : (cond μ D).map F = cond (B.prod ν) G := by
    have hc := ch_map_cond_completed (cond μ A) F hF G (by rw [hsplit]; exact hG)
    rw [hGE, ch_cond_cond_completed μ A E hAnull hEnull, hfull, hsplit] at hc
    exact hc
  exact ⟨hG, hZpos, hcond⟩


/-- Corwin–Hammond Definition 5.14 specifies the two exterior marginals. Lemma 5.15
gives the tilt by the middle acceptance weight and its normalization. The completed-event
conditioning steps supply this identity for the literal clearance events in Lean. The theorem
retains the guarded scope of the physical bridge law. -/
theorem ch_exterior_central_actual_tilt
    (T : ℝ≥0) (hT : (2 : ℝ) < T) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, (by linarith : (0 : ℝ) ≤ T)⟩ < x 0)
    (hyg : g ⟨T, (by linarith : (0 : ℝ) ≤ T), le_rfl⟩ < y 0) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hst : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let htT : (T : ℝ) - 1 < T := by linarith
    let μ : Measure (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      Measure.pi (fun i => (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    let S : Set (Icc (0 : ℝ) (T : ℝ)) := {t | (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t}
    let A := {p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
    let D := {p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t, StrictMono (fun i => p i t)) ∧ ∀ t, f t < p 0 t}
    let F := chExteriorCentralObserve (n := n) hs hst htT
    let B := (cond μ A).map (fun p => (F p).1)
    let ν := Measure.pi fun _ : Fin (n + 1) =>
      (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc (1 : ℝ) ((T : ℝ) - 1), ℝ))
    let G : Set (CHExteriorCentralCoordinates n 1 ((T : ℝ) - 1) T) := {q |
      (∀ u : Icc (1 : ℝ) ((T : ℝ) - 1), StrictMono (fun i => q.2 i u +
        brownianBridgePath hst ((q.1 i).1 ⟨1, hs.le, le_rfl⟩)
          ((q.1 i).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u)) ∧
      ∀ u : Icc (1 : ℝ) ((T : ℝ) - 1),
        f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩ < q.2 0 u +
          brownianBridgePath hst ((q.1 0).1 ⟨1, hs.le, le_rfl⟩)
            ((q.1 0).2 ⟨(T : ℝ) - 1, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) u}
    let a := fun ω => (Measure.pi fun i =>
      (brownianBridgeLaw hst ((ω i).1 ⟨1, hs.le, le_rfl⟩)
        ((ω i).2 ⟨(T : ℝ)-1, le_rfl, htT.le⟩) standardWienerPathLaw :
          Measure C(Icc (1 : ℝ) ((T : ℝ) - 1), ℝ)))
      {p | (∀ u, StrictMono (fun i => p i u)) ∧
        ∀ u : Icc (1 : ℝ) ((T : ℝ) - 1), f ⟨u, hs.le.trans u.property.1,
            u.property.2.trans htT.le⟩ < p 0 u}
    let Z := (B.prod ν) G
    0 < Z ∧ AEMeasurable a B ∧ Z = ∫⁻ ω, a ω ∂B ∧
      (cond μ D).map (fun p => (F p).1) = B.withDensity (fun ω => Z⁻¹ * a ω) := by
  classical
  intro hs hst htT μ S A D F B ν G a Z
  have hF : Measurable F := (ch_brownian_bridge_vector_exterior_central_split_law hs hst htT x y).1
  obtain ⟨hG, hZpos, hcond⟩ :=
    ch_exterior_central_full_split T hT n x y hx hy f g hfg hxg hyg
  -- The exterior law is a probability measure after positive strip conditioning.
  have hS : IsCompact S := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  obtain ⟨_, _, _, hApos, _⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy S hS f g hfg hxg hyg
  change 0 < μ A at hApos
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hApos.ne'
  let : IsProbabilityMeasure B := inferInstance
  -- At each exterior observation the section is the free bridge acceptance.
  have hsections : (fun ω => ν (Prod.mk ω ⁻¹' G)) = a := by
    funext ω
    exact ch_central_section_mass hs hst htT n
      (fun u => f ⟨u, hs.le.trans u.property.1, u.property.2.trans htT.le⟩) ω
  obtain ⟨ha, hz, ht⟩ := ch_central_acceptance_completed_tilt B ν hG
  change AEMeasurable (fun ω => ν (Prod.mk ω ⁻¹' G)) B at ha
  change Z = ∫⁻ ω, ν (Prod.mk ω ⁻¹' G) ∂B at hz
  change (cond (B.prod ν) G).map Prod.fst =
    B.withDensity (fun ω => Z⁻¹ * ν (Prod.mk ω ⁻¹' G)) at ht
  refine ⟨hZpos, ?_, ?_, ?_⟩
  · simpa only [hsections] using ha
  · simpa only [hsections] using hz
  · change (cond μ D).map (Prod.fst ∘ F) = _
    rw [← Measure.map_map measurable_fst hF, hcond, ht]
    simp_rw [congrFun hsections]

end PathLaws.DL
