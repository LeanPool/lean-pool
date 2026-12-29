/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonBridgeAcceptance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeNormalizedLaw

/-! Bridge time changes for stopping-domain resampling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace PathLaws.DL

/-- The selected rows are indexed from bottom to top by `Fin k`.
Source: `rescaledMelonTopRow` (Corwin–Hammond, Section 6, (58)). -/
def rescaledMelonTopRowEquiv {N k : ℕ} (hk : k ≤ N + 1) :
    Fin k ≃ {j // j ∈ rescaledMelonTopBlock N k} where
  toFun := rescaledMelonTopRow hk
  invFun j := (⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩ : Fin k).rev
  left_inv i := by
    apply Fin.rev_injective
    apply Fin.ext
    simp [rescaledMelonTopRow]
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    change ((⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩ : Fin k).rev.rev).val = j.val.val
    rw [Fin.rev_rev]

/-- Reindexing the selected product measure by the top-row equivalence preserves
the product kernel. Source: `Measure.pi_map_piCongrLeft` and
`rescaledMelonTopRow` (Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonTopRow_map_product {N k : ℕ} (hk : k ≤ N + 1)
    {E : Type*} [MeasurableSpace E]
    (μ : {j // j ∈ rescaledMelonTopBlock N k} → Measure E)
    [∀ j, SigmaFinite (μ j)] :
    (Measure.pi μ).map (fun z i => z (rescaledMelonTopRow hk i)) =
      Measure.pi (fun i => μ (rescaledMelonTopRow hk i)) := by
  classical
  -- Reindex the finite product along the inverse row equivalence.
  have h := Measure.pi_map_piCongrLeft (rescaledMelonTopRowEquiv hk).symm
    (fun i => μ (rescaledMelonTopRow hk i))
  have hm : (fun j => μ (rescaledMelonTopRow hk ((rescaledMelonTopRowEquiv hk).symm j))) = μ := by
    funext j
    exact congrArg μ ((rescaledMelonTopRowEquiv hk).apply_symm_apply j)
  rw [hm] at h
  convert h using 1
  congr 1
  funext z i
  have hi : (rescaledMelonTopRowEquiv hk).symm (rescaledMelonTopRow hk i) = i :=
    (rescaledMelonTopRowEquiv hk).symm_apply_apply i
  simpa only [hi] using (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin k => E) (rescaledMelonTopRowEquiv hk).symm z
      (rescaledMelonTopRow hk i)).symm

/-- For a proper block, spatial order is order of the reindexed readouts above
the immediate lower wall. Source: `rescaledMelonSpatialOrder_iff_topBlock`
(Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonSpatialOrder_iff_reindexed_proper {N k : ℕ} (hk : k ≤ N + 1)
    (hproper : k < N + 1) {L R : ℝ} (hLR : L < R)
    (o : RescaledMelonSpatialObservation (rescaledMelonTopBlock N k) L R)
    (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Set.Icc L R, ℝ))
    (ho : ∀ y, StrictAnti (fun i => o.2 i y)) :
    let p := ⟨(L, R), le_rfl, hLR.le, le_rfl⟩
    rescaledMelonSpatialOrder o z ↔
      (∀ u, StrictMono (fun i : Fin k =>
        rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u)) ∧
      (∀ i u, rescaledMelonAffineReadout (o.2 (rescaledMelonLowerRow hproper)) p u <
        rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u) := by
  intro p
  -- The lower-row index is independent of its proof of properness.
  rw [rescaledMelonSpatialOrder_iff_topBlock hk hLR o z ho]
  simp only [rescaledMelonTopBlockOrder]
  constructor
  · rintro ⟨hs, hw⟩
    exact ⟨hs, hw hproper⟩
  · rintro ⟨hs, hw⟩
    exact ⟨hs, fun _ => hw⟩

/-- For a full block, spatial order is order of the reindexed readouts.
Source: `rescaledMelonSpatialOrder_iff_topBlock` (Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonSpatialOrder_iff_reindexed_full {N k : ℕ} (hk : k ≤ N + 1)
    (hfull : k = N + 1) {L R : ℝ} (hLR : L < R)
    (o : RescaledMelonSpatialObservation (rescaledMelonTopBlock N k) L R)
    (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Set.Icc L R, ℝ))
    (ho : ∀ y, StrictAnti (fun i => o.2 i y)) :
    let p := ⟨(L, R), le_rfl, hLR.le, le_rfl⟩
    rescaledMelonSpatialOrder o z ↔
      ∀ u, StrictMono (fun i : Fin k =>
        rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u) := by
  intro p
  -- A full block has no lower wall.
  rw [rescaledMelonSpatialOrder_iff_topBlock hk hLR o z ho]
  simp [rescaledMelonTopBlockOrder, hfull, p]

/-- The normalized restricted physical law transports to the normalized
restricted readout law. Source: `Measure.restrict_map` and `Measure.map_smul`
(Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelon_map_normalized_restricted_law {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α) (T : α → β)
    (hT : Measurable T) (A : Set β) (hA : MeasurableSet A) :
    (((P (T ⁻¹' A))⁻¹ • P.restrict (T ⁻¹' A)).map T) =
      ((P.map T) A)⁻¹ • (P.map T).restrict A := by
  -- Transport the acceptance mass and the restricted measure together.
  rw [Measure.map_smul, Measure.restrict_map hT hA, Measure.map_apply hT hA]
  exact hT.aemeasurable


open BrownianBridgeGibbs

private theorem rescaledMelonTopBlock_spatial_expectation {N k : ℕ}
    (hk : k ≤ N + 1) {L R : ℝ} (hLR : L < R)
    (o : RescaledMelonSpatialObservation (rescaledMelonTopBlock N k) L R)
    (A : Set (Fin k → C(Icc (0 : ℝ) 1, ℝ))) (hA : MeasurableSet A)
    (f : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    let x := fun j => o.1 j ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩
    let y := fun j => o.1 j ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩
    let P := Measure.pi fun j => (brownianBridgeLaw hLR (x j) (y j)
      standardWienerPathLaw : Measure C(Icc L R, ℝ))
    let Q := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨R - L, sub_pos.mpr hLR⟩, (x (rescaledMelonTopRow hk i), y (rescaledMelonTopRow hk i)))
    let T := fun (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Icc L R, ℝ)) i =>
      rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) ⟨(L, R), le_rfl, hLR.le, le_rfl⟩
    let E := {z | rescaledMelonSpatialOrder o z}
    E = T ⁻¹' A → 0 < Q A →
    0 < P E ∧ Integrable (f ∘ T) ((P E)⁻¹ • P.restrict E) ∧
      Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
      (∫ z, f (T z) ∂((P E)⁻¹ • P.restrict E)) =
        ∫ z, f z ∂((Q A)⁻¹ • Q.restrict A) := by
  intro x y P Q T E hE hpos
  -- The readout is the accepted bridge time change on each selected coordinate.
  let S := fun (z : Fin k → C(Icc L R, ℝ)) i => bridgeTimeChange hLR (z i)
  let J := fun (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Icc L R, ℝ)) i =>
    z (rescaledMelonTopRow hk i)
  have hS : Measurable S := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hLR).measurable.comp (measurable_pi_apply i)
  have hJ : Measurable J := Measurable.of_eval fun _ => measurable_pi_apply _
  have hT : Measurable T := hS.comp hJ
  have hQ : P.map T = Q := by
    change P.map (S ∘ J) = Q
    rw [← Measure.map_map hS hJ]
    unfold P J
    rw [rescaledMelonTopRow_map_product]
    unfold S
    rw [Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange hLR).measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun i => map_bridgeTimeChange_brownianBridgeLaw
      standardWienerPathLaw hLR (x (rescaledMelonTopRow hk i)) (y (rescaledMelonTopRow hk i)))
  -- Apply the checked restriction transport and retain the physical acceptance mass.
  have hmass : P E = Q A := by rw [← hQ, Measure.map_apply hT hA, hE]
  have hmap : (((P E)⁻¹ • P.restrict E).map T) = (Q A)⁻¹ • Q.restrict A := by
    rw [hE, rescaledMelon_map_normalized_restricted_law P T hT A hA, hQ]
  -- Boundedness gives integrability, and the pushforward gives equality of expectations.
  have hfi : Integrable f ((Q A)⁻¹ • Q.restrict A) := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ne_of_gt hpos))
    exact (integrable_const M).mono hf.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (hM z).trans (le_abs_self M))
  have hfiMap := hfi
  rw [← hmap] at hfiMap
  exact ⟨hmass ▸ hpos,
    (integrable_map_measure hf.measurable.aestronglyMeasurable hT.aemeasurable).mp hfiMap,
    hfi, by rw [← hmap, integral_map hT.aemeasurable hf.measurable.aestronglyMeasurable]⟩

/-- The proper top block has positive physical and unit-window acceptance and
the same expectation after affine readout. Source: `rescaledMelonSpatialOrder_iff_reindexed_proper`
and `rescaledMelonTopBlock_proper_normalized_acceptance_pos`
(Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonTopBlock_proper_spatial_expectation {N k : ℕ}
    (hk : k ≤ N + 1) (hkpos : 0 < k) (hproper : k < N + 1)
    {L R : ℝ} (hLR : L < R) (X : Fin (N + 1) → C(Icc L R, ℝ))
    (hX : ∀ y, StrictMono fun i : Fin (N + 1) => X i.rev y)
    (f : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    let o := rescaledMelonSpatialObserve (rescaledMelonTopBlock N k) L R X
    let x := fun j => o.1 j ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩
    let y := fun j => o.1 j ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩
    let P := Measure.pi fun j => (brownianBridgeLaw hLR (x j) (y j)
      standardWienerPathLaw : Measure C(Icc L R, ℝ))
    let Q := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨R - L, sub_pos.mpr hLR⟩, (x (rescaledMelonTopRow hk i), y (rescaledMelonTopRow hk i)))
    let p := ⟨(L, R), le_rfl, hLR.le, le_rfl⟩
    let T := fun (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Icc L R, ℝ)) i =>
      rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p
    let wall := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hproper).val) p
    let A := {z : Fin k → C(Icc (0 : ℝ) 1, ℝ) | (∀ i u, wall u < z i u) ∧
      ∀ u, StrictMono fun i => z i u}
    let E := {z | rescaledMelonSpatialOrder o z}
    0 < P E ∧ 0 < Q A ∧ Integrable (f ∘ T) ((P E)⁻¹ • P.restrict E) ∧
      Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
      (∫ z, f (T z) ∂((P E)⁻¹ • P.restrict E)) =
        ∫ z, f z ∂((Q A)⁻¹ • Q.restrict A) := by
  intro o x y P Q p T wall A E
  -- Identify the physical event using simultaneous descending order on the exterior rows.
  have ho (u : Icc L R) : StrictAnti fun j => o.2 j u := by
    intro a b hab
    have hh := hX u (Fin.rev_lt_rev.mpr (show a.val < b.val from hab))
    change X b.val u < X a.val u
    simpa only [Fin.rev_rev] using hh
  have hE : E = T ⁻¹' A := by
    ext z
    have h := rescaledMelonSpatialOrder_iff_reindexed_proper hk hproper hLR o z ho
    exact h.trans and_comm
  -- Use the actual readout endpoints to obtain positive limiting acceptance.
  have hobs := (rescaledMelonTopBlock_observe hk hLR.le X).1
  have hx : (fun i => x (rescaledMelonTopRow hk i)) =
      fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p ⟨0, by norm_num⟩ :=
    funext fun i => (hobs i).1
  have hy : (fun i => y (rescaledMelonTopRow hk i)) =
      fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p ⟨1, by norm_num⟩ :=
    funext fun i => (hobs i).2
  have hpos : 0 < Q A := by
    let d : ℝ≥0 := ⟨R - L, sub_nonneg.mpr hLR.le⟩
    have h := rescaledMelonTopBlock_proper_normalized_acceptance_pos hk hkpos hproper X hX p d
      (show (0 : ℝ) < d from sub_pos.mpr hLR)
    change 0 < (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨R - L, sub_pos.mpr hLR⟩,
        ((fun i => x (rescaledMelonTopRow hk i)) i,
          (fun i => y (rescaledMelonTopRow hk i)) i))) A
    rw [hx, hy]
    exact h
  -- Transfer the normalized expectation along the event identification.
  obtain ⟨hp, hiP, hiQ, he⟩ := rescaledMelonTopBlock_spatial_expectation hk hLR o A
    (measurableSet_normalizedBridge_avoiding wall) f hf M hM hE hpos
  exact ⟨hp, hpos, hiP, hiQ, he⟩

/-- The full top block has positive physical and unit-window acceptance and
the same expectation after affine readout. Source: `rescaledMelonSpatialOrder_iff_reindexed_full`
and `rescaledMelonTopBlock_full_normalized_acceptance_pos`
(Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonTopBlock_full_spatial_expectation {N k : ℕ}
    (hk : k ≤ N + 1) (hfull : k = N + 1)
    {L R : ℝ} (hLR : L < R) (X : Fin (N + 1) → C(Icc L R, ℝ))
    (hX : ∀ y, StrictMono fun i : Fin (N + 1) => X i.rev y)
    (f : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    let o := rescaledMelonSpatialObserve (rescaledMelonTopBlock N k) L R X
    let x := fun j => o.1 j ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩
    let y := fun j => o.1 j ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩
    let P := Measure.pi fun j => (brownianBridgeLaw hLR (x j) (y j)
      standardWienerPathLaw : Measure C(Icc L R, ℝ))
    let Q := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨R - L, sub_pos.mpr hLR⟩, (x (rescaledMelonTopRow hk i), y (rescaledMelonTopRow hk i)))
    let p := ⟨(L, R), le_rfl, hLR.le, le_rfl⟩
    let T := fun (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Icc L R, ℝ)) i =>
      rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p
    let A := {z : Fin k → C(Icc (0 : ℝ) 1, ℝ) |
      ∀ u, StrictMono fun i => z i u}
    let E := {z | rescaledMelonSpatialOrder o z}
    0 < P E ∧ 0 < Q A ∧ Integrable (f ∘ T) ((P E)⁻¹ • P.restrict E) ∧
      Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
      (∫ z, f (T z) ∂((P E)⁻¹ • P.restrict E)) =
        ∫ z, f z ∂((Q A)⁻¹ • Q.restrict A) := by
  intro o x y P Q p T A E
  -- Identify the physical event using simultaneous descending order on the exterior rows.
  have ho (u : Icc L R) : StrictAnti fun j => o.2 j u := by
    intro a b hab
    have hh := hX u (Fin.rev_lt_rev.mpr (show a.val < b.val from hab))
    change X b.val u < X a.val u
    simpa only [Fin.rev_rev] using hh
  have hE : E = T ⁻¹' A := by
    ext z
    have h := rescaledMelonSpatialOrder_iff_reindexed_full hk hfull hLR o z ho
    exact h
  -- Use the actual readout endpoints to obtain positive limiting acceptance.
  have hobs := (rescaledMelonTopBlock_observe hk hLR.le X).1
  have hx : (fun i => x (rescaledMelonTopRow hk i)) =
      fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p ⟨0, by norm_num⟩ :=
    funext fun i => (hobs i).1
  have hy : (fun i => y (rescaledMelonTopRow hk i)) =
      fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p ⟨1, by norm_num⟩ :=
    funext fun i => (hobs i).2
  have hpos : 0 < Q A := by
    let d : ℝ≥0 := ⟨R - L, sub_nonneg.mpr hLR.le⟩
    have h := rescaledMelonTopBlock_full_normalized_acceptance_pos hk X hX p d
      (show (0 : ℝ) < d from sub_pos.mpr hLR)
    change 0 < (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨R - L, sub_pos.mpr hLR⟩,
        ((fun i => x (rescaledMelonTopRow hk i)) i,
          (fun i => y (rescaledMelonTopRow hk i)) i))) A
    rw [hx, hy]
    exact h
  -- Transfer the normalized expectation along the event identification.
  obtain ⟨hp, hiP, hiQ, he⟩ := rescaledMelonTopBlock_spatial_expectation hk hLR o A
    measurableSet_ordered_paths f hf M hM hE hpos
  exact ⟨hp, hpos, hiP, hiQ, he⟩

private theorem rescaledMelon_cell_bridge_expectation {N k : ℕ} (hk : k ≤ N + 1)
    (hkpos : 0 < k) {A B L R : ℝ} (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B)
    (X : Fin (N + 1) → C(Icc A B, ℝ)) (hX : ∀ u, StrictMono fun j => X (Fin.rev j) u)
    (F : ({j // j ∈ rescaledMelonTopBlock N k} → C(Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (hF : Continuous F) (C₀ : ℝ) (hC : ∀ z, ‖F z‖ ≤ C₀) :
    let I := rescaledMelonTopBlock N k
    let Y := fun j => (⟨fun u : Icc L R => X j ⟨u.val, hAL.trans u.property.1,
        u.property.2.trans hRB⟩,
      by fun_prop⟩ : C(Icc L R, ℝ))
    let o := rescaledMelonSpatialObserve I L R Y
    let G := Measure.pi fun j => (brownianBridgeLaw hLR
      (Y j.val ⟨L, le_rfl, hLR.le⟩) (Y j.val ⟨R, hLR.le, le_rfl⟩) standardWienerPathLaw :
        Measure C(Icc L R, ℝ))
    let E := {z | rescaledMelonTopBlockOrder hk hLR.le o z}
    let f := fun (z : Fin k → C(Icc (0 : ℝ) 1, ℝ)) =>
      F (fun j => z ((rescaledMelonTopRowEquiv hk).symm j))
    Integrable (fun z => F (fun j => rescaledMelonAffineReadout (z j)
      ⟨(L, R), le_rfl, hLR.le, le_rfl⟩)) ((G E)⁻¹ • G.restrict E) ∧
    Integrable f (rescaledMelonTopBlockBridgeLaw hk X ⟨(L, R), hAL, hLR, hRB⟩) ∧
    (∫ z, F (fun j => rescaledMelonAffineReadout (z j) ⟨(L, R), le_rfl, hLR.le, le_rfl⟩)
      ∂((G E)⁻¹ • G.restrict E)) =
      ∫ z, f z ∂rescaledMelonTopBlockBridgeLaw hk X ⟨(L, R), hAL, hLR, hRB⟩ := by
  intro I Y o G E f
  -- Restrict the simultaneous order and reindex the test by the selected-row equivalence.
  have hY (u : Icc L R) : StrictMono fun j => Y (Fin.rev j) u := hX _
  have ho (u : Icc L R) : StrictAnti fun j => o.2 j u := by
    intro a b hab
    change Y b.val u < Y a.val u
    simpa only [Fin.rev_rev] using hY u (Fin.rev_lt_rev.mpr (show a.val < b.val from hab))
  have he : E = {z | rescaledMelonSpatialOrder o z} := by
    ext z
    exact (rescaledMelonSpatialOrder_iff_topBlock hk hLR o z ho).symm
  have hf : Continuous f := hF.comp (continuous_pi fun _ => continuous_apply _)
  have hfb (z) : ‖f z‖ ≤ C₀ := hC _
  have htest (z : ↥I → C(Icc L R, ℝ)) :
      f (fun i => rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i))
        ⟨(L, R), le_rfl, hLR.le, le_rfl⟩) =
      F (fun j => rescaledMelonAffineReadout (z j) ⟨(L, R), le_rfl, hLR.le, le_rfl⟩) := by
    apply congrArg F
    funext j
    exact congrArg (fun i => rescaledMelonAffineReadout (z i) ⟨(L, R), le_rfl, hLR.le, le_rfl⟩)
      ((rescaledMelonTopRowEquiv hk).apply_symm_apply j)
  -- Transport the normalized restriction using the same event and endpoints.
  rw [he]
  simp_rw [← htest]
  by_cases hb : k < N + 1
  · have h := (rescaledMelonTopBlock_proper_spatial_expectation hk hkpos hb hLR Y hY f hf C₀
    hfb).2.2
    simpa [rescaledMelonTopBlockBridgeLaw, hb, G, o, Y, rescaledMelonAffineReadout,
      rescaledMelonSpatialObserve, NNReal.coe_mk] using! h
  · have h := (rescaledMelonTopBlock_full_spatial_expectation hk (by omega) hLR Y hY f hf C₀
    hfb).2.2
    simpa [rescaledMelonTopBlockBridgeLaw, hb, G, o, Y, rescaledMelonAffineReadout,
      rescaledMelonSpatialObserve, NNReal.coe_mk] using! h

/-- The signed stopping-exterior identity for affine interior readouts follows
from `rescaledMelon_topBlock_dyadic_gibbs_integral` by inward approximation
(Corwin–Hammond, Lemma 2.5, equation (57); the limiting bridge step is (58)).
The remaining steps are exterior measurability of the limiting expectation, extension
to integrable Borel tests, and the final almost-everywhere conditional expectation. -/
theorem rescaledMelon_stopping_gibbs_integral {N k : ℕ} (hk : k ≤ N + 1) (hkpos : 0 < k)
    {A B : ℝ} (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r) inferInstance]
        {X | left X ≤ l ∧ r ≤ right X})
    (H : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ)
    (hH : ∀ l r, A ≤ l → l < r → r ≤ B →
      Measurable[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r) inferInstance]
        ({X | left X ≤ l ∧ r ≤ right X}.indicator H))
    (F : ({j // j ∈ rescaledMelonTopBlock N k} → C(Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (hF : Continuous F) {M C₀ : ℝ} (hM : 0 ≤ M)
    (bH : ∀ X, ‖H X‖ ≤ M) (bF : ∀ z, ‖F z‖ ≤ C₀) :
    let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) := (rescaledBrownianMelonLaw ⟨N + 1,
      by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    let q := fun X => ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1, (hguard X).2.2.le⟩
    let f := fun (z : Fin k → C(Icc (0 : ℝ) 1, ℝ)) => F (fun j => z ((rescaledMelonTopRowEquiv
      hk).symm j))
    let U := fun X => H X * F (fun j => rescaledMelonAffineReadout (X j.val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩)
    let V := fun X => H X * ∫ z, f z ∂rescaledMelonTopBlockBridgeLaw hk X (q X)
    (∀ X, Integrable f (rescaledMelonTopBlockBridgeLaw hk X (q X))) ∧
    Integrable U P ∧ Integrable V P ∧ (∫ X, U X ∂P) = ∫ X, V X ∂P := by
  classical
  intro P q f U V
  let I := rescaledMelonTopBlock N k
  let δ := fun m : ℕ => (2 : ℝ)⁻¹ ^ m
  let J := fun m => ↥(rescaledMelonDyadicPairs A B m)
  let L := fun m (i : J m) => δ m * (i.val.1 : ℝ)
  let R := fun m (i : J m) => δ m * (i.val.2 : ℝ)
  let w := fun m (i : J m) =>
    let h := mem_rescaledMelonDyadicPairs.mp i.property
    (⟨(L m i, R m i), h.1, mul_lt_mul_of_pos_left (by exact_mod_cast h.2.1)
      (by dsimp [δ]; positivity), h.2.2⟩ : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B})
  let cell := fun m (i : J m) =>
    {X | L m i - δ m ≤ left X ∧ left X < L m i ∧ R m i < right X ∧ right X ≤ R m i + δ m}
  let O := fun m i => rescaledMelonSubwindowObserve I A B (L m i) (R m i)
  let test := fun m i (z : ↥I → C(Icc (L m i) (R m i), ℝ)) =>
    F (fun j => rescaledMelonAffineReadout (z j) ⟨(L m i, R m i), le_rfl, (w m i).property.2.1.le,
        le_rfl⟩)
  let Uₘ := fun m X => ∑ i : J m, (cell m i).indicator (fun Y => H Y *
    F (fun j : ↥I => rescaledMelonAffineReadout (Y j.val)
      ⟨(w m i).val, (w m i).property.1, (w m i).property.2.1.le, (w m i).property.2.2⟩)) X
  -- Use the deterministic spatial Gibbs law on each inward cell.
  have finite (m : ℕ) := rescaledMelon_topBlock_dyadic_gibbs_integral hk m hA left right
    (fun X => ⟨(hguard X).1, (hguard X).2.2⟩) hstop H hH F hF hM bH bF
  dsimp only at finite
  choose K _ hK htest hUi hVi heq using finite
  let Vₘ := fun m X => ∑ i : J m, (cell m i).indicator
    (fun Y => H Y * ∫ z, test m i z ∂K m i (O m i Y)) X
  have hUi' (m) : Integrable (Uₘ m) P := hUi m
  have hVi' (m) : Integrable (Vₘ m) P := hVi m
  have heq' (m) : (∫ X, Uₘ m X ∂P) = ∫ X, Vₘ m X ∂P := heq m
  have hKV : ∀ᵐ X ∂P, ∀ m (i : J m), X ∈ cell m i →
      (∫ z, test m i z ∂K m i (O m i X)) = ∫ z, f z ∂rescaledMelonTopBlockBridgeLaw hk X (w m i)
        := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ?_
    obtain ⟨D, hD, hcell⟩ := rescaledMelon_stopping_cell I A B (L m i) (R m i) (δ m)
      (w m i).property.2.1 (by dsimp [δ]; positivity) left right
      (fun X => ⟨(hguard X).1, (hguard X).2.2⟩) hstop
    have hc : MeasurableSet (cell m i) := by
      unfold cell
      rw [hcell]
      exact measurable_rescaledMelonSubwindowObserve I A B _ _ hD
    rw [← ae_restrict_iff' hc]
    filter_upwards [hK m i, ae_mono Measure.restrict_le_self
      (rescaledMelonNormalizedWindow_ordered (B := B) ⟨N + 1, by omega⟩ hA)] with X hlaw hX
    -- Identify the cell kernel with the normalized order restriction before taking its expectation.
    rw [hlaw.2]
    exact (rescaledMelon_cell_bridge_expectation hk hkpos (w m i).property.1 (w m i).property.2.1
      (w m i).property.2.2 X hX F hF C₀ bF).2.2
  -- Collapse the inward sum to the eventually valid rounded pair.
  have hu : ∀ᵐ X ∂P, Filter.Tendsto (fun m => Uₘ m X) Filter.atTop (nhds (U X)) :=
    Filter.Eventually.of_forall fun X => by
      simpa only [Uₘ, cell, Set.indicator, Set.mem_ofPred_eq, U, w, L, R, δ] using!
        tendsto_rescaledMelon_dyadic_readout_sum (hguard X).1.le (hguard X).2.1 (hguard X).2.2.le
          (fun j : ↥I => X j.val) F hF (H X)
  have hv : ∀ᵐ X ∂P, Filter.Tendsto (fun m => Vₘ m X) Filter.atTop (nhds (V X)) := by
    filter_upwards [hKV, rescaledMelonNormalizedWindow_ordered (B := B) ⟨N + 1, by omega⟩ hA]
      with X hXK hX
    let j := fun m => (⌊left X / δ m⌋ + 1, ⌈right X / δ m⌉ - 1)
    let p := fun m => if h : j m ∈ rescaledMelonDyadicPairs A B m then w m ⟨j m, h⟩ else q X
    have hj := eventually_mem_rescaledMelonDyadicPairs (hguard X).1.le (hguard X).2.1 (hguard
      X).2.2.le
    have hp := tendsto_rescaledMelon_strict_dyadic_rounding (left X) (right X) (hguard X).2.1
    have hpair : Filter.Tendsto (fun m => (p m).val) Filter.atTop (nhds (q X).val) := by
      apply (hp.1.prodMk_nhds hp.2.1).congr'
      filter_upwards [hj] with m hm
      have hm' : j m ∈ rescaledMelonDyadicPairs A B m := hm
      dsimp only [p]
      rw [dite_eq_left hm']
      dsimp [w, L, R, j, δ]
      push_cast
      rfl
    have hf : Continuous f := hF.comp (continuous_pi fun _ => continuous_apply _)
    apply (tendsto_const_nhds.mul
      (tendsto_rescaledMelonTopBlockBridgeLaw hk hkpos X hX p (q X) hpair f hf C₀ (fun z => bF
        _)).2.2).congr'
    filter_upwards [hj] with m hm
    have hm' : j m ∈ rescaledMelonDyadicPairs A B m := hm
    have hc : X ∈ cell m ⟨j m, hm'⟩ :=
      (rescaledMelon_dyadic_cell_iff (by dsimp [δ]; positivity) (j m)).2 rfl
    have hs := rescaledMelon_dyadic_sum_eq (A := A) (B := B) m (left X) (right X)
      (fun i => H X * ∫ z, test m i z ∂K m i (O m i X))
    dsimp only at hs
    rw [dite_eq_left hm'] at hs
    have hs' : Vₘ m X = H X * ∫ z, test m ⟨j m, hm'⟩ z ∂K m ⟨j m, hm'⟩ (O m ⟨j m, hm'⟩ X) := by
      simpa only [Vₘ, cell, Set.indicator, Set.mem_ofPred_eq, L, R, δ] using! hs
    rw [hs', hXK m ⟨j m, hm'⟩ hc]
    simp only [p, dite_eq_left hm']
  -- Dominate both signed sums by the product of the uniform test bounds.
  have hc₀ : 0 ≤ C₀ := norm_nonneg (F 0) |>.trans (bF 0)
  have hbound (m X) (v : J m → ℝ) (hb : ∀ i, ‖v i‖ ≤ C₀) :
      ‖∑ i : J m, (cell m i).indicator (fun _ => H X * v i) X‖ ≤ M * C₀ :=
    by
      have hh := norm_rescaledMelon_dyadic_sum_le (mul_nonneg hM hc₀) m (left X) (right X)
        (fun i => H X * v i)
        (fun i => by rw [norm_mul]; exact mul_le_mul (bH X) (hb i) (norm_nonneg _) hM)
      simpa only [cell, Set.indicator, Set.mem_ofPred_eq, L, R, δ] using! hh
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  have pass (g : ℕ → _ → ℝ) (g₀ : _ → ℝ) (hi : ∀ m, Integrable (g m) P)
      (hb : ∀ m X, ‖g m X‖ ≤ M * C₀)
      (ht : ∀ᵐ X ∂P, Filter.Tendsto (fun m => g m X) Filter.atTop (nhds (g₀ X))) :
      Integrable g₀ P ∧ Filter.Tendsto (fun m => ∫ X, g m X ∂P) Filter.atTop
        (nhds (∫ X, g₀ X ∂P)) := by
    -- The almost-everywhere limit inherits measurability and the common bound.
    have hm := fun m => (hi m).aestronglyMeasurable
    refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _ hm ht) (M * C₀) ?_,
      tendsto_integral_filter_of_dominated_convergence (fun _ => M * C₀)
        (Filter.Eventually.of_forall hm) (Filter.Eventually.of_forall fun m =>
          Filter.Eventually.of_forall (hb m)) (integrable_const _) ht⟩
    filter_upwards [ht] with X hX
    exact le_of_tendsto hX.norm (Filter.Eventually.of_forall fun m => hb m X)
  have hU := pass Uₘ U hUi' (fun m X => hbound m X _ (fun _ => bF _)) hu
  have hV := pass Vₘ V hVi' (fun m X => hbound m X _ (fun i => (htest m i (O m i X)).2)) hv
  exact ⟨fun X => integrable_rescaledMelonTopBlockBridgeLaw hk X (q X) f
    (hF.comp (continuous_pi fun _ => continuous_apply _)) C₀ (fun _ => bF _),
    hU.1, hV.1, tendsto_nhds_unique hU.2 (hV.2.congr fun m => (heq' m).symm)⟩

end PathLaws.DL
