/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralBridgeSplit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeCellGluing
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgePath

/-!
Measurable reconstruction for Corwin–Hammond Lemma 5.15. Definition 5.14
restricts to the two exterior pieces and Lemma 5.15 uses their shared cut
heights to specify the central bridge law. Lean supplies the implicit
three-cell reconstruction and its measurable extension.
`ch_brownian_bridge_vector_exterior_central_split_law` supplies the
observation map and the product law of its output.
-/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.DL

/-- The raw rowwise coordinates of `ch_brownian_bridge_vector_exterior_central_split_law`. -/
abbrev CHExteriorCentralCoordinates (n : ℕ) (s t T : ℝ) :=
  (Fin (n + 1) → C(Icc (0 : ℝ) s, ℝ) × C(Icc t T, ℝ)) ×
    (Fin (n + 1) → C(Icc s t, ℝ))

/-- Both residual endpoint values vanish in the centered middle coordinates of
`ch_brownian_bridge_vector_exterior_central_split_law`. -/
def CHExteriorCentralCompatible {n : ℕ} {s t T : ℝ} (hst : s < t)
    (q : CHExteriorCentralCoordinates n s t T) : Prop :=
  ∀ i, q.2 i ⟨s, le_rfl, hst.le⟩ = 0 ∧ q.2 i ⟨t, hst.le, le_rfl⟩ = 0

/-- The compatibility condition for the coordinates of
`ch_brownian_bridge_vector_exterior_central_split_law` is measurable. -/
theorem measurableSet_chExteriorCentralCompatible {n : ℕ} {s t T : ℝ} (hst : s < t) :
    MeasurableSet {q : CHExteriorCentralCoordinates n s t T |
      CHExteriorCentralCompatible hst q} := by
  simp only [CHExteriorCentralCompatible, ofPred_forall, ofPred_and]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter
  · exact measurableSet_singleton (0 : ℝ) |>.preimage ((ContinuousMap.measurable_eval (⟨s, le_rfl,
    hst.le⟩ : Icc s t)).comp
      ((measurable_pi_apply i).comp measurable_snd))
  · exact measurableSet_singleton (0 : ℝ) |>.preimage ((ContinuousMap.measurable_eval (⟨t, hst.le,
    le_rfl⟩ : Icc s t)).comp
      ((measurable_pi_apply i).comp measurable_snd))

/-- The compatible coordinate inclusion for
`ch_brownian_bridge_vector_exterior_central_split_law` is a measurable embedding. -/
theorem measurableEmbedding_chExteriorCentralCompatible {n : ℕ} {s t T : ℝ} (hst : s < t) :
    MeasurableEmbedding ((↑) : {q : CHExteriorCentralCoordinates n s t T //
      CHExteriorCentralCompatible hst q} → CHExteriorCentralCoordinates n s t T) :=
  MeasurableEmbedding.subtypeVal (measurableSet_chExteriorCentralCompatible hst)


/-- The left endpoint of each of the three exterior and central cells. -/
def cellLeft (s t : ℝ) : Fin 3 → ℝ := ![0, s, t]
/-- The right endpoint of each of the three exterior and central cells. -/
def cellRight (s t T : ℝ) : Fin 3 → ℝ := ![s, t, T]

/-- The closed cell at index `i`, viewed inside the observation interval. -/
def cells (s t T : ℝ) (i : Fin 3) : Set (Icc (0 : ℝ) T) :=
  {x | cellLeft s t i ≤ x.val ∧ x.val ≤ cellRight s t T i}

/-- Each of the three interval cells used to reconstruct the full path is closed. -/
theorem cells_closed (s t T : ℝ) (i : Fin 3) : IsClosed (cells s t T i) :=
  (isClosed_le continuous_const continuous_subtypeVal).inter
    (isClosed_le continuous_subtypeVal continuous_const)

/-- The left, middle, and right cells cover the full time interval. -/
theorem cells_cover {s t T : ℝ} :
    ⋃ i, cells s t T i = univ := by
  apply eq_univ_of_forall
  intro x
  -- The cuts divide the physical interval into three closed cells.
  by_cases hxs : x.val ≤ s
  · exact mem_iUnion.mpr ⟨0, ⟨x.property.1, hxs⟩⟩
  by_cases hxt : x.val ≤ t
  · exact mem_iUnion.mpr ⟨1, ⟨(le_of_not_ge hxs), hxt⟩⟩
  · exact mem_iUnion.mpr ⟨2, ⟨(le_of_not_ge hxt), x.property.2⟩⟩

/-- Forward identification of a closed-cover cell with its physical subinterval. -/
def cellMap (s t T : ℝ) (i : Fin 3) :
    C(cells s t T i, Icc (cellLeft s t i) (cellRight s t T i)) :=
  ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

/-- The three continuous pieces of row `j` recovered from the exterior and central coordinates. -/
noncomputable def rowCells {n : ℕ} {s t T : ℝ} (hst : s < t)
    (hs : 0 < s) (htT : t < T) (q : CHExteriorCentralCoordinates n s t T) (j : Fin (n + 1)) :
    ∀ i, C(cells s t T i, ℝ) :=
  Fin.cases ((q.1 j).1.comp (cellMap s t T 0)) (Fin.cases
        ((q.2 j + PathLaws.brownianBridgePath hst
      ((q.1 j).1 ⟨s, hs.le, le_rfl⟩)
      ((q.1 j).2 ⟨t, le_rfl, htT.le⟩)
      (ContinuousMap.const NNReal 0)).comp (cellMap s t T 1))
    (Fin.cases ((q.1 j).2.comp (cellMap s t T 2)) (fun i => Fin.elim0 i)))


/-- Adding the cut chord to the zero-endpoint middle residual gives the observed
left and right join heights, so the three cell paths agree on their overlaps. -/
theorem rowCells_compatible {n : ℕ} {s t T : ℝ} (hs : 0 < s) (hst : s < t)
    (htT : t < T) (q : {q : CHExteriorCentralCoordinates n s t T //
      CHExteriorCentralCompatible hst q}) (j : Fin (n + 1)) :
    PathLaws.Compatible (cells s t T) (rowCells hst hs htT q.val j) := by
  intro i k x hi hk
  -- Equal cells agree; distinct cells overlap only at a cut.
  rcases x with ⟨x, hx⟩
  fin_cases i <;> fin_cases k <;> norm_num [cells, cellLeft, cellRight] at hi hk
  all_goals simp only [rowCells, Fin.cases, cellMap]
  all_goals have hq := q.property j
  case «0».«1» =>
    have he : x = s := by linarith
    subst x
    change (q.val.1 j).1 ⟨s, hs.le, le_rfl⟩ = q.val.2 j ⟨s, le_rfl,
      hst.le⟩ + PathLaws.brownianBridgePath hst ((q.val.1 j).1 ⟨s, hs.le,
          le_rfl⟩) ((q.val.1 j).2 ⟨t,
      le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) ⟨s, le_rfl, hst.le⟩
    rw [hq.1, PathLaws.brownianBridgePath_start hst _ _ _ rfl, zero_add]
  case «0».«2» => exfalso; linarith
  case «1».«0» =>
    have he : x = s := by linarith
    subst x
    symm
    change (q.val.1 j).1 ⟨s, hs.le, le_rfl⟩ = q.val.2 j ⟨s, le_rfl,
      hst.le⟩ + PathLaws.brownianBridgePath hst ((q.val.1 j).1 ⟨s, hs.le,
          le_rfl⟩) ((q.val.1 j).2 ⟨t,
      le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0) ⟨s, le_rfl, hst.le⟩
    rw [hq.1, PathLaws.brownianBridgePath_start hst _ _ _ rfl, zero_add]
  case «1».«2» =>
    have he : x = t := by linarith
    subst x
    change q.val.2 j ⟨t, hst.le, le_rfl⟩ + PathLaws.brownianBridgePath hst ((q.val.1 j).1 ⟨s, hs.le,
      le_rfl⟩) ((q.val.1 j).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0)
          ⟨t, hst.le, le_rfl⟩
      = (q.val.1 j).2 ⟨t, le_rfl, htT.le⟩
    rw [hq.2, PathLaws.brownianBridgePath_end, zero_add]
  case «2».«0» => exfalso; linarith
  case «2».«1» =>
    have he : x = t := by linarith
    subst x
    symm
    change q.val.2 j ⟨t, hst.le, le_rfl⟩ + PathLaws.brownianBridgePath hst ((q.val.1 j).1 ⟨s, hs.le,
      le_rfl⟩) ((q.val.1 j).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0)
          ⟨t, hst.le, le_rfl⟩
      = (q.val.1 j).2 ⟨t, le_rfl, htT.le⟩
    rw [hq.2, PathLaws.brownianBridgePath_end, zero_add]


private theorem measurable_rowCells {n : ℕ} {s t T : ℝ} (hs : 0 < s) (hst : s < t)
    (htT : t < T) (j : Fin (n + 1)) : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      rowCells hst hs htT q j) := by
  apply measurable_pi_iff.mpr
  intro i
  let : LocallyCompactSpace (cells s t T i) := (cells_closed s t T i).locallyCompactSpace
  -- Evaluate each physical cell after measurable projection of its path.
  fin_cases i
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      (q.1 j).1 ⟨u.val.val, u.property⟩)
    exact (ContinuousMap.measurable_eval _).comp
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      (q.2 j + PathLaws.brownianBridgePath hst
        ((q.1 j).1 ⟨s, hs.le, le_rfl⟩) ((q.1 j).2 ⟨t, le_rfl, htT.le⟩)
        (ContinuousMap.const NNReal 0)) ⟨u.val.val, u.property⟩)
    have hm : Measurable (fun q : CHExteriorCentralCoordinates n s t T => q.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have hl : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
        (q.1 j).1 ⟨s, hs.le, le_rfl⟩) :=
      (ContinuousMap.measurable_eval _).comp
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
    have hr : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
        (q.1 j).2 ⟨t, le_rfl, htT.le⟩) :=
      (ContinuousMap.measurable_eval _).comp
        (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
    -- The bridge chord depends measurably on the two observed join heights.
    have hc : Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      PathLaws.brownianBridgePath hst ((q.1 j).1 ⟨s, hs.le, le_rfl⟩)
        ((q.1 j).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0)) :=
      (PathLaws.continuous_brownianBridgePath_joint_provider hst).measurable.comp
      ((hl.prodMk hr).prodMk measurable_const)
    exact (ContinuousMap.measurable_eval _).comp (hm.add hc)
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun q : CHExteriorCentralCoordinates n s t T =>
      (q.1 j).2 ⟨u.val.val, u.property⟩)
    exact (ContinuousMap.measurable_eval _).comp
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))

/-- Lean reconstructs each full path by gluing the compatible pieces at the two observed joins. -/
noncomputable def chExteriorCentralReconstruct {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (q : {q : CHExteriorCentralCoordinates n s t T // CHExteriorCentralCompatible hst q}) :
    Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) := fun j =>
  PathLaws.LastPassage.AiryBridgeCellGluing.closedGlue (cells s t T) (cells_closed s t T)
    cells_cover ⟨rowCells hst hs htT q.val j, rowCells_compatible hs hst htT q j⟩

/-- Closed-cover gluing makes Lean's reconstruction measurable on compatible coordinates. -/
theorem measurable_chExteriorCentralReconstruct {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T) :
    Measurable (chExteriorCentralReconstruct (n := n) hs hst htT) := by
  apply measurable_pi_iff.mpr
  intro j
  -- Send the row to compatible cell paths, then apply closed-cover gluing.
  change Measurable (PathLaws.LastPassage.AiryBridgeCellGluing.closedGlue
    (cells s t T) (cells_closed s t T) cells_cover ∘
    fun q => ⟨rowCells hst hs htT q.val j, rowCells_compatible hs hst htT q j⟩)
  apply (PathLaws.LastPassage.AiryBridgeCellGluing.measurable_closedGlue
    (cells s t T) (cells_closed s t T) cells_cover).comp
  apply Measurable.subtype_mk
  exact (measurable_rowCells hs hst htT j).comp measurable_subtypeVal


/-- Lean's reconstruction agrees with the observed left path on that closed cell. -/
theorem chExteriorCentralReconstruct_left {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (q : {q : CHExteriorCentralCoordinates n s t T // CHExteriorCentralCompatible hst q})
    (j : Fin (n + 1)) (x : Icc (0 : ℝ) T) (hx : x.val ≤ s) :
    chExteriorCentralReconstruct hs hst htT q j x = (q.val.1 j).1 ⟨x.val, x.property.1, hx⟩ := by
  have h : x ∈ cells s t T 0 := ⟨x.property.1, hx⟩
  exact PathLaws.LastPassage.AiryBridgeCellGluing.closedGlue_apply
    (cells s t T) (cells_closed s t T) cells_cover _ 0 ⟨x, h⟩

/-- Lean reconstructs the middle cell by adding the chord of the observed joins. -/
theorem chExteriorCentralReconstruct_middle {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (q : {q : CHExteriorCentralCoordinates n s t T // CHExteriorCentralCompatible hst q})
    (j : Fin (n + 1)) (x : Icc (0 : ℝ) T) (hxs : s ≤ x.val) (hxt : x.val ≤ t) :
    chExteriorCentralReconstruct hs hst htT q j x = q.val.2 j ⟨x.val, hxs, hxt⟩ +
      PathLaws.brownianBridgePath hst ((q.val.1 j).1 ⟨s, hs.le, le_rfl⟩)
        ((q.val.1 j).2 ⟨t, le_rfl, htT.le⟩) (ContinuousMap.const NNReal 0)
        ⟨x.val, hxs, hxt⟩ := by
  have h : x ∈ cells s t T 1 := ⟨hxs, hxt⟩
  exact PathLaws.LastPassage.AiryBridgeCellGluing.closedGlue_apply
    (cells s t T) (cells_closed s t T) cells_cover _ 1 ⟨x, h⟩

/-- Lean's reconstruction agrees with the observed right path on that closed cell. -/
theorem chExteriorCentralReconstruct_right {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (q : {q : CHExteriorCentralCoordinates n s t T // CHExteriorCentralCompatible hst q})
    (j : Fin (n + 1)) (x : Icc (0 : ℝ) T) (hx : t ≤ x.val) :
    chExteriorCentralReconstruct hs hst htT q j x = (q.val.1 j).2 ⟨x.val, hx, x.property.2⟩ := by
  have h : x ∈ cells s t T 2 := ⟨hx, x.property.2⟩
  exact PathLaws.LastPassage.AiryBridgeCellGluing.closedGlue_apply
    (cells s t T) (cells_closed s t T) cells_cover _ 2 ⟨x, h⟩

/-- The literal rowwise observation in `ch_brownian_bridge_vector_exterior_central_split_law`. -/
noncomputable def chExteriorCentralObserve {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) : CHExteriorCentralCoordinates n s t T :=
  (fun j => ((p j).comp (ContinuousMap.inclusion (Icc_subset_Icc le_rfl (hst.trans htT).le)),
    (p j).comp (ContinuousMap.inclusion (Icc_subset_Icc (hs.trans hst).le le_rfl))),
   fun j => (p j).comp (ContinuousMap.inclusion (Icc_subset_Icc hs.le htT.le)) -
    PathLaws.brownianBridgePath hst (p j ⟨s, hs.le, (hst.trans htT).le⟩)
      (p j ⟨t, (hs.trans hst).le, htT.le⟩) (ContinuousMap.const NNReal 0))

/-- The observation of `ch_brownian_bridge_vector_exterior_central_split_law` has zero residual
endpoints. -/
theorem chExteriorCentralObserve_compatible {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :
    CHExteriorCentralCompatible hst (chExteriorCentralObserve hs hst htT p) := by
  intro j
  -- The endpoint values of the chord cancel those of the full path.
  constructor
  · change p j _ - PathLaws.brownianBridgePath hst _ _ _ ⟨s, le_rfl, hst.le⟩ = 0
    rw [PathLaws.brownianBridgePath_start hst _ _ _ rfl]
    simp [ContinuousMap.inclusion, Set.inclusion]
  · change p j _ - PathLaws.brownianBridgePath hst _ _ _ ⟨t, hst.le, le_rfl⟩ = 0
    rw [PathLaws.brownianBridgePath_end]
    simp [ContinuousMap.inclusion, Set.inclusion]

/-- The reconstruction is a left inverse of the literal observation in
`ch_brownian_bridge_vector_exterior_central_split_law`. -/
theorem chExteriorCentralReconstruct_observe {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T)
    (p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :
    chExteriorCentralReconstruct hs hst htT
      ⟨chExteriorCentralObserve hs hst htT p, chExteriorCentralObserve_compatible hs hst htT p⟩ = p
        := by
  funext j
  -- Read the glued path on each cell and cancel the middle chord.
  ext x
  -- The cuts divide the physical interval into three closed cells.
  by_cases hxs : x.val ≤ s
  · rw [chExteriorCentralReconstruct_left hs hst htT _ j x hxs]
    rfl
  by_cases hxt : x.val ≤ t
  · rw [chExteriorCentralReconstruct_middle hs hst htT _ j x (le_of_not_ge hxs) hxt]
    simp [chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion]
  · rw [chExteriorCentralReconstruct_right hs hst htT _ j x (le_of_not_ge hxt)]
    rfl

/-- Extend Lean's compatible reconstruction measurably to all raw coordinates. -/
theorem exists_measurable_chExteriorCentralReconstruct {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T) :
    ∃ F : CHExteriorCentralCoordinates n s t T → (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)),
      Measurable F ∧ ∀ q : {q : CHExteriorCentralCoordinates n s t T //
        CHExteriorCentralCompatible hst q}, F q.val = chExteriorCentralReconstruct hs hst htT
            q := by
  -- Extend from the measurable compatible subtype to all raw coordinates.
  obtain ⟨F, hF, hEq⟩ := (measurableEmbedding_chExteriorCentralCompatible (n := n) (T := T)
    hst).exists_measurable_extend
    (measurable_chExteriorCentralReconstruct hs hst htT) (fun _ => ⟨fun _ => 0⟩)
  exact ⟨F, hF, fun q => congrFun hEq q⟩


/-- A measurable map on raw coordinates recovers every path observed by
`ch_brownian_bridge_vector_exterior_central_split_law`. -/
theorem exists_measurable_chExteriorCentral_leftInverse {n : ℕ} {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (htT : t < T) :
    ∃ F : CHExteriorCentralCoordinates n s t T → (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)),
      Measurable F ∧ (∀ q : {q : CHExteriorCentralCoordinates n s t T //
        CHExteriorCentralCompatible hst q}, F q.val = chExteriorCentralReconstruct hs hst htT q) ∧
      ∀ p, F (chExteriorCentralObserve hs hst htT p) = p := by
  obtain ⟨F, hF, hcompat⟩ := exists_measurable_chExteriorCentralReconstruct (n := n) hs hst htT
  refine ⟨F, hF, hcompat, ?_⟩
  intro p
  rw [hcompat ⟨chExteriorCentralObserve hs hst htT p,
    chExteriorCentralObserve_compatible hs hst htT p⟩]
  exact chExteriorCentralReconstruct_observe hs hst htT p

end PathLaws.DL
