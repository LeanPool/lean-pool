/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralMinimumGapPhysicalWindow
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGibbsBridgePrefixAC
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonLimitGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOptimizerInteriorJumps
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicMeasurable
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport

/-! # Absolute continuity and optimizer interiority of centered Airy slices -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal BigOperators

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- Translation of the time interval preserves a bridge with the same pins and
any driving path law, by the definition of `brownianBridgePath`. -/
theorem map_shiftRows_bridgeLaw {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (n : ℕ) (x y : Fin n → ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i) W :
      Measure C(Icc c d, ℝ))).map (chGapShiftRows e ha hb) =
    Measure.pi (fun i => (brownianBridgeLaw hab (x i) (y i) W :
      Measure C(Icc a b, ℝ))) := by
  have hm : Measurable (fun p : C(Icc c d, ℝ) => p.comp (chGapShiftTime e ha hb)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval _
  rw [show chGapShiftRows e ha hb = (fun p i => (p i).comp (chGapShiftTime e ha hb)) from rfl,
    Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  congr 1
  funext i
  change ((W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath hcd (x i) (y i))).map _ =
    (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath hab (x i) (y i))
  rw [Measure.map_map hm (measurable_brownianBridgePath _ _ _)]
  apply Measure.map_congr
  filter_upwards with w
  ext u
  simp only [Function.comp_apply, ContinuousMap.comp_apply, brownianBridgePath,
    ContinuousMap.coe_mk, chGapShiftTime]
  have he : e + u.val - c = u.val - a := by linarith
  have hd : d - c = b - a := by linarith
  simp only [he, hd]
  have ht : (⟨e + u.val - c, by linarith [u.property.1, ha]⟩ : ℝ≥0) =
      ⟨u.val - a, by linarith [u.property.1]⟩ := NNReal.eq he
  change w ⟨e + u.val - c, _⟩ - _ + _ + _ = w ⟨u.val - a, _⟩ - _ + _ + _
  rw [ht]

/-- Translating a conditioned bridge product transports its literal event by
the inverse clock equivalence, by `ch_gap_shift_cond_all_sets` and
`map_shiftRows_bridgeLaw`. -/
theorem map_shiftRows_conditioned_bridgeLaw {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (e : ℝ) (ha : e + a = c)
    (hb : e + b = d) (n : ℕ) (x y : Fin n → ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (A : Set (Fin n → C(Icc c d, ℝ))) :
    (ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hcd (x i) (y i) W : Measure C(Icc c d, ℝ))) A).map
        (chGapShiftRows e ha hb) =
    ProbabilityTheory.cond (Measure.pi fun i =>
      (brownianBridgeLaw hab (x i) (y i) W : Measure C(Icc a b, ℝ)))
      ((chGapShiftRowsEquiv e ha hb n).symm ⁻¹' A) := by
  let E := chGapShiftRowsEquiv e ha hb n
  have hpre : E ⁻¹' (E.symm ⁻¹' A) = A := by
    ext z
    simp
  have h := ch_gap_shift_cond_all_sets e ha hb n
    (Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i) W : Measure C(Icc c d, ℝ)))
    (E.symm ⁻¹' A)
  change (ProbabilityTheory.cond _ (E ⁻¹' (E.symm ⁻¹' A))).map E = _ at h
  rw [hpre, map_shiftRows_bridgeLaw hab hcd e ha hb n x y W] at h
  exact h

/-- The strict order and lower-wall event on a compact interval is Borel,
using `PathLaws.measurableSet_ordered_paths` and compact projection. -/
theorem measurableSet_strict_topBlock {n : ℕ} {a b : ℝ}
    (w : C(Icc a b, ℝ)) :
    MeasurableSet {z : Fin n → C(Icc a b, ℝ) |
      (∀ i t, w t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)} := by
  have hord := (PathLaws.measurableSet_ordered_paths (n := n) (a := a) (b := b)).preimage
    (show Measurable (fun (z : Fin n → C(Icc a b, ℝ)) i => z i.rev) from
      Measurable.of_eval fun i => measurable_pi_apply i.rev)
  have hw (i : Fin n) : MeasurableSet {z : Fin n → C(Icc a b, ℝ) |
      ∀ t, w t < z i t} := by
    have hc : IsClosed {p : (Fin n → C(Icc a b, ℝ)) × Icc a b |
        p.1 i p.2 ≤ w p.2} := isClosed_le (by fun_prop) (by fun_prop)
    convert (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl using 1
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, not_le]
  convert hord.inter (MeasurableSet.iInter hw) using 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨hl, ho⟩
    refine ⟨?_, hl⟩
    intro t i j hij
    exact ho t (Fin.rev_lt_rev.mpr hij)
  · rintro ⟨ho, hl⟩
    refine ⟨hl, ?_⟩
    intro t i j hij
    simpa only [Fin.rev_rev] using ho t (Fin.rev_lt_rev.mpr hij)

/-- A positive measurable restriction of physical bridges has a centered
prefix absolutely continuous with respect to independent Wiener segments,
by `map_shiftRows_conditioned_bridgeLaw` and `gibbs_bridge_centered_prefix_ac`. -/
theorem shifted_conditioned_bridge_prefix_ac {n : ℕ} (a : ℝ) (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ)
    (A : Set (Fin n → C(Icc a (a + T), ℝ))) (hA : MeasurableSet A)
    (hpos : 0 < (Measure.pi fun i => (brownianBridgeLaw
      (show a < a + T by linarith) (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a (a + T), ℝ))) A) :
    ((ProbabilityTheory.cond (Measure.pi fun i => (brownianBridgeLaw
      (show a < a + T by linarith) (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a (a + T), ℝ))) A).map
      (fun X i => centerPrefix s (prefixPath hs.le
        (chGapShiftRows a (by simp) (by simp) X i)))) ≪
    Measure.pi (fun _ : Fin n => (scaledPathLaw 2 standardWienerPathLaw :
      Measure NonnegativePath).map (brownianSegment s 0)) := by
  let E := chGapShiftRowsEquiv a (show a + 0 = a by simp)
    (show a + (T : ℝ) = a + T by rfl) n
  let D := E.symm ⁻¹' A
  have hD : MeasurableSet D := E.symm.measurable hA
  have hp : 0 < (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc (0 : ℝ) T, ℝ))) D := by
    rw [← map_shiftRows_bridgeLaw hT (show a < a + T by linarith) a
      (by simp) (by simp) n x y (scaledPathLaw 2 standardWienerPathLaw)]
    change 0 < (Measure.map E _) D
    rw [E.map_apply]
    have he : E ⁻¹' D = A := by
      ext z
      simp [D]
    rw [he]
    exact hpos
  have h := (gibbs_bridge_centered_prefix_ac 2 T s (by norm_num) hT hs x y D hD hp).2
  have hF : Measurable (fun X : Fin n → C(Icc (0 : ℝ) T, ℝ) =>
      fun i => centerPrefix s (prefixPath hs.le (X i))) := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun X : Fin n → C(Icc (0 : ℝ) T, ℝ) => prefixPath hs.le (X i) u -
      prefixPath hs.le (X i) ⟨0, le_rfl, s.coe_nonneg⟩)
    exact ((ContinuousMap.measurable_eval u).comp
      ((BrownianBridgeGibbs.measurable_prefixPath hs.le).comp (measurable_pi_apply i))).sub
      ((ContinuousMap.measurable_eval _).comp
        ((BrownianBridgeGibbs.measurable_prefixPath hs.le).comp (measurable_pi_apply i)))
  change (ProbabilityTheory.cond _ D).map _ ≪ _ at h
  change (ProbabilityTheory.cond _ (E.symm ⁻¹' A)).map _ ≪ _ at h
  rw [← map_shiftRows_conditioned_bridgeLaw hT (show a < a + T by linarith)
    a (by simp) (by simp) n x y (scaledPathLaw 2 standardWienerPathLaw) A] at h
  change (Measure.map _ ((ProbabilityTheory.cond _ A).map E)) ≪ _ at h
  rw [Measure.map_map hF E.measurable] at h
  exact h

/-- The time-shifted, centered top rows on `[0,b]` in DOV P:brownian-airy. -/
def airyCenteredSlice (m : ℕ) (a : ℝ) (b : ℝ≥0) (L : LineEnsemble) :
    Fin (m + 1) → C(Icc (0 : ℝ) (b : ℝ), ℝ) :=
  fun i => ⟨fun u => L i.val (a + u.val) - L i.val a, by fun_prop⟩

/-- The clock for the centered compact slice in DOV P:brownian-airy. -/
def airySliceInterval (b : ℝ≥0) : TimeInterval := ⟨(0, b), b.coe_nonneg⟩

/-- Put the compact rows in bottom-to-top passage order for DOV L:close-not-dj.
The endpoint extension supplies whole-line profiles for the finite path API. -/
noncomputable def airySlicePassageRows {m : ℕ} {b : ℝ≥0}
    (z : Fin (m + 1) → C(Icc (0 : ℝ) (b : ℝ), ℝ)) : RowProfiles m :=
  fun i => (z i.rev).comp ⟨projIcc (0 : ℝ) (b : ℝ) b.coe_nonneg, continuous_projIcc⟩

private theorem measurable_airyCenteredSlice (m : ℕ) (a : ℝ) (b : ℝ≥0) :
    Measurable (airyCenteredSlice m a b) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((ContinuousMap.measurable_eval (a + u.val)).comp (measurable_pi_apply i.val)).sub
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply i.val))

private def AllJumpsInterior {m : ℕ} (xy : TimeInterval) (f : RowProfiles m) : Prop :=
  ∀ t : jumpSimplex m xy, (∀ u : jumpSimplex m xy, pathLength f xy u ≤ pathLength f xy t) →
    ∀ j : Fin m, xy.val.1 < t.val j ∧ t.val j < xy.val.2

private theorem measurableSet_allJumpsInterior (m : ℕ) (xy : TimeInterval) :
    MeasurableSet {f : RowProfiles m | AllJumpsInterior xy f} := by
  classical
  let : CompactSpace (jumpSimplex m xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary m xy)
  -- A bad optimizer belongs to a closed graph with a boundary coordinate.
  let D : Set (RowProfiles m × jumpSimplex m xy) :=
    {p | (∀ u : jumpSimplex m xy, pathLength p.1 xy u ≤ pathLength p.1 xy p.2) ∧
      ∃ j : Fin m, p.2.val j ≤ xy.val.1 ∨ xy.val.2 ≤ p.2.val j}
  have hD : D = (⋂ u : jumpSimplex m xy, {p : RowProfiles m × jumpSimplex m xy |
      pathLength p.1 xy u ≤ pathLength p.1 xy p.2}) ∩
      (⋃ j : Fin m, {p : RowProfiles m × jumpSimplex m xy | p.2.val j ≤ xy.val.1} ∪
        {p : RowProfiles m × jumpSimplex m xy | xy.val.2 ≤ p.2.val j}) := by
    ext p
    simp only [D, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_union]
  have hc : IsClosed D := by
    rw [hD]
    refine (isClosed_iInter fun u => isClosed_le
      ((continuous_pathLength_joint xy).comp (continuous_fst.prodMk continuous_const))
      (continuous_pathLength_joint xy)).inter ?_
    refine isClosed_iUnion_of_finite fun j => ?_
    have hj : Continuous (fun p : RowProfiles m × jumpSimplex m xy => p.2.val j) :=
      (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
    exact (isClosed_le hj continuous_const).union (isClosed_le continuous_const hj)
  -- The compact simplex makes the projection of this bad set closed.
  convert (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl using 1
  ext f
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, D,
    exists_and_right, exists_eq_right, AllJumpsInterior]
  push Not
  rfl

private theorem slice_pathLength_scale {m : ℕ} {b : ℝ≥0}
    (z : Fin (m + 1) → C(Icc (0 : ℝ) (b : ℝ), ℝ)) (B : RowProfiles m)
    (c : ℝ) (d : Fin (m + 1) → ℝ)
    (hz : ∀ i (u : Icc (0 : ℝ) (b : ℝ)), z i.rev u = c * B i u.val + d i)
    (t : jumpSimplex m (airySliceInterval b)) :
    pathLength (airySlicePassageRows z) (airySliceInterval b) t =
      c * pathLength B (airySliceInterval b) t := by
  have hmem (j : Fin (m + 2)) :
      Simplex.withEndpoints m 0 (b : ℝ) t.val j ∈ Icc (0 : ℝ) (b : ℝ) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨le_rfl, b.coe_nonneg⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
          (show (b : ℝ) ∈ Icc (0 : ℝ) (b : ℝ) from ⟨b.coe_nonneg, le_rfl⟩)
      · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
          (show t.val k ∈ Icc (0 : ℝ) (b : ℝ) from ⟨t.property.1.1 k, t.property.1.2 k⟩)
  have he (i : Fin (m + 1)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (b : ℝ)) :
      airySlicePassageRows z i x = c * B i x + d i := by
    change z i.rev (projIcc (0 : ℝ) (b : ℝ) b.coe_nonneg x) = _
    rw [projIcc_of_mem _ hx]
    exact hz i ⟨x, hx⟩
  -- The row starts cancel, and the common scaling factors out of the sum.
  unfold pathLength
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [airySliceInterval]
  rw [he i _ (hmem i.succ), he i _ (hmem i.castSucc)]
  ring

private theorem wiener_slice_allJumpsInterior (m : ℕ) (b : ℝ≥0) (hb : 0 < b) :
    ∀ᵐ z ∂(Measure.pi (fun _ : Fin (m + 1) =>
      (scaledPathLaw 2 standardWienerPathLaw : Measure NonnegativePath).map
        (brownianSegment b 0))), AllJumpsInterior (airySliceInterval b) (airySlicePassageRows z)
          := by
  let W : Measure NonnegativePath := standardWienerPathLaw
  let μ := W.prod W
  let ν := Measure.pi (fun _ : Fin (m + 1) => μ)
  let G (w : NonnegativePath × NonnegativePath) := glueBrownianHalves w.1 w.2
  let B (w : Fin (m + 1) → NonnegativePath × NonnegativePath) : RowProfiles m :=
    fun i => G (w i.rev)
  let S (w : NonnegativePath × NonnegativePath) :=
    brownianSegment b 0 (Real.sqrt 2 • w.1)
  let Z (w : Fin (m + 1) → NonnegativePath × NonnegativePath) := fun i => S (w i)
  -- Glue independent Wiener halves and reverse the rows into passage order.
  have hW := standardWienerPathLaw_isBrownian
  have hp : IsBrownianReal (fun t (w : NonnegativePath × NonnegativePath) => w.1 t) μ :=
    ⟨⟨fun I => (hW.hasLaw I).comp measurePreserving_fst.hasLaw⟩,
      Eventually.of_forall fun w => w.1.continuous⟩
  have hn : IsBrownianReal (fun t (w : NonnegativePath × NonnegativePath) => w.2 t) μ :=
    ⟨⟨fun I => (hW.hasLaw I).comp measurePreserving_snd.hasLaw⟩,
      Eventually.of_forall fun w => w.2.continuous⟩
  have hG := isTwoSidedBrownianReal_glue_provider μ Prod.fst Prod.snd hp hn
    (indepFun_prod measurable_id measurable_id)
  have hMG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : NonnegativePath × NonnegativePath =>
      w.1 (Real.toNNReal t) - w.1 0 + w.2 (Real.toNNReal (-t)) - w.2 0)
    fun_prop
  have hB (i : Fin (m + 1)) : IsTwoSidedBrownianReal (fun w => B w i) ν :=
    hG.comp_measurePreserving (measurePreserving_eval _ i.rev)
  have hi : iIndepFun (fun i w => B w i) ν := by
    have h := iIndepFun_pi (μ := fun _ : Fin (m + 1) => μ) (X := fun _ => G)
      (fun _ => hMG.aemeasurable)
    exact h.precomp Fin.rev_injective
  have hopt := brownian_optimizer_jumps_interior B hB hi (airySliceInterval b)
    (show (0 : ℝ) < b from NNReal.coe_pos.mpr hb)
  have hseg : Measurable (brownianSegment b 0) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact measurable_const.add (ContinuousMap.measurable_eval _)
  have hscale : Measurable (fun w : NonnegativePath => Real.sqrt 2 • w) := by fun_prop
  have hS : Measurable S := hseg.comp (hscale.comp measurable_fst)
  have hZ : Measurable Z := Measurable.of_eval fun i => hS.comp (measurable_pi_apply i)
  -- The realized scaled segments have the target independent product law.
  have hlaw : ν.map Z = Measure.pi (fun _ : Fin (m + 1) =>
      (scaledPathLaw 2 standardWienerPathLaw : Measure NonnegativePath).map
        (brownianSegment b 0)) := by
    change (Measure.pi (fun _ : Fin (m + 1) => μ)).map Z = _
    rw [Measure.pi_map_pi (fun _ => hS.aemeasurable)]
    congr 1
    funext i
    change μ.map ((brownianSegment b 0 ∘ (fun w : NonnegativePath => Real.sqrt 2 • w)) ∘
      Prod.fst) = _
    rw [← Measure.map_map (hseg.comp hscale) measurable_fst, measurePreserving_fst.map_eq,
      ← Measure.map_map hseg hscale]
    rfl
  have hM : Measurable (airySlicePassageRows (m := m) (b := b)) :=
    (continuous_pi fun (i : Fin (m + 1)) => (ContinuousMap.continuous_precomp
      ⟨projIcc (0 : ℝ) (b : ℝ) b.coe_nonneg, continuous_projIcc⟩).comp (continuous_apply
        i.rev)).measurable
  rw [← hlaw]
  have hGood : MeasurableSet {z | AllJumpsInterior (airySliceInterval b)
      (airySlicePassageRows (m := m) z)} :=
    hM (measurableSet_allJumpsInterior m (airySliceInterval b))
  apply (ae_map_iff hZ.aemeasurable hGood).2
  -- On the target prefix, scaling and constant row shifts preserve maximizers.
  filter_upwards [hopt] with w hw
  intro t ht
  apply hw t
  intro u
  have he (v : jumpSimplex m (airySliceInterval b)) :=
    slice_pathLength_scale (Z w) (B w) (Real.sqrt 2)
      (fun i => Real.sqrt 2 * (w i.rev).1 0) (by
        intro i r
        simp only [Z, S, brownianSegment, ContinuousMap.coe_mk, B, G, glueBrownianHalves,
          Real.toNNReal_of_nonpos (neg_nonpos.mpr r.property.1)]
        have hr : Real.toNNReal r.val = ⟨r.val, r.property.1⟩ :=
          NNReal.eq (Real.coe_toNNReal _ r.property.1)
        rw [hr]
        change 0 + Real.sqrt 2 * (w i.rev).1 ⟨r.val, r.property.1⟩ = _
        ring) v
  have hu := ht u
  rw [he u, he t] at hu
  exact le_of_mul_le_mul_left hu (Real.sqrt_pos.2 (by norm_num))

section ActualLimit

variable (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))

include hpad hQ hstrict in
/-- DOV P:brownian-airy for the strictly ordered limit of the actual padded
melon laws, by Corwin–Hammond Proposition 3.7 and strict-prefix bridge AC. -/
theorem airy_top_rows_centered_segment_ac (a : ℝ) (b : ℝ≥0) (_hb : 0 < b) (m : ℕ) :
    ((P : Measure LineEnsemble).map (airyCenteredSlice m a b)) ≪
      Measure.pi (fun _ : Fin (m + 1) => (scaledPathLaw 2 standardWienerPathLaw :
        Measure NonnegativePath).map (brownianSegment b 0)) := by
  let T : ℝ≥0 := b + 1
  have hT : (0 : ℝ) < T := by positivity
  have hbT : b < T := by simp [T]
  have hab : a < a + T := by linarith
  let O := exteriorPathObservation 0 m a (a + T)
  let Y := interiorRestriction 0 m a (a + T)
  let F : (Fin (m + 1) → C(Icc a (a + T), ℝ)) →
      Fin (m + 1) → C(Icc (0 : ℝ) (b : ℝ), ℝ) :=
    fun z i => centerPrefix b (prefixPath hbT.le
      (chGapShiftRows a (by simp) (by simp) z i))
  have hO : Measurable O := measurable_exteriorPathObservation 0 m a (a + T)
  have hY : Measurable Y := measurable_interiorRestriction 0 m a (a + T)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun z : Fin (m + 1) → C(Icc a (a + T), ℝ) =>
      z i ⟨a + u.val, _⟩ - z i ⟨a + 0, _⟩)
    exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))
  -- Restrict to the longer physical window, translate the clock, then center.
  have hslice : airyCenteredSlice m a b = F ∘ Y := by
    funext L i
    ext u
    change L i.val (a + u.val) - L i.val a =
      L (0 + i.val) (a + u.val) - L (0 + i.val) (a + 0)
    simp
  obtain ⟨K, hK, hfiber, hjoint, _⟩ := melon_limit_topBlock_gibbs Q hpad P hQ hstrict m hab
  let := hK
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hnull
  have hFS := hF hS
  -- Evaluate the centered slice through the joint law on an exterior-interior rectangle.
  have hrect : (fun L => (O L, Y L)) ⁻¹' (univ ×ˢ (F ⁻¹' S)) =
      (F ∘ Y) ⁻¹' S := by ext L; simp
  rw [hslice, Measure.map_apply (hF.comp hY) hS, ← hrect,
    ← Measure.map_apply (hO.prodMk hY) (MeasurableSet.univ.prod hFS)]
  change ((P : Measure LineEnsemble).map (fun L => (O L, Y L))) _ = _
  rw [show ((P : Measure LineEnsemble).map (fun L => (O L, Y L))) =
      ((P : Measure LineEnsemble).map O) ⊗ₘ K from hjoint,
    Measure.compProd_apply_prod MeasurableSet.univ hFS, Measure.restrict_univ,
    lintegral_map (K.measurable_coe hFS) hO]
  -- Each positive normalized fiber gives zero mass to the Wiener-null slice.
  have hzero : ∀ᵐ L ∂(P : Measure LineEnsemble), K (O L) (F ⁻¹' S) = 0 := by
    filter_upwards [hfiber] with L hL
    let A : Set (Fin (m + 1) → C(Icc a (a + T), ℝ)) :=
      {z | (∀ i t, L (m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
    have hA : MeasurableSet A :=
      measurableSet_strict_topBlock ((L (m + 1)).restrict (Icc a (a + T)))
    have hac := shifted_conditioned_bridge_prefix_ac a T b hT hbT
      (fun i : Fin (m + 1) => L i.val a) (fun i => L i.val (a + T)) A hA hL.1
    have hz := hac hnull
    rw [Measure.map_apply hF hS] at hz
    rw [hL.2]
    exact hz
  rw [lintegral_congr_ae hzero, lintegral_zero]

include hpad hQ hstrict in
/-- DOV L:close-not-dj uses strict interiority for every optimizer on a fixed
Airy slice. This follows from DOV P:brownian-airy and `brownian_optimizer_jumps_interior`. -/
theorem airy_top_rows_optimizer_jumps_interior (a : ℝ) (b : ℝ≥0) (hb : 0 < b) (m : ℕ) :
    ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : jumpSimplex m (airySliceInterval b),
      (∀ u : jumpSimplex m (airySliceInterval b),
        pathLength (airySlicePassageRows (airyCenteredSlice m a b L)) (airySliceInterval b) u ≤
          pathLength (airySlicePassageRows (airyCenteredSlice m a b L)) (airySliceInterval b) t) →
      ∀ j : Fin m, 0 < t.val j ∧ t.val j < (b : ℝ) := by
  have hac := airy_top_rows_centered_segment_ac Q hpad P hQ hstrict a b hb m
  -- Absolute continuity pulls the common event back to the actual Airy law.
  exact ae_of_ae_map (measurable_airyCenteredSlice m a b).aemeasurable
    (hac.ae_le (wiener_slice_allJumpsInterior m b hb))

end ActualLimit

end PathLaws.DL
