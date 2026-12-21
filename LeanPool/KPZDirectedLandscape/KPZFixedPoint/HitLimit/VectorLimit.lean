/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.GaussianHit
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.Oscillation
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.ProductClt
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Joint law of the heights at the packed peaks

Each block uses a disjoint set of geometric coordinates. The block lengths
converge in mesh units to the successive gaps between the peak times.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

/-- The discrete walk heights sampled at the times associated with the wedge peaks. -/
noncomputable def packedPeakHeights {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℝ) (w : ℕ → ℕ) (i : Fin (k + 1)) : ℝ :=
  z - Real.sqrt ε.val * geometricPrefix (packedPeakIndex h ε i) w

/-- The continuum Gaussian heights at the reflected wedge peaks. -/
noncomputable def gaussianPeakHeights {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (w : (packedReflectionWedge h (h.time 0)).sites → ℝ) (i : Fin (k + 1)) : ℝ :=
  z + gridBrownian (packedReflectionWedge h (h.time 0)).sites w (packedReflectedLabel h i)

theorem measurable_packedPeakHeights {k : ℕ} (h : PackedWedge k) (ε : Positive) (z : ℝ) :
    Measurable (packedPeakHeights h ε z) :=
  measurable_pi_iff.mpr fun _i => measurable_const.sub
    ((geometricPrefix_measurable _).const_mul _)

theorem continuous_gaussianPeakHeights {k : ℕ} (h : PackedWedge k) (z : ℝ) :
    Continuous (gaussianPeakHeights h z) := by
  apply continuous_pi
  intro i
  apply continuous_const.add
  unfold gridBrownian
  apply continuous_finsetSum
  intro j _
  split_ifs
  · exact continuous_apply j
  · exact continuous_const

private noncomputable def blockStart {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (i : Fin (k + 1)) : ℕ :=
  if i = 0 then 0 else packedPeakIndex h ε (hitPreviousLabel i)

private noncomputable def blockLength {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (i : Fin (k + 1)) : ℕ :=
  packedPeakIndex h ε i - blockStart h ε i

private theorem eventually_peakIndex_mono {k : ℕ} (h : PackedWedge k) :
    ∀ᶠ ε in positiveAtZero, Monotone (packedPeakIndex h ε) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · have hlt : packedTargetTime h i < packedTargetTime h j :=
      sub_lt_sub_right (h.time_strictMono hij) _
    filter_upwards [(tendsto_packedPeakIndex h i).eventually_lt (tendsto_packedPeakIndex h j) hlt]
      with ε hε _
    exact (Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ ε.property).mp hε)).le
  · apply Eventually.of_forall
    intro ε hle
    rw [le_antisymm hle (le_of_not_gt hij)]

private theorem blockStart_le {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (hm : Monotone (packedPeakIndex h ε)) (i : Fin (k + 1)) :
    blockStart h ε i ≤ packedPeakIndex h ε i := by
  unfold blockStart
  split_ifs
  · exact Nat.zero_le _
  · exact hm (Nat.sub_le ..)

private theorem blockLength_tendsto {k : ℕ} (h : PackedWedge k) (i : Fin (k + 1)) :
    Tendsto (fun ε => ε.val * (blockLength h ε i : ℝ)) positiveAtZero
      (𝓝 (h.time i - h.time (hitPreviousLabel i))) := by
  classical
  by_cases hi : i = 0
  · subst i
    simpa [blockLength, blockStart, packedTargetTime, show hitPreviousLabel (0 : Fin (k + 1)) = 0
      from Fin.ext rfl] using tendsto_packedPeakIndex h 0
  · have hl := (tendsto_packedPeakIndex h i).sub (tendsto_packedPeakIndex h (hitPreviousLabel i))
    have ht : packedTargetTime h i - packedTargetTime h (hitPreviousLabel i) =
        h.time i - h.time (hitPreviousLabel i) := by unfold packedTargetTime; ring
    rw [ht] at hl
    apply hl.congr'
    filter_upwards [eventually_peakIndex_mono h] with ε hm
    have hh := blockStart_le h ε hm i
    simp only [blockStart, hi, ite_false] at hh
    simp only [blockLength, blockStart, hi, ite_false, Nat.cast_sub hh, mul_sub]

private theorem measurePreserving_geometric_blocks {m : ℕ} (a n : Fin m → ℕ)
    (hs : ∀ i j, i < j → a i + n i ≤ a j) :
    MeasurePreserving (fun w : ℕ → ℕ => fun i (j : Fin (n i)) => w (a i + j.val))
      geometricSequence (Measure.pi fun i => geometricSteps (n i)) := by
  let f (ij : Σ i : Fin m, Fin (n i)) : ℕ := a ij.1 + ij.2.val
  have hf : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    change a i + x.val = a j + y.val at he
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h := hs _ _ hij
      omega
    · have hxy : x = y := Fin.ext (by omega)
      subst y
      rfl
    · have h := hs _ _ hij
      omega
  let g (w : (Σ i : Fin m, Fin (n i)) → ℕ) (i : Fin m) (j : Fin (n i)) := w ⟨i, j⟩
  have hmap : geometricSequence.map (fun w (ij : Σ i : Fin m, Fin (n i)) => w (f ij)) =
      Measure.pi (fun _ : (Σ i : Fin m, Fin (n i)) => geometricStep) := by
    rw [geometricSequence, ← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => geometricStep) hf
  have hg : Measurable g := measurable_of_countable _
  have hw : Measurable (fun (w : ℕ → ℕ) (ij : Σ i : Fin m, Fin (n i)) => w (f ij)) :=
    measurable_pi_iff.mpr fun ij => measurable_pi_apply (f ij)
  refine ⟨hg.comp hw, ?_⟩
  change (geometricSequence.map (g ∘ fun w ij => w (f ij))) = _
  rw [← Measure.map_map hg hw, hmap]
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply hg (measurableSet_singleton _)]
  have he : g ⁻¹' {b} = {fun ij => b ij.1 ij.2} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      funext ij
      exact congrFun (congrFun hx ij.1) ij.2
    · rintro rfl
      rfl
  rw [he, Measure.pi_singleton, Measure.pi_singleton, Fintype.prod_sigma]
  simp only [geometricSteps, Measure.pi_singleton]

private theorem blockStart_disjoint {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (hm : Monotone (packedPeakIndex h ε)) (i j : Fin (k + 1)) (hij : i < j) :
    blockStart h ε i + blockLength h ε i ≤ blockStart h ε j := by
  rw [blockLength, Nat.add_sub_of_le (blockStart_le h ε hm i)]
  have hj : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
  simp only [blockStart, hj, ite_false]
  exact hm (Nat.le_sub_one_of_lt hij)

private theorem packed_blocks_sum {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (hm : Monotone (packedPeakIndex h ε)) (w : ℕ → ℕ) (i : Fin (k + 1)) :
    (∑ j : Fin (k + 1), if j ≤ i then
      geometricWalk (fun r : Fin (blockLength h ε j) => w (blockStart h ε j + r.val))
        (blockLength h ε j) else 0) = geometricPrefix (packedPeakIndex h ε i) w := by
  let P (n : ℕ) : ℝ := if hn : n - 1 < k + 1 then
    if n = 0 then 0 else geometricPrefix (packedPeakIndex h ε ⟨n - 1, hn⟩) w else 0
  have hP (j : Fin (k + 1)) :
      geometricWalk (fun r : Fin (blockLength h ε j) => w (blockStart h ε j + r.val))
          (blockLength h ε j) = P (j.val + 1) - P j.val := by
    rw [geometricWalk_clip_eq_hitPrefix (blockStart h ε j) w le_rfl]
    rw [blockLength, Nat.add_sub_of_le (blockStart_le h ε hm j)]
    by_cases h0 : j = 0
    · subst j
      simp [blockStart, P, geometricPrefix]
    · have hn : j.val ≠ 0 := fun hh => h0 (Fin.ext hh)
      have hj : ¬ k < j.val := by omega
      simp [P, hj, hn, blockStart, h0, hitPreviousLabel]
  simp_rw [hP]
  have hsum : (∑ j : Fin (k + 1), if j ≤ i then P (j.val + 1) - P j.val else 0) =
      ∑ j ∈ Finset.range (i.val + 1), (P (j + 1) - P j) := by
    change (∑ j : Fin (k + 1), if j.val ≤ i.val then P (j.val + 1) - P j.val else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ i.val then P (j + 1) - P j else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hb := i.isLt
    omega
  rw [hsum, Finset.sum_range_sub]
  have hi : ¬ k < i.val := by omega
  simp [P, hi]

private def heightFromBlocks {k : ℕ} (z : ℝ) (v : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : ℝ :=
  z - ∑ j : Fin (k + 1), if j ≤ i then v j else 0

private theorem continuous_heightFromBlocks {k : ℕ} (z : ℝ) :
    Continuous (heightFromBlocks (k := k) z) := by
  apply continuous_pi
  intro i
  apply continuous_const.sub
  apply continuous_finsetSum
  intro j _
  split_ifs
  · exact continuous_apply j
  · exact continuous_const

private noncomputable def gaussianBlocks {k : ℕ} (h : PackedWedge k) :
    Measure (Fin (k + 1) → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (Real.toNNReal (2 * (h.time i - h.time (hitPreviousLabel i))))

private theorem gaussianBlocks_reindex {k : ℕ} (h : PackedWedge k) :
    MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (packedReflectedLabel h)) ∘
        (fun v : Fin (k + 1) → ℝ => fun i => -v i))
      (gaussianBlocks h) (gridGaussian (packedReflectionWedge h (h.time 0)).sites) := by
  let g := packedReflectionWedge h (h.time 0)
  let e := packedReflectedLabel h
  have hp := measurePreserving_piCongrLeft
    (fun x : g.sites => gaussianReal 0 (gridIncrementVariance g.sites x)) e
  have he : (Measure.pi fun i => gaussianReal 0 (gridIncrementVariance g.sites (e i))) =
      gaussianBlocks h := by
    unfold gaussianBlocks
    simp only [e, g, packedReflectedLabel_variance]
  rw [he] at hp
  apply hp.comp
  unfold gaussianBlocks
  apply measurePreserving_pi
  intro i
  refine ⟨measurable_neg, ?_⟩
  simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0)
    (v := Real.toNNReal (2 * (h.time i - h.time (hitPreviousLabel i)))))

private theorem gaussianBlocks_zero {k : ℕ} (h : PackedWedge k) :
    ∀ᵐ v ∂gaussianBlocks h, v 0 = 0 := by
  have hp := measurePreserving_eval
    (fun i : Fin (k + 1) => gaussianReal 0 (Real.toNNReal (2 * (h.time i -
      h.time (hitPreviousLabel i))))) (0 : Fin (k + 1))
  have hz : hitPreviousLabel (0 : Fin (k + 1)) = 0 := Fin.ext rfl
  simp only [hz, sub_self, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var] at hp
  have hh : ∀ᵐ v : ℝ ∂Measure.dirac 0, v = 0 := by simp
  exact hp.quasiMeasurePreserving.tendsto_ae.eventually hh

private theorem integral_gaussianBlocks_eq {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ) :
    (∫ v, F (heightFromBlocks z v) ∂gaussianBlocks h) =
      ∫ w, F (gaussianPeakHeights h z w) ∂gridGaussian (packedReflectionWedge h (h.time 0)).sites
        := by
  have hp := gaussianBlocks_reindex h
  let R (w : (packedReflectionWedge h (h.time 0)).sites → ℝ) :=
    F (gaussianPeakHeights h z w)
  have hR : Measurable R :=
    F.continuous.measurable.comp (continuous_gaussianPeakHeights h z).measurable
  change _ = ∫ w, R w ∂gridGaussian (packedReflectionWedge h (h.time 0)).sites
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hR.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [gaussianBlocks_zero h] with v hv
  congr 1
  funext i
  unfold gaussianPeakHeights heightFromBlocks
  rw [packedReflectedLabel_brownian, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  by_cases hj : j = 0
  · subst j
    simp [hv]
  · have hpos : 0 < j := Fin.pos_iff_ne_zero.mpr hj
    by_cases hji : j ≤ i <;> simp [hji, hpos]

theorem tendsto_packedPeakHeights_test {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ) :
    Tendsto (fun ε => ∫ w, F (packedPeakHeights h ε z w) ∂geometricSequence) positiveAtZero
      (𝓝 (∫ w, F (gaussianPeakHeights h z w) ∂gridGaussian (packedReflectionWedge h (h.time
        0)).sites)) := by
  let G := F.compContinuous ⟨heightFromBlocks z, continuous_heightFromBlocks z⟩
  let t (i : Fin (k + 1)) := h.time i - h.time (hitPreviousLabel i)
  have ht (i : Fin (k + 1)) : 0 ≤ t i :=
    sub_nonneg.mpr (h.time_strictMono.monotone (Nat.sub_le ..))
  have hl := tendsto_geometricWalk_product t ht (blockLength h) (blockLength_tendsto h) G
  change Tendsto _ positiveAtZero (𝓝 (∫ v, F (heightFromBlocks z v) ∂gaussianBlocks h)) at hl
  rw [integral_gaussianBlocks_eq] at hl
  apply hl.congr'
  filter_upwards [eventually_peakIndex_mono h] with ε hm
  let n := blockLength h ε
  let a := blockStart h ε
  let W (b : (i : Fin (k + 1)) → Fin (n i) → ℕ) (i : Fin (k + 1)) :=
    Real.sqrt ε.val * geometricWalk (b i) (n i)
  have hp := measurePreserving_geometric_blocks a n (blockStart_disjoint h ε hm)
  change (∫ b, G (W b) ∂(Measure.pi fun i => geometricSteps (n i))) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (measurable_of_countable (fun b => G (W b))).aestronglyMeasurable]
  congr 1
  funext w
  change F (heightFromBlocks z (W (fun i j => w (a i + j.val)))) = _
  congr 1
  funext i
  unfold packedPeakHeights heightFromBlocks
  congr 1
  rw [← packed_blocks_sum h ε hm w i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp only [W, a, n, mul_zero]

/-- The joint law of the discrete heights at the wedge peaks. -/
noncomputable def packedPeakLaw {k : ℕ} (h : PackedWedge k) (z : ℝ) (ε : Positive) :
    ProbabilityMeasure (Fin (k + 1) → ℝ) :=
  ProbabilityMeasure.map ⟨geometricSequence, inferInstance⟩ (packedPeakHeights h ε z)

/-- The joint law of the Gaussian heights at the wedge peaks. -/
noncomputable def gaussianPeakLaw {k : ℕ} (h : PackedWedge k) (z : ℝ) :
    ProbabilityMeasure (Fin (k + 1) → ℝ) := by
  let g := packedReflectionWedge h (h.time 0)
  letI : IsProbabilityMeasure (gridGaussian g.sites) := by
    unfold gridGaussian
    infer_instance
  exact ProbabilityMeasure.map ⟨gridGaussian g.sites, inferInstance⟩ (gaussianPeakHeights h z)

theorem tendsto_packedPeakLaw {k : ℕ} (h : PackedWedge k) (z : ℝ) :
    Tendsto (packedPeakLaw h z) positiveAtZero (𝓝 (gaussianPeakLaw h z)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  change Tendsto (fun ε => ∫ v, F v ∂geometricSequence.map (packedPeakHeights h ε z))
    positiveAtZero (𝓝 (∫ v, F v ∂(gridGaussian (packedReflectionWedge h (h.time 0)).sites).map
      (gaussianPeakHeights h z)))
  simp_rw [integral_map (measurable_packedPeakHeights h _ z).aemeasurable
    F.continuous.measurable.aestronglyMeasurable,
    integral_map (continuous_gaussianPeakHeights h z).measurable.aemeasurable
      F.continuous.measurable.aestronglyMeasurable]
  exact tendsto_packedPeakHeights_test h z F

private theorem hasLaw_sum_gridGaussians (J : Finset ℝ) (s : Finset J) :
    HasLaw (Ω := ↥J → ℝ) (fun w => ∑ j ∈ s, w j)
      (gaussianReal 0 (∑ j ∈ s, gridIncrementVariance J j)) (gridGaussian J) := by
  classical
  unfold gridGaussian
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ => rfl)
  | @insert j s hj ih =>
    let μ (i : J) := gaussianReal 0 (gridIncrementVariance J i)
    have hInd : iIndepFun (fun (i : J) (w : J → ℝ) => w i) (Measure.pi μ) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hind := (hInd.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i) hj).symm
    have he : (∑ i ∈ s, fun w : ↥J → ℝ => w i) = fun w => ∑ i ∈ s, w i :=
      funext fun _ => Finset.sum_apply ..
    rw [he] at hind
    have hjlaw : HasLaw (fun w : J → ℝ => w j) (μ j) (Measure.pi μ) :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval μ j).map_eq⟩
    rw [Finset.sum_insert hj]
    simp_rw [Finset.sum_insert hj]
    refine ⟨(hjlaw.aemeasurable.add ih.aemeasurable), ?_⟩
    change (Measure.pi μ).map ((fun w : ↥J → ℝ => w j) + fun w => ∑ i ∈ s, w i) = _
    simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hind hjlaw ih

theorem gaussianPeakLaw_no_tie {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (hz : z ≠ h.height 0) (i : Fin (k + 1)) :
    (gaussianPeakLaw h z : Measure (Fin (k + 1) → ℝ)) {v | v i = h.height i} = 0 := by
  classical
  let g := packedReflectionWedge h (h.time 0)
  let e := packedReflectedLabel h
  change ((gridGaussian g.sites).map (gaussianPeakHeights h z)) {v | v i = h.height i} = 0
  rw [Measure.map_apply (continuous_gaussianPeakHeights h z).measurable
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
  by_cases hi : i = 0
  · subst i
    have he : {w | gaussianPeakHeights h z w 0 = h.height 0} = ∅ := by
      ext w
      have hv : (e 0).val = 0 := by change h.time 0 - h.time 0 = 0; exact sub_self _
      simp [gaussianPeakHeights, gridBrownian, show (packedReflectedLabel h 0).val = 0 from hv, hz]
    change gridGaussian g.sites {w | gaussianPeakHeights h z w 0 = h.height 0} = 0
    rw [he, measure_empty]
  · let S := g.sites.attach.filter fun y => 0 < (e i).val * y.val ∧ |y.val| ≤ |(e i).val|
    have hm : e i ∈ S := by
      have hneg : (e i).val < 0 :=
        sub_neg.mpr (h.time_strictMono (Fin.pos_iff_ne_zero.mpr hi))
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, mul_pos_of_neg_of_neg hneg hneg, le_rfl⟩
    have hv : 0 < gridIncrementVariance g.sites (e i) := by
      change 0 < gridIncrementVariance g.sites (packedReflectedLabel h i)
      rw [packedReflectedLabel_variance, Real.toNNReal_pos]
      apply mul_pos (by norm_num)
      apply sub_pos.mpr (h.time_strictMono _)
      change i.val - 1 < i.val
      have hh := Fin.pos_iff_ne_zero.mpr hi
      omega
    have hsum : 0 < ∑ j ∈ S, gridIncrementVariance g.sites j :=
      hv.trans_le (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ gridIncrementVariance g.sites j))
        hm)
    have hl := gaussianReal_const_add (hasLaw_sum_gridGaussians g.sites S) z
    have hh : (fun w => z + ∑ j ∈ S, w j) = fun w => gaussianPeakHeights h z w i := by
      funext w
      congr 1
      unfold gridBrownian
      rw [Finset.sum_filter]
      rfl
    rw [hh] at hl
    have hadd := gaussianReal_absolutelyContinuous (0 + z) hsum.ne'
    have hz' : gaussianReal (0 + z) (∑ j ∈ S, gridIncrementVariance g.sites j) {h.height i} = 0 :=
      hadd (by simp)
    have hm' : Measurable (fun w => gaussianPeakHeights h z w i) :=
      (measurable_pi_apply i).comp (continuous_gaussianPeakHeights h z).measurable
    rw [← hl.map_eq, Measure.map_apply hm' (measurableSet_singleton _)] at hz'
    exact hz'

end KPZDirectedLandscape.KPZFixedPoint
