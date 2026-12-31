/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarCompletion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The planar Cauchy–Crofton integral for finite segment families, with
segment intersections of zero length allowed. The offsets for which a segment
meets a line form the projected closed interval. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal BigOperators Real Interval

private noncomputable abbrev planeToComplex := Complex.orthonormalBasisOneI.repr.symm

/-- Signed perpendicular offset from a line with direction angle θ. -/
noncomputable def lineOffset (θ : ℝ) : Space 2 →ₗ[ℝ] ℝ :=
  (sin θ • Complex.reCLM.toLinearMap - cos θ • Complex.imCLM.toLinearMap).comp
    Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toLinearMap

private theorem lineOffset_eval (θ : ℝ) (x : Space 2) :
    lineOffset θ x = sin θ * (planeToComplex x).re - cos θ * (planeToComplex x).im := rfl

/-- The normalization of one-dimensional Hausdorff measure is one in
every ambient dimension, as can be checked on the unit interval. -/
theorem hmeasure_one_eq_raw {d : ℕ} :
    (hmeasure 1 : Measure (Space d)) = hausdorffMeasure (1 : ℝ) := by
  have hreal : (euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  have h := congrArg (fun μ : Measure ℝ => μ (Icc 0 1)) hreal
  have hunit : (hausdorffMeasure ((1 : ℕ) : ℝ) : Measure ℝ) (Icc 0 1) = 1 := by
    rw [Nat.cast_one, hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  have hC : addHaarScalarFactor (volume : Measure (Space 1))
      (hausdorffMeasure ((1 : ℕ) : ℝ) : Measure (Space 1)) = 1 := by
    apply ENNReal.coe_injective
    change ((addHaarScalarFactor (volume : Measure (Space 1))
      (hausdorffMeasure ((1 : ℕ) : ℝ) : Measure (Space 1)) : NNReal) : ℝ≥0∞) = 1
    rw [euclideanHausdorffMeasure_def, Measure.coe_nnreal_smul_apply, hunit, mul_one,
      Real.volume_Icc] at h
    norm_num at h ⊢
    exact h
  rw [hmeasure, euclideanHausdorffMeasure_def, hC, one_smul, Nat.cast_one]

theorem hmeasure_segment {d : ℕ} (a b : Space d) :
    hmeasure 1 (segment ℝ a b) = edist a b := by
  rw [hmeasure_one_eq_raw, hausdorffMeasure_segment]

private theorem segment_compact {d : ℕ} (a b : Space d) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- Offsets of lines of direction θ hitting an actual segment. -/
theorem lineOffset_segment (θ : ℝ) (a b : Space 2) :
    lineOffset θ '' segment ℝ a b = uIcc (lineOffset θ a) (lineOffset θ b) := by
  rw [← segment_eq_uIcc]
  exact image_segment ℝ (lineOffset θ).toAffineMap _ _

private theorem shadow_volume (x y : ℝ) :
    volume.real (uIcc x y) = |x - y| := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h, Real.volume_real_Icc_of_le h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [uIcc_of_ge h, Real.volume_real_Icc_of_le h, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem shifted_abs_sin (φ : ℝ) :
    (∫ θ in 0..π, |sin (θ - φ)|) = 2 := by
  have hp : Function.Periodic (fun θ => |sin θ|) π := fun θ => by simp [sin_add_pi]
  calc
    _ = ∫ θ in (0 - φ)..(π - φ), |sin θ| :=
      intervalIntegral.integral_comp_sub_right (fun θ => |sin θ|) φ
    _ = ∫ θ in 0..π, |sin θ| := by
      simpa only [zero_sub, zero_add, sub_eq_add_neg, add_comm π] using hp.intervalIntegral_add_eq
        (-φ) 0
    _ = ∫ θ in 0..π, sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (sin_nonneg_of_mem_Icc hθ)
    _ = 2 := by rw [integral_sin]; norm_num

private theorem offset_polar (θ : ℝ) (x : Space 2) :
    lineOffset θ x = ‖planeToComplex x‖ * sin (θ - (planeToComplex x).arg) := by
  rw [lineOffset_eval, sin_sub, mul_sub]
  set z := planeToComplex x
  calc
    _ = sin θ * (‖z‖ * cos z.arg) - cos θ * (‖z‖ * sin z.arg) := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    _ = _ := by ring

/-- The angular integral of the Lebesgue measure of the offsets hitting one
segment is twice its Euclidean Hausdorff length, including a point segment. -/
theorem crofton_segment (a b : Space 2) :
    (∫ θ in 0..π, volume.real (lineOffset θ '' segment ℝ a b)) =
      2 * (hmeasure 1).real (segment ℝ a b) := by
  have hp (θ : ℝ) : volume.real (lineOffset θ '' segment ℝ a b) =
      ‖planeToComplex (a - b)‖ * |sin (θ - (planeToComplex (a - b)).arg)| := by
    rw [lineOffset_segment, shadow_volume, ← map_sub, offset_polar, abs_mul, abs_of_nonneg
      (norm_nonneg _)]
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul, shifted_abs_sin, Measure.real, hmeasure_segment,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg, planeToComplex.norm_map, dist_eq_norm, mul_comm]

private theorem shadow_continuous (a b : Space 2) :
    Continuous (fun θ => volume.real (lineOffset θ '' segment ℝ a b)) := by
  simp_rw [lineOffset_segment, shadow_volume, lineOffset_eval]
  fun_prop

/-- Integration counts one hit for each piece; almost-disjointness in
Hausdorff length lets the piece lengths add to the length of the union. -/
theorem crofton_finite_segments {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (hd : (s : Set ι).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j)))) :
    (∫ θ in 0..π, ∑ i ∈ s, volume.real (lineOffset θ '' segment ℝ (a i) (b i))) =
      2 * (hmeasure 1).real (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  classical
  rw [intervalIntegral.integral_finsetSum (fun i _ => (shadow_continuous (a i)
    (b i)).intervalIntegrable ..),
    measureReal_biUnion_finset₀ hd
      (fun i _ => (segment_compact (a i) (b i)).isClosed.measurableSet.nullMeasurableSet)
      (fun i _ => by rw [hmeasure_segment]; exact edist_ne_top _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => crofton_segment _ _)

/-- Every offset realized on the target is realized on its opaque barrier. -/
theorem BlocksLines.lineOffset_subset {K B : Set (Space 2)} (hb : BlocksLines K B) (θ : ℝ) :
    lineOffset θ '' K ⊆ lineOffset θ '' B := by
  let z : ℂ := ⟨cos θ, sin θ⟩
  let v : Space 2 := planeToComplex.symm z
  have hv : v ≠ 0 := by
    intro hv
    have hz : z = 0 := by simpa [v] using congrArg (fun w : Space 2 => planeToComplex w) hv
    have hc : cos θ = 0 := congrArg Complex.re hz
    have hs : sin θ = 0 := congrArg Complex.im hz
    have h := sin_sq_add_cos_sq θ
    rw [hc, hs] at h
    norm_num at h
  have hoff : lineOffset θ v = 0 := by
    rw [lineOffset_eval]
    simp [v, z, mul_comm]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht⟩ := hb x hx v hv
  exact ⟨x + t • v, ht, by simp [hoff]⟩

/-- For a target with a finite straight opaque barrier, the sum of the
projected lengths dominates the measure of its projected target in each
individual direction. Segment crossings and tangencies are allowed. -/
theorem projected_width_le_of_opaque_segments {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    {K : Set (Space 2)} (hb : BlocksLines K (⋃ i ∈ s, segment ℝ (a i) (b i))) (θ : ℝ) :
    volume.real (lineOffset θ '' K) ≤
      ∑ i ∈ s, volume.real (lineOffset θ '' segment ℝ (a i) (b i)) := by
  classical
  have hsub := hb.lineOffset_subset θ
  simp only [Set.image_iUnion] at hsub
  have hfin (i : ι) : volume (lineOffset θ '' segment ℝ (a i) (b i)) ≠ ⊤ := by
    rw [lineOffset_segment]
    exact isCompact_uIcc.measure_ne_top
  exact (measureReal_mono hsub (ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun i _ => hfin i) (measure_biUnion_finset_le ..))).trans
    (measureReal_biUnion_finset_le _ _)

/-- The number of pieces hit by the line of angle θ and offset t. -/
noncomputable def segmentLineHits {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (θ t : ℝ) : ℝ :=
  ∑ i ∈ s, (lineOffset θ '' segment ℝ (a i) (b i)).indicator (fun _ => (1 : ℝ)) t

theorem segmentLineHits_offset_integral {ι : Type*} (s : Finset ι) (a b : ι → Space 2) (θ : ℝ) :
    (∫ t : ℝ, segmentLineHits s a b θ t) =
      ∑ i ∈ s, volume.real (lineOffset θ '' segment ℝ (a i) (b i)) := by
  classical
  unfold segmentLineHits
  have hI (i : ι) : IsCompact (lineOffset θ '' segment ℝ (a i) (b i)) := by
    rw [lineOffset_segment]; exact isCompact_uIcc
  rw [MeasureTheory.integral_finsetSum s (fun i _ =>
    (integrable_indicator_iff (hI i).isClosed.measurableSet).mpr
      (integrableOn_const (hI i).measure_ne_top))]
  exact Finset.sum_congr rfl (fun i _ => integral_indicator_one (hI i).isClosed.measurableSet)

/-- Count actual line hits first over offsets and then angles. The right
side is the Euclidean Hausdorff measure of the union of the segments. -/
theorem crofton_segment_hits {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (hd : (s : Set ι).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j)))) :
    (∫ θ in 0..π, ∫ t : ℝ, segmentLineHits s a b θ t) =
      2 * (hmeasure 1).real (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  simp_rw [segmentLineHits_offset_integral]
  exact crofton_finite_segments s a b hd

/-- An opaque finite family has at least one segment hit on every target
line, including supporting lines. -/
theorem one_le_segmentLineHits_of_blocks {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    {K : Set (Space 2)} (hb : BlocksLines K (⋃ i ∈ s, segment ℝ (a i) (b i)))
    {θ t : ℝ} (ht : t ∈ lineOffset θ '' K) : 1 ≤ segmentLineHits s a b θ t := by
  classical
  have hm := hb.lineOffset_subset θ ht
  simp only [Set.image_iUnion, Set.mem_iUnion] at hm
  obtain ⟨i, hi, ht⟩ := hm
  unfold segmentLineHits
  calc
    (1 : ℝ) = (lineOffset θ '' segment ℝ (a i) (b i)).indicator (fun _ => (1 : ℝ)) t :=
      (Set.indicator_of_mem ht (fun _ => (1 : ℝ))).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j =>
        (lineOffset θ '' segment ℝ (a j) (b j)).indicator (fun _ => (1 : ℝ)) t)
      (fun j _ => by
        by_cases hj : t ∈ lineOffset θ '' segment ℝ (a j) (b j) <;> simp [hj]) hi

/-- The exact Jones excess of a segment union for a body whose frontier
is also a segment union. A line contributes one per hit barrier piece and
one half per hit boundary piece. The families may meet at vertices or
crossings. No finiteness or incidence quantity is postulated. -/
theorem polygonal_crofton_excess {ι κ : Type*} {K B : Set (Space 2)}
    (s : Finset ι) (a b : ι → Space 2) (u : Finset κ) (p q : κ → Space 2)
    (hB : B = ⋃ i ∈ s, segment ℝ (a i) (b i)) (hK : frontier K = ⋃ j ∈ u, segment ℝ (p j) (q j))
    (hs : (s : Set ι).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))))
    (hu : (u : Set κ).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))) :
    (∫ θ in 0..π, (∫ t : ℝ, segmentLineHits s a b θ t) -
                     (∫ t : ℝ, segmentLineHits u p q θ t) / 2) =
      2 * ((hmeasure 1).real B - (hmeasure 1).real (frontier K) / 2) := by
  simp_rw [segmentLineHits_offset_integral]
  have hsI := (continuous_finsetSum s (fun i _ => shadow_continuous (a i) (b i))).intervalIntegrable
    (μ := volume) 0 π
  have huI := ((continuous_finsetSum u (fun i _ => shadow_continuous (p i) (q i))).div_const
    2).intervalIntegrable
    (μ := volume) 0 π
  rw [intervalIntegral.integral_sub hsI huI, intervalIntegral.integral_div,
    crofton_finite_segments s a b hs, crofton_finite_segments u p q hu, hB, hK]
  ring

private theorem convexHull_real_triple (x y z : ℝ) :
    convexHull ℝ ({x, y, z} : Set ℝ) = Icc (min x (min y z)) (max x (max y z)) := by
  let V : Set ℝ := {x, y, z}
  have hl : min x (min y z) ∈ V := by
    simp only [V, min_def, mem_insert_iff, mem_singleton_iff]
    split_ifs <;> tauto
  have hr : max x (max y z) ∈ V := by
    simp only [V, max_def, mem_insert_iff, mem_singleton_iff]
    split_ifs <;> tauto
  have hsub : V ⊆ Icc (min x (min y z)) (max x (max y z)) := by
    rintro w (rfl|rfl|rfl)
    all_goals constructor <;> grind
  apply Subset.antisymm (convexHull_min hsub (convex_Icc ..))
  have hseg := (convex_convexHull ℝ V).segment_subset (subset_convexHull ℝ V hl)
    (subset_convexHull ℝ V hr)
  rw [segment_eq_uIcc, uIcc_of_le (hsub hl).2] at hseg
  exact hseg

/-- In each direction the width of the actual filled triangle is half the
sum of the projected lengths of its three edges. This holds even for
collinear or repeated vertices. -/
theorem triangle_projected_width (x y z : Space 2) (θ : ℝ) :
    volume.real (lineOffset θ '' convexHull ℝ ({x, y, z} : Set (Space 2))) =
      (volume.real (lineOffset θ '' segment ℝ x y) +
       volume.real (lineOffset θ '' segment ℝ y z) +
       volume.real (lineOffset θ '' segment ℝ z x)) / 2 := by
  rw [(lineOffset θ).image_convexHull]
  simp only [image_insert_eq, image_singleton, convexHull_real_triple, lineOffset_segment,
    shadow_volume]
  set X := lineOffset θ x
  set Y := lineOffset θ y
  set Z := lineOffset θ z
  rw [Real.volume_real_Icc_of_le ((min_le_left X _).trans (le_max_left X _))]
  grind [abs_eq_max_neg]

/-- Exact Crofton expression for the angular waste of a finite straight
triangle barrier. The first term counts the actual hit pieces. The second is
the length of the offset interval meeting the filled triangle. Opacity gives
a nonnegative integrand in every direction. -/
theorem triangle_segment_excess {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (x y z : Space 2)
    (hd : (s : Set ι).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j)))) :
    (∫ θ in 0..π, (∫ t : ℝ, segmentLineHits s a b θ t) -
      volume.real (lineOffset θ '' convexHull ℝ ({x, y, z} : Set (Space 2)))) =
        2 * (hmeasure 1).real (⋃ i ∈ s, segment ℝ (a i) (b i)) -
          (dist x y + dist y z + dist z x) := by
  simp_rw [segmentLineHits_offset_integral, triangle_projected_width]
  have hxy := shadow_continuous x y
  have hyz := shadow_continuous y z
  have hzx := shadow_continuous z x
  have hsI := (continuous_finsetSum s (fun i _ => shadow_continuous (a i) (b i))).intervalIntegrable
    (μ := volume) 0 π
  let F (p q : Space 2) (θ : ℝ) := volume.real (lineOffset θ '' segment ℝ p q)
  have hsum : IntervalIntegrable (fun θ => F x y θ + F y z θ + F z x θ) volume 0 π :=
    ((hxy.intervalIntegrable ..).add (hyz.intervalIntegrable ..)).add (hzx.intervalIntegrable ..)
  have hdivision : IntervalIntegrable (fun θ => (F x y θ + F y z θ + F z x θ) / 2) volume 0 π :=
    hsum.div_const 2
  have hab : IntervalIntegrable (fun θ => F x y θ + F y z θ) volume 0 π :=
    (hxy.intervalIntegrable ..).add (hyz.intervalIntegrable ..)
  change (∫ θ in 0..π, (∑ i ∈ s, F (a i) (b i) θ) -
    (F x y θ + F y z θ + F z x θ) / 2) = _
  rw [intervalIntegral.integral_sub hsI hdivision, intervalIntegral.integral_div,
    intervalIntegral.integral_add hab (hzx.intervalIntegrable ..),
    intervalIntegral.integral_add (hxy.intervalIntegrable ..) (hyz.intervalIntegrable ..)]
  rw [crofton_segment, crofton_segment, crofton_segment, crofton_finite_segments s a b hd]
  simp only [Measure.real, hmeasure_segment, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  ring

/-- Points of the set lying on one fixed line in the angle-offset chart. -/
def lineSection (θ t : ℝ) (S : Set (Space 2)) : Set (Space 2) :=
  S ∩ {x | lineOffset θ x = t}

private theorem overlap_subsingleton {a b c d : Space 2}
    (h : AEDisjoint (hmeasure 1) (segment ℝ a b) (segment ℝ c d)) :
    (segment ℝ a b ∩ segment ℝ c d).Subsingleton := by
  intro x hx y hy
  have hseg := ((convex_segment a b).inter (convex_segment c d) :
    Convex ℝ (segment ℝ a b ∩ segment ℝ c d)).segment_subset hx hy
  exact edist_eq_zero.mp (by simpa only [hmeasure_segment] using measure_mono_null hseg h)

private theorem segment_section_subsingleton {a b : Space 2} {θ t : ℝ}
    (ht : t ≠ lineOffset θ a) : (lineSection θ t (segment ℝ a b)).Subsingleton := by
  rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩
  change lineOffset θ x = t at hxt
  change lineOffset θ y = t at hyt
  have hne : lineOffset θ a ≠ lineOffset θ b := by
    intro he
    have hm : t ∈ lineOffset θ '' segment ℝ a b := ⟨x, hx, hxt⟩
    rw [lineOffset_segment, ← he, uIcc_self] at hm
    exact ht hm
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨u, _, rfl⟩ := hx
  obtain ⟨v, _, rfl⟩ := hy
  have hpar : u = v := AffineMap.lineMap_injective ℝ hne (by
    have h : (lineOffset θ).toAffineMap (AffineMap.lineMap a b u) =
        (lineOffset θ).toAffineMap (AffineMap.lineMap a b v) := hxt.trans hyt.symm
    rw [(lineOffset θ).toAffineMap.apply_lineMap, (lineOffset θ).toAffineMap.apply_lineMap] at h
    exact h)
  rw [hpar]

/-- At each fixed angle, almost every offset counts distinct intersection
points. Endpoints, pairwise crossings and the offsets of collinear target
lines are harmless. The overlap hypothesis permits intersections at points;
coincident positive-length pieces must first be subdivided or merged. -/
theorem segmentLineHits_ae_eq_ncard {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (hd : (s : Set ι).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j)))) (θ : ℝ) :
    ∀ᵐ t : ℝ, (lineSection θ t (⋃ i ∈ s, segment ℝ (a i) (b i))).Finite ∧
      segmentLineHits s a b θ t =
        ((lineSection θ t (⋃ i ∈ s, segment ℝ (a i) (b i))).ncard : ℝ) := by
  classical
  let L (i : ι) := segment ℝ (a i) (b i)
  have ends : ∀ᵐ t : ℝ, ∀ i ∈ s, t ≠ lineOffset θ (a i) :=
    s.eventually_all.mpr (fun i _ => volume.ae_ne _)
  have crosses : ∀ᵐ t : ℝ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      t ∉ lineOffset θ '' (L i ∩ L j) := by
    refine s.eventually_all.mpr (fun i hi => s.eventually_all.mpr (fun j hj => ?_))
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ hne => (hne hij).elim)
    · have hcount := ((overlap_subsingleton (hd hi hj hij)).image (lineOffset θ)).countable
      have hn := hcount.ae_notMem volume
      filter_upwards [hn] with t ht
      exact fun _ => ht
  filter_upwards [ends, crosses] with t ht hcross
  let J (i : ι) := lineSection θ t (L i)
  have hsing (i : ι) (hi : i ∈ s) : (J i).Subsingleton := segment_section_subsingleton (ht i hi)
  have hfin (i : ι) (hi : i ∈ s) : (J i).Finite := (hsing i hi).finite
  have hdis : (s : Set ι).PairwiseDisjoint J := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hcross i hi j hj hne ⟨x, ⟨hxi.1, hxj.1⟩, hxi.2⟩
  have hU : lineSection θ t (⋃ i ∈ s, segment ℝ (a i) (b i)) = ⋃ i ∈ s, J i := by
    ext x
    simp only [J, L, lineSection, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi, hx⟩, hxt⟩; exact ⟨i, hi, hx, hxt⟩
    · rintro ⟨i, hi, hx, hxt⟩; exact ⟨⟨i, hi, hx⟩, hxt⟩
  rw [hU]
  refine ⟨s.finite_toSet.biUnion hfin,?_⟩
  have hcard : (⋃ i ∈ s, J i).ncard = ∑ i ∈ s, (J i).ncard := by
    have hc := s.finite_toSet.ncard_biUnion hfin hdis
    rw [finsum_mem_coe_finset] at hc
    exact hc
  rw [hcard, Nat.cast_sum]
  unfold segmentLineHits
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hm : t ∈ lineOffset θ '' L i
  · obtain ⟨x, hx, hxt⟩ := hm
    have hJ : J i = {x} := (hsing i hi).eq_singleton_of_mem ⟨hx, hxt⟩
    have hm : t ∈ lineOffset θ '' L i := ⟨x, hx, hxt⟩
    rw [hJ, Set.ncard_singleton, Nat.cast_one, Set.indicator_of_mem hm]
  · have hJ : J i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hm ⟨x, hx.1, hx.2⟩)
    rw [hJ, Set.ncard_empty, Nat.cast_zero, Set.indicator_of_notMem hm]

/-- Cauchy–Crofton with the cardinality of the actual line intersection.
There is no global generic-angle restriction, even for families containing
parallel pieces. -/
theorem crofton_finite_union_ncard {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (hd : (s : Set ι).Pairwise (fun i j =>
      AEDisjoint (hmeasure 1) (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j)))) :
    (∫ θ in 0..π, ∫ t : ℝ,
      ((lineSection θ t (⋃ i ∈ s, segment ℝ (a i) (b i))).ncard : ℝ)) =
        2 * (hmeasure 1).real (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  rw [← crofton_segment_hits s a b hd]
  apply intervalIntegral.integral_congr
  intro θ _
  apply integral_congr_ae
  filter_upwards [segmentLineHits_ae_eq_ncard s a b hd θ] with t ht
  exact ht.2.symm

private abbrev SegmentPair := Space 2 × Space 2

private def piece (A : SegmentPair) : Set (Space 2) := segment ℝ A.1 A.2

private def reduced (s : Finset SegmentPair) : Prop :=
  (s : Set SegmentPair).Pairwise (fun A B => (piece A ∩ piece B).Subsingleton)

/-- Clip a segment against another segment. The two retained parameter
intervals are closed; all boundary points of either original piece survive. -/
private theorem clip_piece (A B : SegmentPair) :
    ∃ T : Finset SegmentPair, reduced T ∧
      (∀ C ∈ T, piece C ⊆ piece B ∧ (piece C ∩ piece A).Subsingleton) ∧
      piece B ⊆ piece A ∪ ⋃ C ∈ T, piece C := by
  classical
  by_cases hold : (piece B ∩ piece A).Subsingleton
  · refine ⟨{B}, by simp [reduced],?_,?_⟩
    · simpa using (show piece B ⊆ piece B ∧ (piece B ∩ piece A).Subsingleton from ⟨Subset.rfl,
      hold⟩)
    · simp
  let f : ℝ →ᵃ[ℝ] Space 2 := AffineMap.lineMap B.1 B.2
  have hB : piece B = f '' Icc 0 1 := segment_eq_image_lineMap ℝ B.1 B.2
  have hinj : Function.Injective f := by
    apply AffineMap.lineMap_injective ℝ
    intro hab
    apply hold
    apply (subsingleton_singleton (a := B.1)).anti
    apply Subset.trans inter_subset_left
    simp [piece, hab]
  let V := Icc (0 : ℝ) 1 ∩ f ⁻¹' piece A
  have hV : IsCompact V := isCompact_Icc.inter_right
    ((segment_compact A.1 A.2).isClosed.preimage AffineMap.lineMap_continuous)
  have hVC : Convex ℝ V := (convex_Icc ..).inter ((convex_segment A.1 A.2).affine_preimage f)
  have hn : V.Nonempty := by
    by_contra he
    apply hold
    rintro x ⟨hx, hxa⟩
    rw [hB] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (he ⟨t, ht, hxa⟩).elim
  obtain ⟨u, hu, hmin⟩ := hV.exists_isMinOn hn (continuous_id.continuousOn : ContinuousOn id V)
  obtain ⟨v, hv, hmax⟩ := hV.exists_isMaxOn hn (continuous_id.continuousOn : ContinuousOn id V)
  have hlow (t : ℝ) (ht : t ∈ V) : u ≤ t := isMinOn_iff.mp hmin t ht
  have hhigh (t : ℝ) (ht : t ∈ V) : t ≤ v := isMaxOn_iff.mp hmax t ht
  have huv := hlow v hv
  have hmid : Icc u v ⊆ V := by
    simpa only [segment_eq_uIcc, uIcc_of_le huv] using hVC.segment_subset hu hv
  let L : SegmentPair := (f 0, f u)
  let R : SegmentPair := (f v, f 1)
  have himg (j k : ℝ) (hjk : j ≤ k) : piece (f j, f k) = f '' Icc j k := by
    rw [← uIcc_of_le hjk, ← segment_eq_uIcc]
    exact (image_segment ℝ f j k).symm
  have hl : piece L = f '' Icc 0 u := himg 0 u hu.1.1
  have hr : piece R = f '' Icc v 1 := himg v 1 hv.1.2
  have hLR : (piece L ∩ piece R).Subsingleton := by
    apply subsingleton_of_subset_singleton (a := f u)
    rintro _ ⟨hx, hy⟩
    rw [hl] at hx
    rw [hr] at hy
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨z, hz, he⟩ := hy
    have hzw := hinj he
    have hwu : w = u := by linarith [hz.1, hw.2]
    simp [hwu]
  have hLA : (piece L ∩ piece A).Subsingleton := by
    apply subsingleton_of_subset_singleton (a := f u)
    rintro _ ⟨hx, ha⟩
    rw [hl] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hwV : w ∈ V := ⟨⟨hw.1, hw.2.trans hu.1.2⟩, ha⟩
    simp [le_antisymm hw.2 (hlow w hwV)]
  have hRA : (piece R ∩ piece A).Subsingleton := by
    apply subsingleton_of_subset_singleton (a := f v)
    rintro _ ⟨hx, ha⟩
    rw [hr] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hwV : w ∈ V := ⟨⟨hv.1.1.trans hw.1, hw.2⟩, ha⟩
    simp [le_antisymm (hhigh w hwV) hw.1]
  refine ⟨{L, R},?_,?_,?_⟩
  · intro X hX Y hY hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl|rfl <;> rcases hY with rfl|rfl <;>
      first | exact (hne rfl).elim | exact hLR | simpa [inter_comm] using hLR
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl|rfl
    · exact ⟨hl.le.trans ((Set.image_mono (Icc_subset_Icc le_rfl hu.1.2)).trans hB.ge), hLA⟩
    · exact ⟨hr.le.trans ((Set.image_mono (Icc_subset_Icc hv.1.1 le_rfl)).trans hB.ge), hRA⟩
  · rw [hB]
    rintro _ ⟨w, hw, rfl⟩
    by_cases hwu : w ≤ u
    · exact Or.inr (mem_iUnion₂.mpr ⟨L, by simp, hl.ge ⟨w, ⟨hw.1, hwu⟩, rfl⟩⟩)
    by_cases hvw : v ≤ w
    · exact Or.inr (mem_iUnion₂.mpr ⟨R, by simp, hr.ge ⟨w, ⟨hvw, hw.2⟩, rfl⟩⟩)
    · exact Or.inl (hmid ⟨le_of_not_ge hwu, le_of_not_ge hvw⟩).2

private theorem reduce_pieces (s : Finset SegmentPair) :
    ∃ u : Finset SegmentPair, reduced u ∧ (⋃ A ∈ s, piece A) = ⋃ A ∈ u, piece A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp [reduced], rfl⟩
  | @insert A s ha ih =>
    obtain ⟨u, hu, he⟩ := ih
    choose T good sub cov using clip_piece A
    let v := u.biUnion T
    have hv (C : SegmentPair) : C ∈ v ↔ ∃ B ∈ u, C ∈ T B := Finset.mem_biUnion
    have hcross (C : SegmentPair) (hC : C ∈ v) : (piece C ∩ piece A).Subsingleton := by
      obtain ⟨B, _, hc⟩ := (hv C).mp hC
      exact (sub B C hc).2
    refine ⟨insert A v,?_,?_⟩
    · intro C hC D hD hne
      simp only [Finset.mem_coe, Finset.mem_insert] at hC hD
      rcases hC with rfl | hCv
      · rcases hD with rfl | hDv
        · exact (hne rfl).elim
        · simpa only [inter_comm] using hcross D hDv
      rcases hD with rfl | hDv
      · exact hcross C hCv
      obtain ⟨P, hP, hCP⟩ := (hv C).mp hCv
      obtain ⟨Q, hQ, hDQ⟩ := (hv D).mp hDv
      by_cases hpq : P = Q
      · subst Q
        exact good P hCP hDQ hne
      · exact (hu hP hQ hpq).anti (inter_subset_inter (sub P C hCP).1 (sub Q D hDQ).1)
    · simp only [Finset.set_biUnion_insert, he]
      ext x
      constructor
      · rintro (hx|hx)
        · exact Or.inl hx
        obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp hx
        rcases cov P hxP with hA|hT
        · exact Or.inl hA
        obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hT
        exact Or.inr (mem_iUnion₂.mpr ⟨C, (hv C).mpr ⟨P, hP, hC⟩, hxC⟩)
      · rintro (hx|hx)
        · exact Or.inl hx
        obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
        obtain ⟨P, hP, hCP⟩ := (hv C).mp hC
        exact Or.inr (mem_iUnion₂.mpr ⟨P, hP, (sub P C hCP).1 hxC⟩)

/-- Cauchy–Crofton for any finite union of closed segments. Coincident or
overlapping inputs need no geometric general-position assumptions. -/
theorem crofton_finite_segments_unrestricted {ι : Type*} (s : Finset ι) (a b : ι → Space 2) :
    (∫ θ in 0..π, ∫ t : ℝ,
      ((lineSection θ t (⋃ i ∈ s, segment ℝ (a i) (b i))).ncard : ℝ)) =
        2 * (hmeasure 1).real (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  classical
  let P (i : ι) : SegmentPair := (a i, b i)
  obtain ⟨u, hu, he⟩ := reduce_pieces (s.image P)
  have hU : (⋃ i ∈ s, segment ℝ (a i) (b i)) = ⋃ Q ∈ u, piece Q := by
    rw [← he]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨P i, ⟨i, hi, rfl⟩, hx⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      exact ⟨i, hi, hx⟩
  rw [hU]
  apply crofton_finite_union_ncard u Prod.fst Prod.snd
  intro i hi j hj hij
  change hmeasure 1 (piece i ∩ piece j) = 0
  rcases (hu hi hj hij).eq_empty_or_singleton with h|⟨x, h⟩
  · simp [h]
  · rw [h, ← segment_same (𝕜 := ℝ) x, hmeasure_segment, edist_self]

/-- A finite segment union admits a finite edge representation whose sum of
endpoint distances is precisely its Hausdorff measure, including when input
segments coincide or overlap. -/
theorem exists_measure_exact_segment_family {ι : Type*} (s : Finset ι) (a b : ι → Space 2) :
    ∃ u : Finset (Space 2 × Space 2),
      (⋃ i ∈ s, segment ℝ (a i) (b i)) = (⋃ q ∈ u, segment ℝ q.1 q.2) ∧
      hmeasure 1 (⋃ i ∈ s, segment ℝ (a i) (b i)) = ∑ q ∈ u, edist q.1 q.2 := by
  classical
  let P (i : ι) : SegmentPair := (a i, b i)
  obtain ⟨u, hu, he⟩ := reduce_pieces (s.image P)
  have hU : (⋃ i ∈ s, segment ℝ (a i) (b i)) = ⋃ q ∈ u, piece q := by
    rw [← he]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨P i, ⟨i, hi, rfl⟩, hx⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      exact ⟨i, hi, hx⟩
  have hdis : (u : Set SegmentPair).Pairwise (fun i j => AEDisjoint (hmeasure 1) (piece i)
    (piece j)) := by
    intro i hi j hj hij
    change hmeasure 1 (piece i ∩ piece j) = 0
    rcases (hu hi hj hij).eq_empty_or_singleton with h|⟨x, h⟩
    · simp [h]
    · rw [h, ← segment_same (𝕜 := ℝ) x, hmeasure_segment, edist_self]
  refine ⟨u, hU,?_⟩
  rw [hU, measure_biUnion_finset₀ hdis
    (fun q _ => (segment_compact q.1 q.2).isClosed.measurableSet.nullMeasurableSet)]
  exact Finset.sum_congr rfl (fun q _ => hmeasure_segment q.1 q.2)

end OpaqueSets
