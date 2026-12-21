/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.DiscreteHit
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds
import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge2

/-!
# Packed thresholds and peak windows

The reconstructed height at a particle differs from the discrete crossing
threshold by two lattice height units. The envelope then controls the
position and label of every particle with a bounded crossing threshold.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

/-- The lattice site at the given label in the packed configuration. -/
noncomputable def packedHitSite {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (d : Fin (packedSites h ε).card) : ℤ :=
  (configOfSites (packedSites h ε)).val d

/-- The rescaled time at which the discrete walk reads the given packed label. -/
noncomputable def packedHitTime {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (d : Fin (packedSites h ε).card) : ℝ :=
  ε.val * d.val

/-- The rescaled crossing height associated with the packed lattice site. -/
noncomputable def packedHitThreshold {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (d : Fin (packedSites h ε).card) : ℝ :=
  Real.sqrt ε.val * ((packedInitialHeight h ε (packedHitSite h ε d) + 2 : ℤ) : ℝ)

/-- The time of a limiting wedge observation measured from the first site. -/
def packedTargetTime {k : ℕ} (h : PackedWedge k) (i : Fin (k + 1)) : ℝ :=
  h.time i - h.time 0

theorem packedHit_mesh_tendsto_zero :
    Tendsto (fun ε : Positive => ε.val) positiveAtZero (𝓝 (0 : ℝ)) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

theorem packedHit_sqrt_mesh_tendsto_zero :
    Tendsto (fun ε : Positive => Real.sqrt ε.val) positiveAtZero (𝓝 (0 : ℝ)) := by
  have hh : Tendsto (fun ε : Positive => Real.sqrt ε.val) positiveAtZero (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp packedHit_mesh_tendsto_zero
  rwa [Real.sqrt_zero] at hh

theorem packedHit_site_label {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (d : Fin (packedSites h ε).card) :
    packedInitialHeight h ε (packedHitSite h ε d) + 2 =
      packedAnchor h ε - packedHitSite h ε d - 2 * (d.val : ℤ) := by
  classical
  let s := packedSites h ε
  let y := configOfSites s
  have hd : y.val d ∈ s := configOfSites_mem s d
  have hleft := ((mem_packedSites h ε _).mp hd).1.1
  have hf : (Finset.univ.filter fun i => d < i).image y.val =
      s.filter fun b => b < y.val d := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨configOfSites_mem s i, y.property hi⟩
    · rintro ⟨hb, hbd⟩
      have hr : b ∈ Set.range y.val := by rwa [range_configOfSites]
      obtain ⟨i, rfl⟩ := hr
      exact ⟨i, lt_of_not_ge (fun hle => (not_le_of_gt hbd) (y.property.antitone hle)), rfl⟩
  have hc : ((s.filter fun b => b < y.val d).card : ℤ) =
      (s.card : ℤ) - 1 - d.val := by
    rw [← hf, Finset.card_image_of_injective _ y.property.injective]
    have he : (Finset.univ.filter fun i => d < i) = Finset.Ioi d := by
      ext i
      simp
    rw [he, Fin.card_Ioi]
    change ((s.card - 1 - d.val : ℕ) : ℤ) = (s.card : ℤ) - 1 - d.val
    have hdlt : d.val < s.card := d.isLt
    omega
  have hA := packed_right_intercept_eq h ε
  have hAc : packedHeightOffset h ε + 2 * ((packedSites h ε).card : ℤ) =
      packedAnchor h ε := by
    unfold packedAnchor
    exact_mod_cast hA
  change packedInitialHeight h ε (y.val d) + 2 = packedAnchor h ε - y.val d - 2 * _
  rw [packedInitialHeight_eq_count h ε _ hleft, hc]
  change packedHeightOffset h ε + 2 * (s.card : ℤ) = packedAnchor h ε at hAc
  omega

theorem packedHit_crossing_iff {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℝ) (w : Fin (packedSites h ε).card → ℕ) (d : Fin (packedSites h ε).card) :
    packedHitSite h ε d < discreteWalkPosition w (packedStart h ε z) d.val ↔
      Real.sqrt ε.val * ((⌊z / Real.sqrt ε.val⌋ : ℤ) - geometricWalk w d.val) <
        packedHitThreshold h ε d := by
  rw [← packed_reflectedWalk_eq h ε z w d, packedHitThreshold, packedHit_site_label]
  rw [mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 ε.property), Int.cast_lt]
  omega

theorem packedHit_scaled_peak_error {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (i : Fin (k + 1)) :
    |ε.val * (latticePeak h ε i : ℝ) + 2 * packedTargetTime h i| ≤ ε.val := by
  obtain ⟨hl, hu⟩ := latticePeak_bounds h ε i
  have he := ε.property
  have hlo := (le_div_iff₀ he).mp hl
  have hhi := (div_lt_iff₀ he).mp hu
  rw [abs_le]
  unfold packedTargetTime
  constructor <;> linarith

theorem packedHit_scaled_height_bounds {k : ℕ} (h : PackedWedge k)
    (ε : Positive) (i : Fin (k + 1)) :
    h.height i - 2 * Real.sqrt ε.val < Real.sqrt ε.val * (latticePeakHeight h ε i : ℝ) ∧
      Real.sqrt ε.val * (latticePeakHeight h ε i : ℝ) ≤ h.height i := by
  obtain ⟨hl, hu⟩ := latticePeakHeight_bounds h ε i
  have he := Real.sqrt_pos.2 ε.property
  have hlo := (le_div_iff₀ he).mp hl
  have hhi := (div_lt_iff₀ he).mp hu
  constructor <;> linarith

theorem packedHit_threshold_eq_cone {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (d : Fin (packedSites h ε).card) :
    ∃ i : Fin (k + 1), packedHitThreshold h ε d =
      Real.sqrt ε.val * ((latticePeakHeight h ε i : ℝ) -
        |(packedHitSite h ε d : ℝ) - latticePeak h ε i| + 2) := by
  obtain ⟨i, hi⟩ := packedInitialHeight_exists_cone h ε (packedHitSite h ε d)
  refine ⟨i, ?_⟩
  rw [packedHitThreshold, hi]
  push_cast
  rfl

private noncomputable def packedHeightBound {k : ℕ} (h : PackedWedge k) : ℝ :=
  ∑ i, |h.height i|

private theorem abs_height_le_packedHeightBound {k : ℕ} (h : PackedWedge k) (i : Fin (k + 1)) :
    |h.height i| ≤ packedHeightBound h :=
  Finset.single_le_sum (f := fun j => |h.height j|) (fun j _ => abs_nonneg (h.height j))
    (Finset.mem_univ i)

private theorem packed_anchor_abs_le {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    |Real.sqrt ε.val * (packedAnchor h ε : ℝ)| ≤ packedHeightBound h + 2 * Real.sqrt ε.val := by
  obtain ⟨hl, hu⟩ := packed_right_intercept_sqrt_bounds h ε
  rw [packed_right_intercept_eq] at hl hu
  rw [abs_le]
  have hi := (abs_le.mp (abs_height_le_packedHeightBound h 0)).1
  have hs := Real.sqrt_nonneg ε.val
  change _ ≤ Real.sqrt ε.val * (packedAnchor h ε : ℝ) at hl
  change Real.sqrt ε.val * (packedAnchor h ε : ℝ) ≤ packedHeightBound h at hu
  constructor <;> linarith

private theorem packed_time_site_error {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (d : Fin (packedSites h ε).card) (i : Fin (k + 1)) :
    2 * |packedHitTime h ε d - packedTargetTime h i| ≤
      ε.val + Real.sqrt ε.val *
        (Real.sqrt ε.val * |(packedHitSite h ε d : ℝ) - latticePeak h ε i| +
          |Real.sqrt ε.val * (packedAnchor h ε : ℝ)| + |packedHitThreshold h ε d|) := by
  have hh := packedHit_site_label h ε d
  have hc : ((packedInitialHeight h ε (packedHitSite h ε d) + 2 : ℤ) : ℝ) =
      (packedAnchor h ε : ℝ) - packedHitSite h ε d - 2 * (d.val : ℝ) := by
    exact_mod_cast hh
  have he : 2 * (packedHitTime h ε d - packedTargetTime h i) =
      -(ε.val * (latticePeak h ε i : ℝ) + 2 * packedTargetTime h i) +
        Real.sqrt ε.val * (-(Real.sqrt ε.val *
          ((packedHitSite h ε d : ℝ) - latticePeak h ε i)) +
            Real.sqrt ε.val * (packedAnchor h ε : ℝ) - packedHitThreshold h ε d) := by
    rw [packedHitThreshold, hc, packedHitTime]
    linear_combination -(2 * (d.val : ℝ) + (latticePeak h ε i : ℝ)) *
      Real.sq_sqrt ε.property.le
  have hs := Real.sqrt_nonneg ε.val
  calc
    _ = |2 * (packedHitTime h ε d - packedTargetTime h i)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      rw [he]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_neg]
        exact packedHit_scaled_peak_error h ε i
      · rw [abs_mul, abs_of_nonneg hs]
        apply mul_le_mul_of_nonneg_left _ hs
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans ?_) le_rfl)
        rw [abs_neg, abs_mul, abs_of_nonneg hs]

/-- Every particle with a bounded-below threshold lies near a peak in label
time, with the corresponding peak height as an upper bound up to rounding. -/
theorem packedHit_eventually_in_peak_windows {k : ℕ} (h : PackedWedge k) {δ : ℝ}
    (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ ε in positiveAtZero, ∀ d : Fin (packedSites h ε).card,
      -M ≤ packedHitThreshold h ε d →
      ∃ i : Fin (k + 1), |packedHitTime h ε d - packedTargetTime h i| < δ ∧
        packedHitThreshold h ε d ≤ h.height i + 2 * Real.sqrt ε.val := by
  let B := packedHeightBound h
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C := 3 * B + 2 * M + 6
  have hC : 0 < C := by dsimp [C]; linarith
  filter_upwards [packedHit_mesh_tendsto_zero.eventually_lt_const hδ,
    packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const (div_pos hδ hC)] with ε hε hs hsmall
  intro d hd
  obtain ⟨i, hi⟩ := packedHit_threshold_eq_cone h ε d
  have hs0 := Real.sqrt_nonneg ε.val
  have hheight := (packedHit_scaled_height_bounds h ε i).2
  have habs := abs_height_le_packedHeightBound h i
  have hdis : Real.sqrt ε.val * |(packedHitSite h ε d : ℝ) - latticePeak h ε i| ≤ B + M + 2 := by
    linarith only [hi, hd, hheight, le_abs_self (h.height i), habs, hs]
  have htop : packedHitThreshold h ε d ≤ h.height i + 2 * Real.sqrt ε.val := by
    linarith only [hi, hheight, mul_nonneg hs0 (abs_nonneg
      ((packedHitSite h ε d : ℝ) - latticePeak h ε i))]
  have habove : |packedHitThreshold h ε d| ≤ B + M + 2 := by
    rw [abs_le]
    constructor <;> linarith only [hd, htop, le_abs_self (h.height i), habs, hB, hM, hs]
  have hanchor : |Real.sqrt ε.val * (packedAnchor h ε : ℝ)| ≤ B + 2 := by
    linarith only [packed_anchor_abs_le h ε, hs]
  have hb : Real.sqrt ε.val * |(packedHitSite h ε d : ℝ) - latticePeak h ε i| +
      |Real.sqrt ε.val * (packedAnchor h ε : ℝ)| + |packedHitThreshold h ε d| ≤ C := by
    dsimp [C]
    linarith
  have hproduct := (lt_div_iff₀ hC).mp hsmall
  have herr := (packed_time_site_error h ε d i).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hs0))
  exact ⟨i, by linarith, htop⟩

private theorem packed_peak_scaled_limit {k : ℕ} (h : PackedWedge k) (i : Fin (k + 1)) :
    Tendsto (fun ε : Positive => ε.val * (latticePeak h ε i : ℝ)) positiveAtZero
      (𝓝 (-2 * packedTargetTime h i)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [packedHit_mesh_tendsto_zero.eventually_lt_const hδ] with ε hε
  rw [Real.dist_eq]
  have hb := packedHit_scaled_peak_error h ε i
  convert hb.trans_lt hε using 2
  ring

private theorem packed_peak_eventually_separated {k : ℕ} (h : PackedWedge k)
    (i j : Fin (k + 1)) (hij : i ≠ j) (M : ℝ) :
    ∀ᶠ ε in positiveAtZero,
      M < Real.sqrt ε.val * |((latticePeak h ε i - 1 : ℤ) : ℝ) - latticePeak h ε j| := by
  let a := |-2 * packedTargetTime h i - (-2 * packedTargetTime h j)|
  have ha : 0 < a := by
    dsimp [a, packedTargetTime]
    apply abs_pos.mpr
    intro he
    exact hij (h.time_strictMono.injective (by linarith))
  have hl := (((packed_peak_scaled_limit h i).sub packedHit_mesh_tendsto_zero).sub
    (packed_peak_scaled_limit h j)).abs
  simp only [sub_zero] at hl
  have hm := (packedHit_sqrt_mesh_tendsto_zero.mul_const M)
  simp only [zero_mul] at hm
  filter_upwards [hl.eventually_const_lt (half_lt_self ha),
    hm.eventually_lt_const (half_pos ha)] with ε hε hsmall
  have he : |ε.val * (latticePeak h ε i : ℝ) - ε.val -
      ε.val * (latticePeak h ε j : ℝ)| =
        ε.val * |((latticePeak h ε i - 1 : ℤ) : ℝ) - latticePeak h ε j| := by
    push_cast
    calc
      _ = |ε.val * ((latticePeak h ε i : ℝ) - 1 - latticePeak h ε j)| :=
        congrArg abs (by ring)
      _ = _ := by rw [abs_mul, abs_of_nonneg ε.property.le]
  rw [he] at hε
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg ε.val)
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt ε.property.le]
  exact hsmall.trans hε

private theorem packed_peak_left_height {k : ℕ} (h : PackedWedge k) :
    ∀ᶠ ε in positiveAtZero, ∀ i : Fin (k + 1),
      packedInitialHeight h ε (latticePeak h ε i - 1) = latticePeakHeight h ε i - 1 := by
  classical
  have hsep : ∀ᶠ ε in positiveAtZero, ∀ i j : Fin (k + 1), i ≠ j →
      2 * packedHeightBound h + 3 <
        Real.sqrt ε.val * |((latticePeak h ε i - 1 : ℤ) : ℝ) - latticePeak h ε j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    · exact (packed_peak_eventually_separated h i j hij _).mono fun _ hh _ => hh
  filter_upwards [hsep, packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)] with ε hsep hs
  intro i
  let x := latticePeak h ε i - 1
  have hx : |x - latticePeak h ε i| = 1 := by
    rw [show x - latticePeak h ε i = -1 by dsimp [x]; ring]
    norm_num
  have hlo := packed_cone_le_initialHeight h ε x i
  rw [hx] at hlo
  apply le_antisymm _ hlo
  obtain ⟨j, hj⟩ := packedInitialHeight_exists_cone h ε x
  by_cases hij : i = j
  · subst j
    rw [hj, hx]
  · have hcast : ((latticePeakHeight h ε i : ℝ) - 1) ≤
        (latticePeakHeight h ε j : ℝ) - |(x : ℝ) - latticePeak h ε j| := by
      rw [hj] at hlo
      exact_mod_cast hlo
    have hu := mul_le_mul_of_nonneg_left hcast (Real.sqrt_nonneg ε.val)
    have hhi := (packedHit_scaled_height_bounds h ε i).1
    have hhj := (packedHit_scaled_height_bounds h ε j).2
    have hb := (abs_le.mp (abs_height_le_packedHeightBound h i)).1
    have hc := (abs_le.mp (abs_height_le_packedHeightBound h j)).2
    linarith only [hu, hhi, hhj, hb, hc, hsep i j hij, hs]

private theorem packed_peak_left_mem {k : ℕ} (h : PackedWedge k) :
    ∀ᶠ ε in positiveAtZero, ∀ i : Fin (k + 1),
      latticePeak h ε i - 1 ∈ packedSites h ε := by
  filter_upwards [packed_peak_left_height h] with ε hε
  intro i
  apply (mem_packedSites h ε _).mpr
  have hleft := packedLeft_lt_last h ε
  have hp := latticePeak_last_le h ε i
  have hzero := latticePeak_nonpos h ε i
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hpeak := packed_cone_le_initialHeight h ε (latticePeak h ε i) i
  simp only [sub_self, abs_zero, sub_zero] at hpeak
  rw [hε i, sub_add_cancel]
  omega

/-- Label of the ascending edge directly before the rounded peak. The
default value is used only at meshes for which this edge is absent. -/
noncomputable def packedPeakIndex {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (i : Fin (k + 1)) : ℕ := by
  classical
  exact if hpos : ∃ d : Fin (packedSites h ε).card,
      packedHitSite h ε d = latticePeak h ε i - 1 then hpos.choose.val else 0

theorem packedPeakIndex_eventually_spec {k : ℕ} (h : PackedWedge k) :
    ∀ᶠ ε in positiveAtZero, ∀ i : Fin (k + 1), ∃ d : Fin (packedSites h ε).card,
      packedPeakIndex h ε i = d.val ∧ packedHitSite h ε d = latticePeak h ε i - 1 ∧
        packedHitThreshold h ε d =
          Real.sqrt ε.val * ((latticePeakHeight h ε i : ℝ) + 1) := by
  classical
  filter_upwards [packed_peak_left_mem h, packed_peak_left_height h] with ε hmem hheight
  intro i
  have hp : ∃ d : Fin (packedSites h ε).card,
      packedHitSite h ε d = latticePeak h ε i - 1 := by
    change latticePeak h ε i - 1 ∈ Set.range (configOfSites (packedSites h ε)).val
    rw [range_configOfSites]
    exact hmem i
  refine ⟨hp.choose, ?_, hp.choose_spec, ?_⟩
  · rw [packedPeakIndex, dite_eq_left hp]
  · rw [packedHitThreshold, hp.choose_spec, hheight]
    push_cast
    ring

theorem tendsto_packedPeakIndex {k : ℕ} (h : PackedWedge k) (i : Fin (k + 1)) :
    Tendsto (fun ε => ε.val * (packedPeakIndex h ε i : ℝ)) positiveAtZero
      (𝓝 (packedTargetTime h i)) := by
  let B := packedHeightBound h
  have hB := abs_height_le_packedHeightBound h i
  have hδ₁ := packedHit_mesh_tendsto_zero
  have hδ₂ := packedHit_sqrt_mesh_tendsto_zero
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hc : 0 < 2 * B + 5 := by dsimp [B] at hB ⊢; linarith [abs_nonneg (h.height i)]
  filter_upwards [packedPeakIndex_eventually_spec h, hδ₁.eventually_lt_const hδ,
    hδ₂.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hδ₂.eventually_lt_const (div_pos hδ hc)] with ε hspec hε hs hsmall
  obtain ⟨d, hi, hsite, hth⟩ := hspec i
  rw [hi]
  change dist (packedHitTime h ε d) (packedTargetTime h i) < δ
  rw [Real.dist_eq]
  have hr := packed_time_site_error h ε d i
  rw [hsite] at hr
  push_cast at hr
  rw [show (latticePeak h ε i : ℝ) - 1 - latticePeak h ε i = -1 by ring] at hr
  simp only [abs_neg, abs_one, mul_one] at hr
  have hbottom := (packedHit_scaled_height_bounds h ε i).1
  have htop := (packedHit_scaled_height_bounds h ε i).2
  have habs : |packedHitThreshold h ε d| ≤ B + Real.sqrt ε.val := by
    rw [abs_le]
    have hb := abs_le.mp hB
    constructor <;> linarith only [hth, hbottom, htop, hb.1, hb.2]
  have hsum : Real.sqrt ε.val + |Real.sqrt ε.val * (packedAnchor h ε : ℝ)| +
      |packedHitThreshold h ε d| ≤ 2 * B + 5 := by
    linarith only [hs, packed_anchor_abs_le h ε, habs]
  have hprod := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg ε.val)
  have hbound := (lt_div_iff₀ hc).mp hsmall
  linarith only [hr, hprod, hbound, hε]

end KPZDirectedLandscape.KPZFixedPoint
