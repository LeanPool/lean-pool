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
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Comparing first crossings of separated peak windows

The discrete and continuum hit indices are compared in order, and a
discrete hit outside the time support has zero reward.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

/-- The earliest wedge site where the input height is at or below the boundary, if any. -/
noncomputable def targetHitIndex {k : ℕ} (h : PackedWedge k) (v : Fin (k + 1) → ℝ) :
    Option (Fin (k + 1)) := by
  classical
  exact ((Finset.univ.filter fun i => v i ≤ h.height i).sort (· ≤ ·)).head?

/-- Evaluate the reward at the first crossing, with zero reward when there is no crossing. -/
noncomputable def targetHitReward {k : ℕ} (h : PackedWedge k) (F : ℝ × ℝ → ℝ)
    (v : Fin (k + 1) → ℝ) : ℝ :=
  ((targetHitIndex h v).map fun i => F (packedTargetTime h i, v i)).getD 0

theorem rootLeftFirstHit_eq_target {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (w : (packedReflectionWedge h (h.time 0)).sites → ℝ) :
    rootLeftFirstHit (packedReflectionWedge h (h.time 0)) z w =
      (targetHitIndex h (fun i => z + gridBrownian (packedReflectionWedge h (h.time 0)).sites
        w (packedReflectedLabel h i))).map (fun i => (packedTargetTime h i,
          z + gridBrownian (packedReflectionWedge h (h.time 0)).sites w (packedReflectedLabel h i)))
            := by
  classical
  let g := packedReflectionWedge h (h.time 0)
  let e := packedReflectedLabel h
  let X (i : g.sites) := z + gridBrownian g.sites w i
  let s := Finset.univ.filter fun i => X (e i) ≤ h.height i
  let u := Finset.univ.filter fun j : g.sites => j.val ≤ 0 ∧ X j ≤ g.height j
  have hm (i : Fin (k + 1)) : e i ∈ u ↔ i ∈ s := by
    have hnonpos : (e i).val ≤ 0 :=
      sub_nonpos.mpr (h.time_strictMono.monotone (Fin.zero_le i))
    have hh : g.height (e i) = h.height i := packedReflectedLabel_height h i
    simp only [u, s, Finset.mem_filter, Finset.mem_univ, true_and, hnonpos, hh]
  have ho (i j : Fin (k + 1)) : (e j).val ≤ (e i).val ↔ i ≤ j := by
    change h.time 0 - h.time j ≤ h.time 0 - h.time i ↔ i ≤ j
    rw [sub_le_sub_iff_left, h.time_strictMono.le_iff_le]
  have he : (u.sort (· ≥ ·)).head? = ((s.sort (· ≤ ·)).head?).map e := by
    cases hs : (s.sort (· ≤ ·)).head? with
    | none =>
      rw [Option.map_none]
      apply (packed_sort_head_eq_none (ι := g.sitesᵒᵈ) u).mpr
      have hs' := (packed_sort_head_eq_none s).mp hs
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨i, rfl⟩ := e.surjective j
      simpa only [hs', Finset.notMem_empty] using (hm i).mp hj
    | some i =>
      rw [Option.map_some]
      apply (packed_sort_head_eq_some (ι := g.sitesᵒᵈ) u (e i)).mpr
      obtain ⟨hi, hmin⟩ := (packed_sort_head_eq_some s i).mp hs
      refine ⟨(hm i).mpr hi, ?_⟩
      intro j hj
      obtain ⟨l, rfl⟩ := e.surjective j
      exact (ho i l).mpr (hmin l ((hm l).mp hj))
  change ((u.sort (· ≥ ·)).head?).map (fun j => (-j.val, X j)) =
    ((s.sort (· ≤ ·)).head?).map (fun i => (packedTargetTime h i, X (e i)))
  rw [he, Option.map_map]
  apply congrArg (fun f => ((s.sort (· ≤ ·)).head?).map f)
  funext i
  have hh : -(e i).val = packedTargetTime h i := by
    change -(h.time 0 - h.time i) = h.time i - h.time 0
    ring
  exact Prod.ext hh rfl

/-- The walk height after rounding its initial height to the lattice and rescaling its steps. -/
noncomputable def packedRoundedHeight (ε : Positive) (z : ℝ) (w : ℕ → ℕ) (d : ℕ) : ℝ :=
  Real.sqrt ε.val * ((⌊z / Real.sqrt ε.val⌋ : ℤ) - geometricPrefix d w)

theorem packedRoundedHeight_error (ε : Positive) (z : ℝ) (w : ℕ → ℕ) (d : ℕ) :
    |packedRoundedHeight ε z w d - (z - Real.sqrt ε.val * geometricPrefix d w)| ≤
      Real.sqrt ε.val := by
  have hs := Real.sqrt_pos.2 ε.property
  have hl := (le_div_iff₀ hs).mp (Int.floor_le (z / Real.sqrt ε.val))
  have hu := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z / Real.sqrt ε.val))
  rw [abs_le]
  unfold packedRoundedHeight
  constructor <;> linarith

/-- Indices at which the walk crosses the packed boundary within the cutoff time. -/
noncomputable def packedCutoffHitIndices {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℝ) (w : ℕ → ℕ) (T : ℝ) : Finset (Fin (packedSites h ε).card) := by
  classical
  exact Finset.univ.filter fun d => packedHitTime h ε d ≤ T ∧
    packedRoundedHeight ε z w d.val < packedHitThreshold h ε d

theorem packedFirstHit_eq_cutoff_reward {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℝ) (w : ℕ → ℕ) (T : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ∀ t y, T < t → F (t, y) = 0) :
    ((packedFirstHit h ε z (fun i => w i.val)).map F).getD 0 =
      ((((packedCutoffHitIndices h ε z w T).sort (· ≤ ·)).head?).map
        (fun d => F (packedHitTime h ε d, packedRoundedHeight ε z w d.val))).getD 0 := by
  classical
  let s := Finset.univ.filter fun d : Fin (packedSites h ε).card =>
    packedHitSite h ε d < discreteWalkPosition (fun i : Fin (packedSites h ε).card => w i.val)
      (packedStart h ε z) d.val
  let u := packedCutoffHitIndices h ε z w T
  have he (d : Fin (packedSites h ε).card) :
      geometricWalk (fun i : Fin (packedSites h ε).card => w i.val) d.val = geometricPrefix d.val w
        := by
    simpa [geometricPrefix] using geometricWalk_clip_eq_hitPrefix 0 w d.isLt.le
  have hm (d : Fin (packedSites h ε).card) : d ∈ u ↔ packedHitTime h ε d ≤ T ∧ d ∈ s := by
    have hh : d ∈ u ↔ packedHitTime h ε d ≤ T ∧
        packedRoundedHeight ε z w d.val < packedHitThreshold h ε d := by
      simp [u, packedCutoffHitIndices]
    rw [hh]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, packedHit_crossing_iff,
      packedRoundedHeight, he]
  change ((((s.sort (· ≤ ·)).head?).map
    (fun d => (packedHitTime h ε d, Real.sqrt ε.val *
      ((packedAnchor h ε - discreteWalkPosition (fun i : Fin (packedSites h ε).card => w i.val)
        (packedStart h ε z) d.val -
        2 * (d.val : ℤ) : ℤ) : ℝ)))).map F).getD 0 = _
  simp_rw [packed_reflectedWalk_eq, he]
  change ((((s.sort (· ≤ ·)).head?).map (fun d => (packedHitTime h ε d,
    packedRoundedHeight ε z w d.val))).map F).getD 0 = _
  cases hs : (s.sort (· ≤ ·)).head? with
  | none =>
    rw [packed_sort_head_eq_none] at hs
    have hu : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd =>
      Finset.notMem_empty d (hs ▸ ((hm d).mp hd).2)
    change _ = ((((u.sort (· ≤ ·)).head?).map _)).getD 0
    rw [(packed_sort_head_eq_none u).mpr hu]
    rfl
  | some d =>
    obtain ⟨hd, hmin⟩ := (packed_sort_head_eq_some s d).mp hs
    by_cases hT : packedHitTime h ε d ≤ T
    · have hhead : (u.sort (· ≤ ·)).head? = some d :=
        (packed_sort_head_eq_some u d).mpr
          ⟨(hm d).mpr ⟨hT, hd⟩, fun j hj => hmin j ((hm j).mp hj).2⟩
      change _ = ((((u.sort (· ≤ ·)).head?).map _)).getD 0
      rw [hhead]
      rfl
    · have hu : u = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hle : (d.val : ℝ) ≤ j.val := by exact_mod_cast hmin j ((hm j).mp hj).2
        have ht := mul_le_mul_of_nonneg_left hle ε.property.le
        exact hT (ht.trans ((hm j).mp hj).1)
      change F (packedHitTime h ε d, packedRoundedHeight ε z w d.val) =
        ((((u.sort (· ≤ ·)).head?).map _)).getD 0
      rw [(packed_sort_head_eq_none u).mpr hu]
      exact hF _ _ (lt_of_not_ge hT)

theorem first_crossing_compare {n m : ℕ} (s : Finset (Fin n)) (u : Finset (Fin m))
    (t X : Fin n → ℝ) (τ Y : Fin m → ℝ) (ht : Monotone t) {δ η : ℝ}
    (hsep : ∀ i j, i < j → 2 * δ < τ j - τ i)
    (hfor : ∀ d ∈ s, ∃ i ∈ u, |t d - τ i| < δ ∧ |X d - Y i| < η)
    (hback : ∀ i ∈ u, ∃ d ∈ s, |t d - τ i| < δ) :
    ((s.sort (· ≤ ·)).head? = none ∧ (u.sort (· ≤ ·)).head? = none) ∨
      ∃ d i, (s.sort (· ≤ ·)).head? = some d ∧ (u.sort (· ≤ ·)).head? = some i ∧
        |t d - τ i| < δ ∧ |X d - Y i| < η := by
  cases hs : (s.sort (· ≤ ·)).head? with
  | none =>
    refine Or.inl ⟨rfl, (packed_sort_head_eq_none u).mpr ?_⟩
    rw [packed_sort_head_eq_none] at hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨d, hd, _⟩ := hback i hi
    exact Finset.notMem_empty d (hs ▸ hd)
  | some d =>
    obtain ⟨hd, hmin⟩ := (packed_sort_head_eq_some s d).mp hs
    obtain ⟨i, hi, hnear, hn⟩ := hfor d hd
    refine Or.inr ⟨d, i, rfl, (packed_sort_head_eq_some u i).mpr ⟨hi, ?_⟩, hnear, hn⟩
    intro j hj
    by_contra! hji
    obtain ⟨d', hd', hnear'⟩ := hback j hj
    have hle := ht (hmin d' hd')
    linarith only [(abs_lt.mp hnear).1, (abs_lt.mp hnear').2, hle, hsep j i hji]

theorem packed_target_windows_separated {k : ℕ} (h : PackedWedge k) {R : ℝ} (hR : 0 < R) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ R ∧
      ∀ i j : Fin (k + 1), i < j → 2 * δ₀ < packedTargetTime h j - packedTargetTime h i := by
  classical
  let f (ij : Fin (k + 1) × Fin (k + 1)) :=
    if ij.1 < ij.2 then packedTargetTime h ij.2 - packedTargetTime h ij.1 else 1
  obtain ⟨ij, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hc : 0 < f ij := by
    unfold f
    split_ifs with hij
    · exact sub_pos.mpr (sub_lt_sub_right (h.time_strictMono hij) _)
    · exact zero_lt_one
  refine ⟨min R (f ij / 4), lt_min hR (by positivity), min_le_left .., ?_⟩
  intro i j hij
  have hf := hmin (i, j) (Finset.mem_univ _)
  simp only [f, hij, ite_true] at hf
  linarith only [hf, min_le_right R (f ij / 4), hc]

theorem packed_cutoffReward_close {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℝ) (w : ℕ → ℕ) (T : ℝ) (v : Fin (k + 1) → ℝ)
    (F : ℝ × ℝ → ℝ) {δ η α : ℝ} (hα : 0 < α)
    (hF : ∀ t y, T < t → F (t, y) = 0)
    (hmod : ∀ t t' y y', |t - t'| < δ → |y - y'| < η → |F (t, y) - F (t', y')| < α)
    (hsep : ∀ i j, i < j → 2 * δ < packedTargetTime h j - packedTargetTime h i)
    (hgap : ∀ i, 3 * η < |v i - h.height i|)
    (hsmall : 2 * Real.sqrt ε.val ≤ η)
    (hnear : ∀ d ∈ packedCutoffHitIndices h ε z w T, ∃ i,
      |packedHitTime h ε d - packedTargetTime h i| < δ ∧
        packedHitThreshold h ε d ≤ h.height i + 2 * Real.sqrt ε.val)
    (hwalk : ∀ d i, |packedHitTime h ε d - packedTargetTime h i| < δ →
      |packedRoundedHeight ε z w d.val - v i| < η)
    (hpeak : ∀ i, ∃ d : Fin (packedSites h ε).card,
      packedHitTime h ε d ≤ T ∧ |packedHitTime h ε d - packedTargetTime h i| < δ ∧
        h.height i - η ≤ packedHitThreshold h ε d) :
    |((packedFirstHit h ε z (fun i => w i.val)).map F).getD 0 - targetHitReward h F v| < α := by
  classical
  rw [packedFirstHit_eq_cutoff_reward h ε z w T F hF]
  let s := packedCutoffHitIndices h ε z w T
  let u := Finset.univ.filter fun i => v i ≤ h.height i
  have ht : Monotone (packedHitTime h ε) := fun _ _ hle =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) ε.property.le
  have hc (d : Fin (packedSites h ε).card) : d ∈ s ↔
      packedHitTime h ε d ≤ T ∧ packedRoundedHeight ε z w d.val < packedHitThreshold h ε d := by
    simp [s, packedCutoffHitIndices]
  have hfor : ∀ d ∈ s, ∃ i ∈ u, |packedHitTime h ε d - packedTargetTime h i| < δ ∧
      |packedRoundedHeight ε z w d.val - v i| < η := by
    intro d hd
    obtain ⟨i, hi, hth⟩ := hnear d hd
    have hh := hwalk d i hi
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi, hh⟩
    by_contra! hbad
    have hgap' := hgap i
    rw [abs_of_pos (sub_pos.mpr hbad)] at hgap'
    have hη : 0 ≤ η := (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε.val)).trans hsmall
    linarith only [hgap', (abs_lt.mp hh).1, ((hc d).mp hd).2, hth, hsmall, hη]
  have hback : ∀ i ∈ u, ∃ d ∈ s, |packedHitTime h ε d - packedTargetTime h i| < δ := by
    intro i hi
    have hhi := (Finset.mem_filter.mp hi).2
    obtain ⟨d, hdT, hdnear, hdheight⟩ := hpeak i
    have hgap' := hgap i
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hgap'
    have hη : 0 ≤ η := (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε.val)).trans hsmall
    refine ⟨d, (hc d).mpr ⟨hdT, ?_⟩, hdnear⟩
    linarith only [hgap', (abs_lt.mp (hwalk d i hdnear)).2, hdheight, hη]
  change |((((s.sort (· ≤ ·)).head?).map _).getD 0) -
    ((((u.sort (· ≤ ·)).head?).map _).getD 0)| < α
  rcases first_crossing_compare s u (packedHitTime h ε) (fun d => packedRoundedHeight ε z w d.val)
    (packedTargetTime h) v ht hsep hfor hback with ⟨hs, hu⟩ | ⟨d, i, hs, hu, ht', hX⟩
  · rw [hs, hu]
    simpa using hα
  · rw [hs, hu]
    exact hmod _ _ _ _ ht' hX

/-- A clipped linear approximation to the indicator that the height lies below the boundary. -/
noncomputable def packedHitGate (b h x : ℝ) : ℝ :=
  max 0 (min 1 (1 / 2 + (h - x) / (2 * b)))

theorem packedHitGate_bounds (b h x : ℝ) : 0 ≤ packedHitGate b h x ∧ packedHitGate b h x ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem packedHitGate_eq {b h x : ℝ} (hb : 0 < b) (hx : b < |x - h|) :
    packedHitGate b h x = if x ≤ h then 1 else 0 := by
  unfold packedHitGate
  have hd : 0 < 2 * b := by positivity
  split_ifs with hx'
  · rw [abs_of_nonpos (sub_nonpos.mpr hx')] at hx
    have hh := (le_div_iff₀ hd).mpr (show (1 / 2 : ℝ) * (2 * b) ≤ h - x by linarith)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hx'))] at hx
    have hh := (div_le_iff₀ hd).mpr (show h - x ≤ (-1 / 2 : ℝ) * (2 * b) by linarith)
    rw [max_eq_left ((min_le_right ..).trans (by linarith))]

/-- A continuous test that agrees with the ordered first-hit test away from
a closed neighborhood of the height ties. -/
noncomputable def targetSmoothedReward {k : ℕ} (h : PackedWedge k)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (b : ℝ) :
    BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ := by
  let f (v : Fin (k + 1) → ℝ) := ∑ i : Fin (k + 1),
    (∏ j ∈ Finset.Iio i, (1 - packedHitGate b (h.height j) (v j))) *
      packedHitGate b (h.height i) (v i) * F (packedTargetTime h i, v i)
  refine BoundedContinuousFunction.ofNormedAddCommGroup f ?hc ((k + 1 : ℝ) * ‖F‖) ?hb
  case hc =>
    apply continuous_finsetSum
    intro i _
    have hgate (j : Fin (k + 1)) :
        Continuous (fun v : Fin (k + 1) → ℝ => packedHitGate b (h.height j) (v j)) := by
      unfold packedHitGate
      fun_prop
    apply Continuous.mul _ (F.continuous.comp (continuous_const.prodMk (continuous_apply i)))
    apply Continuous.mul _ (hgate i)
    exact continuous_finsetProd _ fun j _ => continuous_const.sub (hgate j)
  case hb =>
    intro v
    unfold f
    refine (norm_sum_le ..).trans ?_
    have hnorm (i : Fin (k + 1)) : 0 ≤
        ∏ j ∈ Finset.Iio i, (1 - packedHitGate b (h.height j) (v j)) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (packedHitGate_bounds ..).2
    have hle (i : Fin (k + 1)) :
        (∏ j ∈ Finset.Iio i, (1 - packedHitGate b (h.height j) (v j))) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (packedHitGate_bounds ..).2)
        (fun j _ => sub_le_self _ (packedHitGate_bounds ..).1)
    calc
      _ ≤ ∑ _i : Fin (k + 1), ‖F‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hnorm _),
          Real.norm_of_nonneg (packedHitGate_bounds ..).1]
        calc
          _ ≤ 1 * 1 * ‖F‖ := by
            exact mul_le_mul
              (mul_le_mul (hle i) (packedHitGate_bounds ..).2
                (packedHitGate_bounds ..).1 zero_le_one)
              (F.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      _ = _ := by simp [Nat.cast_add]

theorem norm_targetSmoothedReward_le {k : ℕ} (h : PackedWedge k)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (b : ℝ) :
    ‖targetSmoothedReward h F b‖ ≤ (k + 1 : ℝ) * ‖F‖ := by
  unfold targetSmoothedReward
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

theorem targetSmoothedReward_eq {k : ℕ} (h : PackedWedge k) (F : BoundedContinuousFunction (ℝ × ℝ)
  ℝ)
    {b : ℝ} (hb : 0 < b) (v : Fin (k + 1) → ℝ) (hv : ∀ i, b < |v i - h.height i|) :
    targetSmoothedReward h F b v = targetHitReward h F v := by
  classical
  let s := Finset.univ.filter fun i => v i ≤ h.height i
  change (∑ i : Fin (k + 1), (∏ j ∈ Finset.Iio i, (1 - packedHitGate b (h.height j) (v j))) *
      packedHitGate b (h.height i) (v i) * F (packedTargetTime h i, v i)) =
    ((((s.sort (· ≤ ·)).head?).map fun i => F (packedTargetTime h i, v i))).getD 0
  simp_rw [packedHitGate_eq hb (hv _)]
  cases hs : (s.sort (· ≤ ·)).head? with
  | none =>
    rw [packed_sort_head_eq_none] at hs
    have hn (i : Fin (k + 1)) : ¬ v i ≤ h.height i := fun hi =>
      Finset.notMem_empty i (hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    simp [hn]
  | some i =>
    obtain ⟨hi, hmin⟩ := (packed_sort_head_eq_some s i).mp hs
    have hhit := (Finset.mem_filter.mp hi).2
    rw [Finset.sum_eq_single i]
    · have hprod : (∏ j ∈ Finset.Iio i, (1 - if v j ≤ h.height j then (1 : ℝ) else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hnj : ¬ v j ≤ h.height j := fun hle =>
          (not_le_of_gt (Finset.mem_Iio.mp hj)) (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hle⟩))
        simp [hnj]
      simp [hhit, hprod]
    · intro j _ hj
      by_cases hjhit : v j ≤ h.height j
      · have hij : i < j := lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hjhit⟩)) (Ne.symm hj)
        have hprod : (∏ l ∈ Finset.Iio j, (1 - if v l ≤ h.height l then (1 : ℝ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_Iio.mpr hij) (by simp [hhit])
        simp [hprod]
      · simp [hjhit]
    · simp

end KPZDirectedLandscape.KPZFixedPoint
