/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.WindowMax
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Oscillation of the centered walk on consecutive blocks

The infinite iid carrier permits the same window estimates at every packed
prefix size. A triangle inequality compares any two positions in one window.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The greatest absolute excursion within the specified finite block of walk increments. -/
noncomputable def hitWindowMaximum (a m : ℕ) (w : ℕ → ℕ) : ℝ :=
  geometricWalkMaximum (fun j : Fin m => w (a + j.val))

theorem measurable_hitWindowMaximum (a m : ℕ) : Measurable (hitWindowMaximum a m) :=
  (measurable_of_countable (fun w : Fin m → ℕ => geometricWalkMaximum w)).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (a + j.val))

theorem measurePreserving_hitWindow (a m : ℕ) :
    MeasurePreserving (fun w : ℕ → ℕ => fun j : Fin m => w (a + j.val)) geometricSequence
      (geometricSteps m) := by
  refine ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply _, ?_⟩
  rw [geometricSequence, geometricSteps, ← Measure.infinitePi_eq_pi]
  apply Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => geometricStep)
  intro i j hij
  exact Fin.ext (Nat.add_left_cancel hij)

theorem geometricWalk_clip_eq_hitPrefix {m : ℕ} (a : ℕ) (w : ℕ → ℕ) {j : ℕ} (hj : j ≤ m) :
    geometricWalk (fun i : Fin m => w (a + i.val)) j =
      geometricPrefix (a + j) w - geometricPrefix a w := by
  unfold geometricWalk geometricPrefix geometricCoordinate
  rw [Fin.sum_univ_eq_sum_range fun i : ℕ =>
    if i < j then centeredStep (w (a + i)) else 0]
  have hsum : (∑ i ∈ Finset.range m, if i < j then centeredStep (w (a + i)) else 0) =
      ∑ i ∈ Finset.range j, centeredStep (w (a + i)) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsum, Finset.sum_range_add]
  ring

theorem abs_hitPrefix_sub_le_window (a m : ℕ) (w : ℕ → ℕ) {i j : ℕ}
    (hi : a ≤ i) (him : i ≤ a + m) (hj : a ≤ j) (hjm : j ≤ a + m) :
    |geometricPrefix i w - geometricPrefix j w| ≤ 2 * hitWindowMaximum a m w := by
  have hb (b : ℕ) (hab : a ≤ b) (hbm : b ≤ a + m) :
      |geometricPrefix b w - geometricPrefix a w| ≤ hitWindowMaximum a m w := by
    have hc : b - a ≤ m := by omega
    have he := geometricWalk_clip_eq_hitPrefix a w hc
    rw [Nat.add_sub_of_le hab] at he
    rw [← he]
    exact (le_geometricWalkMaximum_iff.mpr ⟨⟨b - a, by omega⟩, le_rfl⟩)
  calc
    _ = |(geometricPrefix i w - geometricPrefix a w) -
        (geometricPrefix j w - geometricPrefix a w)| := by congr 1; ring
    _ ≤ |geometricPrefix i w - geometricPrefix a w| +
        |geometricPrefix j w - geometricPrefix a w| := abs_sub _ _
    _ ≤ _ := by linarith only [hb i hi him, hb j hj hjm]

theorem hitWindow_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : TASEP.Positive) (b n : ℕ) {u : ℝ}, 0 < u →
      geometricSequence.real {w | u ≤ Real.sqrt ε.val * hitWindowMaximum b n w} ≤
        C * (ε.val * (n : ℝ)) ^ 2 / u ^ 4 := by
  obtain ⟨C, hC, hmoment⟩ := geometricWalk_max_fourth
  refine ⟨C, hC, ?_⟩
  intro ε b n u hu
  let f (w : ℕ → ℕ) := Real.sqrt ε.val * hitWindowMaximum b n w
  have hnonneg (w : ℕ → ℕ) : 0 ≤ f w :=
    mul_nonneg (Real.sqrt_nonneg _) (geometricWalkMaximum_nonneg _)
  obtain ⟨hi, hbound⟩ := hmoment n
  have he := measurePreserving_hitWindow b n
  have hint : Integrable (fun w => f w ^ 4) geometricSequence := by
    simp only [f, mul_pow]
    exact (he.integrable_comp_of_integrable hi).const_mul _
  have hind : {w | u ≤ f w} = {w | u ^ 4 ≤ f w ^ 4} := by
    ext w
    exact (pow_le_pow_iff_left₀ hu.le (hnonneg w) (by decide : (4 : ℕ) ≠ 0)).symm
  have hle := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => pow_nonneg (hnonneg w) _)
    hint (u ^ 4)
  change geometricSequence.real {w | u ≤ f w} ≤ _
  rw [hind, le_div_iff₀ (pow_pos hu 4), mul_comm]
  refine hle.trans ?_
  simp only [f, mul_pow, integral_const_mul, hitWindowMaximum]
  rw [← integral_map he.measurable.aemeasurable
    (measurable_of_countable (fun w : Fin n → ℕ => geometricWalkMaximum w ^
      4)).aestronglyMeasurable,
    he.map_eq]
  have hs : Real.sqrt ε.val ^ 4 = ε.val ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt ε.property.le]
  rw [hs]
  calc
    _ ≤ ε.val ^ 2 * (C * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = _ := by ring

private theorem hitWindow_ceil_bounds (ε : TASEP.Positive) {R : ℝ} (hR : 0 ≤ R) :
    R ≤ ε.val * (⌈R / ε.val⌉₊ : ℝ) ∧ ε.val * (⌈R / ε.val⌉₊ : ℝ) < R + ε.val := by
  have hε := ε.property
  have hlo := (div_le_iff₀ hε).mp (Nat.le_ceil (R / ε.val))
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hR hε.le)) hε
  rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hhi
  constructor <;> linarith

/-- A common event controls the centered walk up to the test's time horizon
and its oscillations around all peak centers. -/
theorem hitWindow_eventually_control {m : ℕ} (n : TASEP.Positive → Fin m → ℕ)
    {T ρ p δ₀ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hp : 0 < p) (hδ₀ : 0 < δ₀) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ᶠ ε in positiveAtZero, ∃ B : Set (ℕ → ℕ), MeasurableSet B ∧
        geometricSequence.real B ≤ p ∧ ∀ w ∉ B,
          (∀ d : ℕ, ε.val * d ≤ T →
            |Real.sqrt ε.val * geometricPrefix d w| ≤ M) ∧
          ∀ (i : Fin m) (d : ℕ), |ε.val * d - ε.val * n ε i| ≤ 2 * δ →
            |Real.sqrt ε.val * (geometricPrefix d w - geometricPrefix (n ε i) w)| < ρ := by
  classical
  obtain ⟨C, hC, htail⟩ := hitWindow_tail
  let M := max 1 (2 * C * (T + 1) ^ 2 / p)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hMpow : M ≤ M ^ 4 := le_self_pow₀ (le_max_left ..) (by decide)
  have hMtail : C * (T + 1) ^ 2 / M ^ 4 ≤ p / 2 := by
    rw [div_le_iff₀ (pow_pos hM _)]
    have hh := (div_le_iff₀ hp).mp (le_max_right (1 : ℝ) (2 * C * (T + 1) ^ 2 / p))
    have hh' := mul_le_mul_of_nonneg_right hMpow hp.le
    linarith
  let u := ρ / 2
  have hu : 0 < u := half_pos hρ
  let A := p * u ^ 4 / (50 * ((m : ℝ) + 1) * (C + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := min δ₀ (min 1 A)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min zero_lt_one hA)
  have hδone : δ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hδA : δ ≤ A := (min_le_right ..).trans (min_le_right ..)
  have hδtail : C * (5 * δ) ^ 2 / u ^ 4 ≤ p / (2 * ((m : ℝ) + 1)) := by
    have hm : 0 < (m : ℝ) + 1 := by positivity
    have hc : 0 < C + 1 := by linarith
    have h₁ : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
    have h₂ : (50 * ((m : ℝ) + 1) * (C + 1)) * δ ≤ p * u ^ 4 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hδA
    rw [div_le_div_iff₀ (pow_pos hu _) (by positivity)]
    calc
      _ = 50 * ((m : ℝ) + 1) * C * δ ^ 2 := by ring
      _ ≤ 50 * ((m : ℝ) + 1) * (C + 1) * δ := by gcongr; linarith
      _ ≤ _ := h₂
  refine ⟨M, δ, hM.le, hδ, min_le_left .., ?_⟩
  have hmesh : Tendsto (fun ε : TASEP.Positive => ε.val) positiveAtZero (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  filter_upwards [hmesh.eventually_lt_const (lt_min zero_lt_one (half_pos hδ))] with ε hε
  let N := ⌈T / ε.val⌉₊
  let L := ⌈2 * δ / ε.val⌉₊
  let a (i : Fin m) := n ε i - L
  let B₀ := {w | M ≤ Real.sqrt ε.val * hitWindowMaximum 0 N w}
  let B₁ (i : Fin m) := {w | u ≤ Real.sqrt ε.val * hitWindowMaximum (a i) (2 * L) w}
  have hB₀ : MeasurableSet B₀ :=
    measurableSet_le measurable_const ((measurable_hitWindowMaximum _ _).const_mul _)
  have hB₁ (i : Fin m) : MeasurableSet (B₁ i) :=
    measurableSet_le measurable_const ((measurable_hitWindowMaximum _ _).const_mul _)
  have hN := hitWindow_ceil_bounds ε hT
  have hL := hitWindow_ceil_bounds ε (show 0 ≤ 2 * δ by positivity)
  have hNle : ε.val * N ≤ T + 1 := hN.2.le.trans (add_le_add le_rfl (hε.le.trans (min_le_left ..)))
  have hLle : ε.val * ((2 * L : ℕ) : ℝ) ≤ 5 * δ := by
    push_cast
    have hh := hε.trans_le (min_le_right (1 : ℝ) (δ / 2))
    linarith only [hL.2, hh]
  have hB₀le : geometricSequence.real B₀ ≤ p / 2 :=
    (htail ε 0 N hM).trans (le_trans (by gcongr; exact mul_nonneg ε.property.le (Nat.cast_nonneg _))
      hMtail)
  have hB₁le (i : Fin m) : geometricSequence.real (B₁ i) ≤ p / (2 * ((m : ℝ) + 1)) :=
    (htail ε (a i) (2 * L) hu).trans (le_trans (by
      gcongr
      exact mul_nonneg ε.property.le (Nat.cast_nonneg _)) hδtail)
  refine ⟨B₀ ∪ ⋃ i, B₁ i, hB₀.union (MeasurableSet.iUnion hB₁), ?_, ?_⟩
  · have hb := (measureReal_union_le B₀ (⋃ i, B₁ i)).trans
      (add_le_add hB₀le (measureReal_iUnion_fintype_le B₁))
    apply hb.trans
    have hh : (∑ i, geometricSequence.real (B₁ i)) ≤
        (m : ℝ) * (p / (2 * ((m : ℝ) + 1))) := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hB₁le i)
    have hle : (m : ℝ) * (p / (2 * ((m : ℝ) + 1))) ≤ p / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · intro w hw
    have hglob : Real.sqrt ε.val * hitWindowMaximum 0 N w < M :=
      lt_of_not_ge (fun hh => hw (Or.inl hh))
    have hloc (i : Fin m) : Real.sqrt ε.val * hitWindowMaximum (a i) (2 * L) w < u :=
      lt_of_not_ge (fun hh => hw (Or.inr (mem_iUnion.mpr ⟨i, hh⟩)))
    constructor
    · intro d hd
      have hdN : d ≤ N := by
        exact_mod_cast (mul_le_mul_iff_right₀ ε.property).mp (hd.trans hN.1)
      have hh := (le_geometricWalkMaximum_iff (n := N)
        (w := fun i => w (0 + i.val))).mpr ⟨⟨d, by omega⟩, le_rfl⟩
      rw [geometricWalk_clip_eq_hitPrefix 0 w hdN] at hh
      simp only [Nat.zero_add, geometricPrefix, Finset.range_zero, Finset.sum_empty, sub_zero] at hh
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [hitWindowMaximum, Nat.zero_add] at hglob
      exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans hglob.le
    · intro i d hd
      have hh₁ : ε.val * (d : ℝ) ≤ ε.val * (n ε i : ℝ) + ε.val * (L : ℝ) := by
        linarith only [(abs_le.mp hd).2, hL.1]
      have hh₂ : ε.val * (n ε i : ℝ) ≤ ε.val * (d : ℝ) + ε.val * (L : ℝ) := by
        linarith only [(abs_le.mp hd).1, hL.1]
      rw [← mul_add, mul_le_mul_iff_right₀ ε.property] at hh₁ hh₂
      have hd₁ : d ≤ n ε i + L := by exact_mod_cast hh₁
      have hd₂ : n ε i ≤ d + L := by exact_mod_cast hh₂
      have hh := abs_hitPrefix_sub_le_window (a i) (2 * L) w
        (show a i ≤ d by dsimp [a]; omega) (show d ≤ a i + 2 * L by dsimp [a]; omega)
        (Nat.sub_le ..) (show n ε i ≤ a i + 2 * L by dsimp [a]; omega)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hh' := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg ε.val)
      dsimp [u] at hloc
      linarith only [hh', hloc i]

end KPZDirectedLandscape.KPZFixedPoint
