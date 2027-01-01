/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Backflow.Initial

/-! # Analytic persistence at explicit native ticks -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining Complex
open scoped ComplexConjugate

noncomputable section

theorem root_band_norm {h : ℝ} (hs : StableBand h) (k : Site) :
    ‖C19Wigner.root 8 h k‖ = 1 := by
  rw [C19Wigner.root_eq_exp 8 hs, Complex.norm_exp]
  simp [Complex.mul_re]

/-- The exact centered root has a chord of length h times the square root
of its spatially diagonalized rate. -/
theorem root_chord {h : ℝ} (hs : StableBand h) (k : Site) :
    ‖C19Wigner.root 8 h k - 1‖ ^ 2 = h ^ 2 * modalRate 8 k := by
  let K := modalRate 8 k
  have hk : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower 8 k)
  have hstep := stable_packet_modes 8 hs (k, 0)
  change h ^ 2 * K ≤ 4 at hstep
  have hn : 0 ≤ centeredPhaseRateSq h K := by
    unfold centeredPhaseRateSq
    apply mul_nonneg hk
    linarith
  have hsq := Real.sq_sqrt hn
  rw [← Complex.normSq_eq_norm_sq]
  change Complex.normSq (harmonicPhaseStep h K - 1) = _
  simp only [harmonicPhaseStep, normSq_apply, sub_re, one_re, sub_sub_cancel_left,
    mul_neg, neg_mul, neg_neg, sub_im, one_im, sub_zero]
  unfold centeredPhaseRateSq at hsq ⊢
  linear_combination h ^ 2 * hsq

theorem root_chord_le {h : ℝ} (hs : StableBand h) (k : Site) :
    ‖C19Wigner.root 8 h k - 1‖ ≤ 21 * h := by
  have hb := modalRate_upper 8 k
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg h)
  have hsquared := root_chord hs k
  have hp : 0 ≤ 21 * h := by linarith [hs.1]
  by_contra! he
  have hz := norm_nonneg (C19Wigner.root 8 h k - 1)
  nlinarith [mul_pos (sub_pos.mpr he) (by linarith : 0 < ‖C19Wigner.root 8 h k - 1‖ + 21 * h)]

private theorem pointwise_power_chord {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) by rw [pow_succ]; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]
    linarith

theorem root_power_chord {h : ℝ} (hs : StableBand h) (k : Site) (n : ℕ) :
    ‖C19Wigner.root 8 h k ^ n - 1‖ ≤ (n : ℝ) * (21 * h) :=
  (pointwise_power_chord (root_band_norm hs k) n).trans
    (mul_le_mul_of_nonneg_left (root_chord_le hs k) (by positivity))

theorem line_norm_le {h : ℝ} (hs : StableBand h) (n : ℕ) (x : Axis) : ‖line h n x‖ ≤ 2 := by
  unfold line
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, character_norm, character_norm, norm_pow, norm_pow,
    root_band_norm hs slow, root_band_norm hs fast,
    show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, norm_real]
  norm_num

theorem line_chord {h : ℝ} (hs : StableBand h) (n : ℕ) (x : Axis) :
    ‖line h n x - line h 0 x‖ ≤ 38 * (n : ℝ) * h := by
  rw [initial_line, line]
  rw [show character (-1) x * C19Wigner.root 8 h slow ^ n -
      4 / 5 * (character (-2) x * C19Wigner.root 8 h fast ^ n) -
      (character (-1) x - 4 / 5 * character (-2) x) =
      character (-1) x * (C19Wigner.root 8 h slow ^ n - 1) -
      4 / 5 * (character (-2) x * (C19Wigner.root 8 h fast ^ n - 1)) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, character_norm, character_norm, one_mul, one_mul,
    show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, norm_real,
    Real.norm_of_nonneg (by norm_num)]
  have h₁ := root_power_chord hs slow n
  have h₂ := root_power_chord hs fast n
  nlinarith only [h₁, h₂, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hs.1.le]

theorem cross_absolute (u v : ℂ) :
    |LeanGauge.Matter.cross u v| ≤ ‖u‖ * ‖v‖ := by
  unfold LeanGauge.Matter.cross
  exact (Complex.abs_im_le_norm (star u * v)).trans_eq (by rw [norm_mul, norm_star])

theorem cross_difference (a b c d : ℂ) :
    |LeanGauge.Matter.cross a b - LeanGauge.Matter.cross c d| ≤
        ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show LeanGauge.Matter.cross a b - LeanGauge.Matter.cross c d =
      LeanGauge.Matter.cross (a - c) b + LeanGauge.Matter.cross c (b - d) by
        simp [LeanGauge.Matter.cross, Complex.mul_im]; ring]
  exact (abs_add_le _ _).trans (add_le_add (cross_absolute _ _) (cross_absolute _ _))

/-- A uniform bound on the local native current change. Its coefficient
comes from the two spectral weights and the C19 planar factor. -/
theorem plane_flux_change {h : ℝ} (hs : StableBand h) (n : ℕ) (x : Axis) :
    |planeFlux h n x - planeFlux h 0 x| ≤ 1824 * (n : ℝ) * h := by
  unfold planeFlux rightFlux
  rw [← mul_sub, abs_mul, abs_of_nonpos (by norm_num : (-12 : ℝ) ≤ 0), neg_neg]
  have hc := cross_difference (line h n x) (line h n (x+1)) (line h 0 x) (line h 0 (x+1))
  have hp := hs.1
  have h1 := mul_le_mul (line_chord hs n x) (line_norm_le hs n (x+1))
    (norm_nonneg _) (by positivity : 0 ≤ 38 * (n : ℝ) * h)
  have h2 := mul_le_mul (line_norm_le hs 0 x) (line_chord hs n (x+1))
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hc, h1, h2]

/-- A single stable step for the entire backflow interval. -/
def specimenStep : ℝ := 1 / 1000000

theorem specimen_stable : StableBand specimenStep := by
  norm_num [StableBand, specimenStep]

/-- Backward through the zero-to-one cut and forward through the other
cut of the periodic slab at every certified intervening layer. -/
theorem sustained_cuts (n : ℕ) (hn : n ≤ 16) :
    planeFlux specimenStep n 0 ≤ -1 / 8 ∧ 7 / 8 ≤ planeFlux specimenStep n 4 := by
  have hn' : (n : ℝ) ≤ 16 := by exact_mod_cast hn
  have hr := abs_le.mp (plane_flux_change specimen_stable n 0)
  have hl := abs_le.mp (plane_flux_change specimen_stable n 4)
  have hr0 := right_cut_has_margin specimenStep
  have hl0 := left_cut_has_margin specimenStep
  unfold specimenStep at hr hl hr0 hl0 ⊢
  constructor <;> linarith

/-- Signed charge transported right across one fixed plane. The middle layers
are those between the two measured time links. -/
def planeTransfer (h : ℝ) (ticks : ℕ) (x : Axis) : ℝ :=
  h * ∑ n ∈ Finset.range ticks, planeFlux h (n + 1) x

theorem finite_slab_balance {h : ℝ} (hs : StableBand h) (ticks : ℕ) :
    slabCharge h ticks - slabCharge h 0 = planeTransfer h ticks 4 - planeTransfer h ticks 0 := by
  induction ticks with
  | zero => simp [planeTransfer]
  | succ ticks ih =>
    have hi := slab_balance hs ticks
    change slabCharge h (ticks + 1) - slabCharge h 0 = _
    simp only [planeTransfer, Finset.sum_range_succ] at ih ⊢
    linarith only [hi, ih]

/-- Reading either regional time-link charge or one fixed plane gives a
strict finite-interval backflow effect on the same packet. -/
theorem compact_interval_backflow {ticks : ℕ} (ht : ticks ≤ 16) :
    planeTransfer specimenStep ticks 0 ≤ -(ticks : ℝ) * specimenStep / 8 ∧
    (ticks : ℝ) * specimenStep ≤ slabCharge specimenStep ticks - slabCharge specimenStep 0 := by
  have hr : (∑ n ∈ Finset.range ticks, planeFlux specimenStep (n + 1) 0) ≤
      (ticks : ℝ) * (-1 / 8) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range ticks, (-1 / 8 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hlt := Finset.mem_range.mp hn
        exact (sustained_cuts _ (by omega : n + 1 ≤ 16)).1
      _ = _ := by simp
  have hl : (ticks : ℝ) * (7 / 8) ≤
      ∑ n ∈ Finset.range ticks, planeFlux specimenStep (n + 1) 4 := by
    calc
      _ = ∑ _n ∈ Finset.range ticks, (7 / 8 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have hlt := Finset.mem_range.mp hn
        exact (sustained_cuts _ (by omega : n + 1 ≤ 16)).2
  have hs := specimen_stable.1.le
  have ha := mul_le_mul_of_nonneg_left hr hs
  have hb := mul_le_mul_of_nonneg_left hl hs
  rw [finite_slab_balance specimen_stable]
  unfold planeTransfer
  constructor <;> nlinarith only [ha, hb]

end

end Backflow
