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

public import LeanPool.C19Backflow.Intensity

/-! # An open amplitude window for the same native packet -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining LeanDirac Complex

noncomputable section

/-- Change only the fast-mode weight in the existing two-mode preparation. -/
def weightedLine (w h : ℝ) (n : ℕ) (x : Axis) : ℂ :=
  character (-1) x * C19Wigner.root 8 h slow ^ n -
    (w : ℂ) * (character (-2) x * C19Wigner.root 8 h fast ^ n)

/-- Fourier coefficients of the changed preparation, using the same two
native labels and the same centered dispersion roots. -/
def weightedAmplitudes (w : ℝ) (k : PacketMode 8) : ℂ :=
  (if k = (slow, 0) then 1 else 0) -
    (w : ℂ) * (if k = (fast, 0) then 1 else 0)

theorem weighted_line_packet (w h : ℝ) (n : ℕ) (x : Site) :
    packet 8 h (weightedAmplitudes w) n 0 x = weightedLine w h n (x 0) := by
  classical
  unfold packet synthesis weightedLine weightedAmplitudes
  simp only [modeAt, packetRates, C19Wigner.root]
  have hterm (k : Site) : torusChar 8 k x *
      ((harmonicPhaseStep h (modalRate 8 k)) ^ n *
        ((if (k, (0 : Fin 2)) = (slow, 0) then 1 else 0) -
          (w : ℂ) * (if (k, (0 : Fin 2)) = (fast, 0) then 1 else 0))) =
        (if k = slow then torusChar 8 k x * (harmonicPhaseStep h (modalRate 8 k)) ^ n else 0) -
          (w : ℂ) *
            (if k = fast then
              torusChar 8 k x * (harmonicPhaseStep h (modalRate 8 k)) ^ n else 0) := by
    simp only [Prod.mk.injEq, and_true]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hone (k : Site) :
      (∑ q : Site, if q = k then torusChar 8 q x * harmonicPhaseStep h (modalRate 8 q) ^ n else 0) =
        torusChar 8 k x * harmonicPhaseStep h (modalRate 8 k) ^ n := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  rw [hone slow, hone fast]
  simp only [slow, fast, character_axial]

theorem weighted_second_component_zero (w h : ℝ) (n : ℕ) (x : Site) :
    packet 8 h (weightedAmplitudes w) n 1 x = 0 := by
  classical
  unfold packet synthesis modeAt weightedAmplitudes
  simp

theorem weighted_full_action_derivative {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Site) :
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry 8))
      (stateOfLayer (packetLine (packet 8 h (weightedAmplitudes w) n) ε))
      (stateOfLayer (packetLine (packet 8 h (weightedAmplitudes w) (n + 1)) ε))
    HasDerivAt (fun ε => (next ε).psi x 1) (weightedLine w h (n + 2) (x 0)) 0 ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi x j) 0 0) := by
  obtain ⟨hm, hc⟩ := packet_native_step 8 h (weightedAmplitudes w) n
    (stable_packet_modes 8 hs) x
  exact ⟨(weighted_line_packet w h (n + 2) x).symm ▸ hm 0, hc⟩

theorem weighted_line_recurrence {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Axis) :
    weightedLine w h (n + 2) x =
      2 * weightedLine w h (n + 1) x - weightedLine w h n x +
      (h : ℂ) ^ 2 * (-(361 : ℂ) * weightedLine w h (n + 1) x +
        12 * (weightedLine w h (n + 1) (x + 1) +
          weightedLine w h (n + 1) (x - 1) -
          2 * weightedLine w h (n + 1) x)) := by
  have hstep := packet_recurrence 8 h (weightedAmplitudes w) n
    (stable_packet_modes 8 hs) 0 (axial x)
  unfold scalarCenteredStep transverseForce at hstep
  have hline (t : ℕ) : packet 8 h (weightedAmplitudes w) t 0 =
      fun y : Site => weightedLine w h t (y 0) :=
    funext (weighted_line_packet w h t)
  simp only [hline, axial_stencil] at hstep
  exact hstep

theorem weighted_line_specimen (h : ℝ) (n : ℕ) (x : Axis) :
    weightedLine (4 / 5) h n x = line h n x := by
  unfold weightedLine line
  norm_num

theorem weighted_line_at_zero (w h : ℝ) (x : Axis) :
    weightedLine w h 0 x = preparedLine w x := by
  simp [weightedLine, preparedLine]

/-- An amplitude change has the same norm at each site and tick. -/
theorem weighted_line_distance {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Axis) :
    ‖weightedLine w h n x - line h n x‖ = |w - 4 / 5| := by
  rw [← weighted_line_specimen h n x]
  unfold weightedLine
  rw [show character (-1) x * C19Wigner.root 8 h slow ^ n -
      (w : ℂ) * (character (-2) x * C19Wigner.root 8 h fast ^ n) -
      (character (-1) x * C19Wigner.root 8 h slow ^ n -
       ((4 / 5 : ℝ) : ℂ) * (character (-2) x * C19Wigner.root 8 h fast ^ n)) =
      -((w - 4 / 5 : ℝ) : ℂ) *
        (character (-2) x * C19Wigner.root 8 h fast ^ n) by push_cast; ring]
  rw [norm_mul, norm_neg, norm_real, norm_mul, character_norm,
    norm_pow, root_band_norm hs, one_pow]
  simp

theorem weighted_line_norm {h : ℝ} (hs : StableBand h)
    {w : ℝ} (hw : 0 ≤ w) (hupper : w ≤ 1) (n : ℕ) (x : Axis) :
    ‖weightedLine w h n x‖ ≤ 2 := by
  unfold weightedLine
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, character_norm, character_norm,
    norm_pow, norm_pow, root_band_norm hs, root_band_norm hs]
  norm_num
  rw [abs_of_nonneg hw]
  linarith

/-- Directed axial cut flux for the packet with variable fast-mode weight. -/
def weightedPlaneFlux (w h : ℝ) (n : ℕ) (x : Axis) : ℝ :=
  rightFlux (weightedLine w h n x) (weightedLine w h n (x + 1))

theorem weighted_flux_at_zero (w h : ℝ) :
    weightedPlaneFlux w h 0 0 = -12 * (1 - w) * (w - diagonalPart) := by
  rw [weightedPlaneFlux, weighted_line_at_zero, weighted_line_at_zero]
  exact general_right_cut w

/-- A uniform perturbation bound for every committed layer and plane. -/
theorem weighted_flux_change {h : ℝ} (hs : StableBand h)
    {w : ℝ} (hw : 0 ≤ w) (hupper : w ≤ 1) (n : ℕ) (x : Axis) :
    |weightedPlaneFlux w h n x - planeFlux h n x| ≤
      48 * |w - 4 / 5| := by
  unfold weightedPlaneFlux planeFlux rightFlux
  rw [← mul_sub, abs_mul, abs_of_nonpos (by norm_num : (-12 : ℝ) ≤ 0), neg_neg]
  have hcross := cross_difference (weightedLine w h n x)
    (weightedLine w h n (x + 1)) (line h n x) (line h n (x + 1))
  rw [weighted_line_distance hs, weighted_line_distance hs] at hcross
  have h1 := mul_le_mul_of_nonneg_left (weighted_line_norm hs hw hupper n (x + 1))
    (abs_nonneg (w - 4 / 5))
  have h2 := mul_le_mul_of_nonneg_right (line_norm_le hs n x)
    (abs_nonneg (w - 4 / 5))
  nlinarith only [hcross, h1, h2]

/-- A genuine open neighborhood of the original weight keeps the selected
current reversed through the entire already-certified sixteen-tick window. -/
theorem weighted_sustained_cuts {w : ℝ}
    (hwlo : 799 / 1000 < w) (hwhi : w < 801 / 1000)
    (n : ℕ) (hn : n ≤ 16) :
    weightedPlaneFlux w specimenStep n 0 ≤ -1 / 16 ∧
      1 / 2 ≤ weightedPlaneFlux w specimenStep n 4 := by
  have hw : 0 ≤ w := by linarith
  have hu : w ≤ 1 := by linarith
  have hd : |w - 4 / 5| < 1 / 1000 := by
    rw [abs_lt]
    constructor <;> linarith
  have hr := abs_le.mp (weighted_flux_change specimen_stable hw hu n 0)
  have hl := abs_le.mp (weighted_flux_change specimen_stable hw hu n 4)
  have hb := sustained_cuts n hn
  constructor <;> linarith

/-- The whole finite interval has a strictly negative integrated current. -/
theorem weighted_interval_backflow {w : ℝ}
    (hwlo : 799 / 1000 < w) (hwhi : w < 801 / 1000)
    {ticks : ℕ} (ht : ticks ≤ 16) :
    specimenStep * (∑ n ∈ Finset.range ticks,
      weightedPlaneFlux w specimenStep (n + 1) 0) ≤
      -(ticks : ℝ) * specimenStep / 16 := by
  have hsum : (∑ n ∈ Finset.range ticks,
      weightedPlaneFlux w specimenStep (n + 1) 0) ≤
      (ticks : ℝ) * (-1 / 16) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range ticks, (-1 / 16 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_range.mp hn
        exact (weighted_sustained_cuts hwlo hwhi (n + 1) (by omega)).1
      _ = _ := by simp
  have hh := mul_le_mul_of_nonneg_left hsum specimen_stable.1.le
  nlinarith only [hh]

end

end Backflow
