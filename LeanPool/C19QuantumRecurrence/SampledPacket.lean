/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.GridLimit
public import LeanPool.C19QuantumRecurrence.GeneralDephasing

/-! # The same packet on finite and infinite C19 lattices -/

@[expose] public section

open Complex ComplexConjugate LeanEinstein.V37Substrate Ehrenfest C19SpeedLimit
open C19Core.CoarseGraining
open MeasureTheory Filter
open scoped Ehrenfest Topology

namespace C19Recurrence

noncomputable section

private theorem sampled_rate (L : ℕ) (x : PeriodicCubicSite L) :
    energySq (torusSample L x) = modalRate L x := by
  unfold energySq torusSample modalRate
  rw [spatial_on_lift]
  have h : radians (fun i => ((x i).val : ℝ) / L) = momentum L x := by
    funext i
    unfold radians momentum
    ring
  rw [h]
  norm_num [LeanEinstein.V37Substrate.chi0]

/-- The samples use the first transverse component of the native periodic packet. -/
def sampledAmplitude (L : ℕ) (F : Spectrum) (j : PacketMode L) : ℂ :=
  if j.2 = 0 then F (torusSample L j.1) else 0

/-- The spatial overlap of the sampled packet, scaled by the number of momentum
labels and conjugated to match the infinite-lattice Fourier convention. -/
def sampledSpatialOverlap (L : ℕ) [NeZero L] (h : ℝ) (F : Spectrum) (n : ℕ) : ℂ :=
  conj ((Fintype.card (PeriodicCubicSite L) : ℂ)⁻¹ *
    nativeOverlap L (packet L h (sampledAmplitude L F) 0) (packet L h (sampledAmplitude L F) n))

private theorem sampledSpatialOverlap_eq (L : ℕ) [NeZero L] {h : ℝ} (hp : StableBand h)
    (F : Spectrum) (n : ℕ) :
    sampledSpatialOverlap L h F n =
      gridAverage L (fun x => (normSq (F x) : ℂ) * oscillation n (angle h x)) 0 := by
  unfold sampledSpatialOverlap gridAverage
  rw [packet_native_overlap, map_mul, map_inv₀, map_natCast]
  congr 1
  unfold tickOverlap modeAt
  rw [map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_two]
  have ha : sampledAmplitude L F (k, 0) = F (torusSample L k) := by simp [sampledAmplitude]
  have hb : sampledAmplitude L F (k, 1) = 0 := by
    simp [sampledAmplitude, show (1 : Fin 2) ≠ 0 by decide]
  simp only [ha, hb, mul_zero, map_zero, add_zero, packetRates]
  have hroot :
      conj (harmonicPhaseStep h (modalRate L k)) ^ n =
        oscillation n (angle h (torusSample L k)) := by
    rw [core_root_eq_exp hp.1.le ((by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L k))
      (stable_packet_modes L hp (k, 0))]
    rw [← Complex.exp_conj, ← Complex.exp_natCast_mul]
    unfold oscillation angle arccosArgument
    rw [sampled_rate]
    congr 1
    simp [tickAngle, mul_assoc, mul_comm, mul_left_comm]
  rw [map_mul, map_mul, map_pow, hroot]
  rw [show star (F (torusSample L k)) = conj (F (torusSample L k)) from rfl, starRingEnd_self_apply]
  set z := F (torusSample L k)
  set e := oscillation n (angle h (torusSample L k))
  rw [show z * (e * conj z) = (z * conj z) * e by ring, Complex.mul_conj]

/-- Literal periodic spatial overlaps of one sampled spectrum converge at every
fixed tick to the same infinite spatial overlap, after the Haar normalization
and the conjugation that aligns the two Fourier conventions. -/
theorem sampled_overlap_tendsto {h : ℝ} (hs : StableStep h) (hp : StableBand h)
    (F : Spectrum) (n : ℕ) :
    Tendsto (fun N : ℕ => sampledSpatialOverlap (N + 1) h F n) atTop
      (𝓝 (infiniteOverlap h F n)) := by
  simp_rw [sampledSpatialOverlap_eq _ hp, infinite_overlap_eq_integral hs]
  apply torus_grid_tendsto
  have hc : Continuous (angle h) := Real.continuous_arccos.comp (continuous_argument h)
  have ho : Continuous (oscillation n) := by
    unfold oscillation
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp F.continuous)).mul
    (ho.comp hc)

/-- Both finite and infinite overlaps use the same packet's zero-tick mass. -/
def sampledFidelityAmplitude (L : ℕ) [NeZero L] (h : ℝ) (F : Spectrum) (n : ℕ) : ℂ :=
  sampledSpatialOverlap L h F n / sampledSpatialOverlap L h F 0

/-- A nonzero infinite packet gives nonzero zero-tick mass on every sufficiently
fine periodic grid, so the normalization is defined in the comparison. -/
theorem sampled_mass_eventually_ne_zero {h : ℝ} (hs : StableStep h) (hp : StableBand h)
    (F : Spectrum) (hm : infiniteOverlap h F 0 ≠ 0) :
    ∀ᶠ L : ℕ in atTop, sampledSpatialOverlap (L + 1) h F 0 ≠ 0 := by
  exact (sampled_overlap_tendsto hs hp F 0).eventually (p := fun z : ℂ => z ≠ 0)
    (isOpen_ne.mem_nhds hm)

/-- All ticks of any fixed finite horizon can be compared at once. -/
theorem finite_window_of_pointwise {P : ℕ → ℕ → ℂ} {I : ℕ → ℂ}
    (h : ∀ n, Tendsto (fun L => P L n) atTop (𝓝 (I n))) {ε : ℝ}
    (hε : 0 < ε) (H : ℕ) :
    ∀ᶠ L in atTop, ∀ n ≤ H, ‖P L n - I n‖ < ε := by
  induction H with
  | zero =>
    filter_upwards [(Metric.tendsto_atTop.1 (h 0) ε hε |> fun ⟨m, hm⟩ =>
      eventually_atTop.2 ⟨m, hm⟩)] with L hL n hn
    simpa [Nat.eq_zero_of_le_zero hn, dist_eq_norm] using hL
  | succ H ih =>
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 (h (H + 1)) ε hε
    filter_upwards [ih, eventually_ge_atTop m] with L hL hLm n hn
    rcases lt_or_eq_of_le hn with hnt | rfl
    · exact hL n (Nat.le_of_lt_succ hnt)
    · simpa [dist_eq_norm] using hm L hLm

/-- Once the infinite packet is dephased, near revivals of its periodic
samples lie beyond any prescribed finite horizon, eventually in lattice size. -/
theorem sampled_revival_escapes {h : ℝ} (hs : StableStep h) (hp : StableBand h)
    (F : Spectrum) (hm : infiniteOverlap h F 0 ≠ 0) :
    ∃ T : ℕ, ∀ H : ℕ, ∀ᶠ L in atTop, ∀ n, T ≤ n → n ≤ H →
      ‖sampledFidelityAmplitude (L + 1) h F n‖ < 3 / 4 := by
  let I (n : ℕ) := infiniteOverlap h F n / infiniteOverlap h F 0
  have ht : Tendsto I atTop (𝓝 0) := by
    simpa [I] using (infinite_overlap_dephases hs F).div_const (infiniteOverlap h F 0)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 ht (1 / 2) (by norm_num)
  refine ⟨T, fun H => ?_⟩
  have hc (n : ℕ) : Tendsto (fun L : ℕ => sampledFidelityAmplitude (L + 1) h F n)
      atTop (𝓝 (I n)) :=
    (sampled_overlap_tendsto hs hp F n).div (sampled_overlap_tendsto hs hp F 0) hm
  filter_upwards [finite_window_of_pointwise hc (show (0 : ℝ) < 1 / 4 by norm_num) H]
    with L hL n hn hH
  calc
    _ ≤ ‖sampledFidelityAmplitude (L + 1) h F n - I n‖ + ‖I n‖ :=
      norm_le_norm_sub_add _ _
    _ < 3 / 4 := by
      have hh := hL n hH
      have hh' : ‖I n‖ < 1 / 2 := by simpa [dist_zero_right] using hT n hn
      linarith

end
end C19Recurrence
