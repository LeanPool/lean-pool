/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumSpeedLimit.Earliest
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-! # Arbitrarily late return of the native finite periodic packet -/

@[expose] public section

open Complex Filter Metric C19SpeedLimit

namespace C19Recurrence

/-- Finitely many unit roots return simultaneously within any tolerance at an
arbitrarily late integer tick. A compact orbit supplies two nearby late samples. -/
theorem unit_roots_late_return {ι : Type*} [Finite ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n > N, ∀ i, ‖z i ^ n - 1‖ < ε := by
  classical
  let := Fintype.ofFinite ι
  let orbit (n : ℕ) : ι → ℂ := fun i => z i ^ n
  have bounded (n : ℕ) : orbit n ∈ closedBall (0 : ι → ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
    intro i
    simp [orbit, norm_pow, hz i]
  obtain ⟨a, _, f, hf, ha⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).tendsto_subseq bounded
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 ha) (ε / 2) (by positivity)
  have hincr : f k + (N + 1) ≤ f (k + (N + 1)) := by
    generalize N + 1 = d
    induction d with
    | zero => simp
    | succ d ih =>
      have hs := hf (show k + d < k + (d + 1) by omega)
      omega
  let m := f k
  let l := f (k + (N + 1))
  have hml : m ≤ l := by dsimp [m, l]; omega
  have hd : dist (orbit l) (orbit m) < ε := by
    have h1 := hk (k + (N + 1)) (by omega)
    have h2 := hk k le_rfl
    change dist (orbit l) a < ε / 2 at h1
    change dist (orbit m) a < ε / 2 at h2
    calc
      _ ≤ dist (orbit l) a + dist a (orbit m) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm a]; linarith
  refine ⟨l - m, by dsimp [m, l]; omega, fun i => ?_⟩
  have hpow : z i ^ (l - m) * z i ^ m = z i ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hml]
  calc
    ‖z i ^ (l - m) - 1‖ = ‖(z i ^ (l - m) - 1) * z i ^ m‖ := by
      rw [norm_mul, norm_pow, hz i, one_pow, mul_one]
    _ = dist (orbit l i) (orbit m i) := by rw [sub_mul, one_mul, hpow, dist_eq_norm]
    _ ≤ dist (orbit l) (orbit m) := dist_le_pi_dist _ _ _
    _ < ε := hd

/-- The actual spatial overlap approaches one at arbitrarily late ticks on
any stable finite periodic lattice, for every normalized transverse packet. -/
theorem periodic_late_return (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (a : PacketMode L → ℂ) (hn : ∑ j, normSq (a j) = 1)
    {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n > N, ‖nativeOverlap L (packet L h a 0) (packet L h a n) - 1‖ < ε := by
  let z (j : PacketMode L) := C19Core.CoarseGraining.harmonicPhaseStep h (packetRates L j)
  have hz (j : PacketMode L) : ‖z j‖ = 1 := by
    have hk : 0 ≤ packetRates L j := (by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L j.1)
    change ‖C19Core.CoarseGraining.harmonicPhaseStep h (packetRates L j)‖ = 1
    rw [core_root_eq_exp hs.1.le hk (stable_packet_modes L hs j)]
    simp
  obtain ⟨n, hN, hr⟩ := unit_roots_late_return z hz (show 0 < ε / 2 by positivity) N
  refine ⟨n, hN, ?_⟩
  rw [packet_native_overlap]
  have hsum : (∑ j, (normSq (a j) : ℂ)) = 1 := by exact_mod_cast hn
  have hov : tickOverlap h (packetRates L) a n = ∑ j, (normSq (a j) : ℂ) * z j ^ n := by
    unfold tickOverlap modeAt
    apply Finset.sum_congr rfl
    intro j _
    change star (a j) * (z j ^ n * a j) = _
    rw [show star (a j) * (z j ^ n * a j) = (a j * star (a j)) * z j ^ n by ring,
      ← starRingEnd_apply, Complex.mul_conj]
  rw [hov, ← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖(normSq (a j) : ℂ) * z j ^ n - (normSq (a j) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, normSq (a j) * (ε / 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [show (normSq (a j) : ℂ) * z j ^ n - (normSq (a j) : ℂ) =
        (normSq (a j) : ℂ) * (z j ^ n - 1) by ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (normSq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hr j).le (normSq_nonneg _)
    _ = ε / 2 := by rw [← Finset.sum_mul, hn, one_mul]
    _ < ε := by linarith

end C19Recurrence
