/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Quantitative
public import LeanPool.C19QuantumRecurrence.SampledPacket
meta import LeanPoolLinters.Challenge

/-! # Quantum recurrence and infinite-lattice dephasing -/

challenge_pair

open C19Recurrence C19SpeedLimit C19Core.CoarseGraining Complex Ehrenfest Filter
open scoped Topology

/-- A normalized periodic packet returns within the tolerance from an explicit bound that
counts distinct occupied relative phases. -/
public theorem problem_periodic_quantitative_revival :
    ∀ (L : ℕ) [NeZero L] {h : ℝ}, StableBand h →
    ∀ (a : PacketMode L → ℂ), (∑ j, normSq (a j) = 1) →
    ∀ (reference : PacketMode L) {q : ℕ}, 0 < q → ∀ (N : ℕ),
    ∃ n, N < n ∧ n ≤ (N + 1) * phaseBoxes q (occupiedRelativeRoots L h a reference).card ∧
      ‖nativeOverlap L (packet L h a 0) (packet L h a n) -
        harmonicPhaseStep h (packetRates L reference) ^ n‖ ≤ 2 / (q : ℝ) :=
  C19Recurrence.periodic_quantitative_revival

/-- The same spectral-edge packet has zero overlap at tick four and returns at tick eight up
to one common phase. -/
public theorem problem_orthogonal_four_revives_eight :
    ∃ h, StableBand h ∧
      nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket 4) = 0 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j x, packet 4 h edgePacket 8 j x =
        z * packet 4 h edgePacket 0 j x :=
  C19Recurrence.orthogonal_four_revives_eight

/-- The spatial overlap of every continuous spectrum tends to zero on the infinite lattice at
a stable step. -/
public theorem problem_infinite_overlap_dephases :
    ∀ {h : ℝ}, StableStep h → ∀ (F : Spectrum),
    Tendsto (infiniteOverlap h F) atTop (𝓝 0) :=
  C19Recurrence.infinite_overlap_dephases

/-- At each fixed tick, overlap on periodic samples of the same spectrum tends to its
infinite-lattice value. -/
public theorem problem_sampled_overlap_tendsto :
    ∀ {h : ℝ}, StableStep h → StableBand h → ∀ (F : Spectrum) (n : ℕ),
    Tendsto (fun N : ℕ => sampledSpatialOverlap (N + 1) h F n) atTop
      (𝓝 (infiniteOverlap h F n)) :=
  C19Recurrence.sampled_overlap_tendsto

/-- For a nonzero infinite packet, sufficiently large periodic grids suppress near-unit
overlaps on each fixed post-dephasing horizon. -/
public theorem problem_sampled_revival_escapes :
    ∀ {h : ℝ}, StableStep h → StableBand h → ∀ (F : Spectrum), infiniteOverlap h F 0 ≠ 0 →
    ∃ T : ℕ, ∀ H : ℕ, ∀ᶠ L in atTop, ∀ n, T ≤ n → n ≤ H →
      ‖sampledFidelityAmplitude (L + 1) h F n‖ < 3 / 4 :=
  C19Recurrence.sampled_revival_escapes
