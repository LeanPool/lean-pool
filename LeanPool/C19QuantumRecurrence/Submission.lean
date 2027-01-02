/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Quantitative
public import LeanPool.C19QuantumRecurrence.SampledPacket
public import LeanPool.C19QuantumRecurrence.TauCetiRecurrence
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

open C19Recurrence C19SpeedLimit C19Core.CoarseGraining LeanDirac Complex Filter
open scoped Topology

public theorem problem_packet_return_readout :
    ∀ (L : ℕ) [NeZero L] {h : ℝ} (_ : C19SpeedLimit.StableBand h)
    {ε : ℝ} {n : ℕ} (_ : ∀ k : C19SpeedLimit.PacketMode L,
      ‖C19Core.CoarseGraining.harmonicPhaseStep h (C19SpeedLimit.packetRates L k)^n - 1‖ < ε)
    (a : C19SpeedLimit.PacketMode L → ℂ) (t : ℕ) (j : Fin 2) (x : LeanDirac.PeriodicCubicSite L),
      ‖C19SpeedLimit.packet L h a (t+n) j x - C19SpeedLimit.packet L h a t j x‖ ≤
        ε * ∑ k, ‖a (k,j)‖ :=
  _root_.C19Recurrence.packet_return_readout

public theorem problem_tau_uniform_native_return :
    ∀ (L : ℕ) [NeZero L] {ε : ℝ} (_ : 0 < ε)
    (N : ℕ),
      ∃ B : ℕ, ∀ {h : ℝ}, C19SpeedLimit.StableBand h → ∃ n : ℕ,
      N < n ∧ n ≤ (N+1)*B ∧ ∀ (a : C19SpeedLimit.PacketMode L → ℂ) (t : ℕ)
        (j : Fin 2) (x : LeanDirac.PeriodicCubicSite L),
      ‖C19SpeedLimit.packet L h a (t+n) j x - C19SpeedLimit.packet L h a t j x‖ ≤
        ε * ∑ k, ‖a (k,j)‖ :=
  _root_.C19Recurrence.tau_uniform_native_return

public theorem problem_tau_edge_return_witness :
    ∀ {ε : ℝ} (_ : 0 < ε) (N : ℕ),
      ∃ B : ℕ, ∃ h : ℝ, C19SpeedLimit.StableBand h ∧
        ∑ k, Complex.normSq (C19SpeedLimit.edgePacket k) = 1 ∧
      ∃ n : ℕ, N < n ∧ n ≤ (N+1)*B ∧ ∀ (t : ℕ)
        (j : Fin 2) (x : LeanDirac.PeriodicCubicSite 4),
      ‖C19SpeedLimit.packet 4 h C19SpeedLimit.edgePacket (t+n) j x -
        C19SpeedLimit.packet 4 h C19SpeedLimit.edgePacket t j x‖ ≤
        ε * ∑ k, ‖C19SpeedLimit.edgePacket (k,j)‖ :=
  _root_.C19Recurrence.tau_edge_return_witness
