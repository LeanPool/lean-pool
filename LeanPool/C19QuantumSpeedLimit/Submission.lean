/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumSpeedLimit.Resonance
public import LeanPool.C19QuantumSpeedLimit.FubiniStudyBridge
meta import LeanPoolLinters.Challenge

/-! # Exact orthogonalization and distinguishability on a cubic lattice -/

challenge_pair

open C19SpeedLimit LeanDirac

/-- Under strict stability of the whole transverse band, no normalized
periodic packet can become orthogonal in fewer than four ticks. -/
public theorem problem_no_orthogonality_before_four :
    ∀ (L : ℕ) [NeZero L] {h : ℝ}, StableBand h →
      ∀ (a : PacketMode L → ℂ), (∑ j, Complex.normSq (a j) = 1) →
      ∀ {n : ℕ}, n < 4 → nativeOverlap L (packet L h a 0) (packet L h a n) ≠ 0 :=
  C19SpeedLimit.no_native_orthogonality_before_four

/-- An admissible centered step realizes the sharp tick count on the band-edge
pair, with equality in the bound for its matter overlap. -/
public theorem problem_four_tick_witness :
    ∃ h, StableBand h ∧
      nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket 4) = 0 ∧
      (4 : ℝ) * h * Real.sqrt
        (variance (fun k => Complex.normSq (edgePacket k))
          (fun k => frequency h (packetRates 4 k))) =
          Real.pi / 2 ∧
      ∀ n : ℕ, n < 4 →
        nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket n) ≠ 0 :=
  C19SpeedLimit.four_tick_native_witness

/-- The native packet angle at every tick is bounded by elapsed time times
the standard deviation of its phase frequencies. -/
public theorem problem_native_packet_angle :
    ∀ (L : ℕ) [NeZero L] {h : ℝ}, StableBand h →
      ∀ (a : PacketMode L → ℂ), (∑ j, Complex.normSq (a j) = 1) →
      ∀ n : ℕ, Real.arccos ‖nativeOverlap L (packet L h a 0) (packet L h a n)‖ ≤
        ((n : ℝ) * h) * Real.sqrt (variance (fun k => Complex.normSq (a k))
          (fun k => frequency h (packetRates L k))) :=
  C19SpeedLimit.native_packet_angle

/-- A two-mode pair at a fixed step has zero overlap exactly when it has equal
weights and its relative phase reaches an odd half-turn on that tick. -/
public theorem problem_fixed_tick_zero :
    ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ (h A B : ℝ) (n : ℕ),
      overlap (pairWeight p) (fun j => tickAngle h (twoRates A B j)) n = 0 ↔
        p = 1 / 2 ∧ ∃ m : ℤ, (n : ℝ) * (tickAngle h B - tickAngle h A) =
          (2 * m + 1) * Real.pi :=
  C19SpeedLimit.fixed_tick_pair_zero_iff

/-- The native phase generator has independently defined Fubini–Study squared speed equal to its
frequency variance divided by π. -/
public theorem problem_native_phase_fubiniStudy_variance :
    ∀ {ι : Type*} [Fintype ι] (a : ι → ℂ) (ω : ι → ℝ), (∑ j, Complex.normSq (a j) = 1) →
      Real.pi * (TauCeti.fubiniStudyHermitian ℂ (modalHilbertState a)
        (modalPhaseTangent a ω) (modalPhaseTangent a ω)).re = variance (fun j => Complex.normSq (a
          j)) ω :=
  C19SpeedLimit.native_phase_fubiniStudy_variance

/-- The same native tick overlap obeys the projective speed bound expressed using the imported
Fubini–Study metric. -/
public theorem problem_native_packet_fubiniStudy_angle :
    ∀ (L : ℕ) [NeZero L] {h : ℝ}, StableBand h →
      ∀ (a : PacketMode L → ℂ), (∑ k, Complex.normSq (a k) = 1) →
      ∀ n : ℕ, Real.arccos ‖nativeOverlap L (packet L h a 0) (packet L h a n)‖ ≤
        ((n : ℝ) * h) * Real.sqrt (Real.pi * (TauCeti.fubiniStudyHermitian ℂ (modalHilbertState a)
          (modalPhaseTangent a (fun k => frequency h (packetRates L k)))
          (modalPhaseTangent a (fun k => frequency h (packetRates L k)))).re) :=
  C19SpeedLimit.native_packet_fubiniStudy_angle

/-- The actual native period-four packet attains the imported projective speed bound and first
becomes orthogonal at tick four. -/
public theorem problem_four_tick_fubiniStudy_witness :
    ∃ h, StableBand h ∧
      nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket 4) = 0 ∧
      (4 : ℝ) * h * Real.sqrt (Real.pi * (TauCeti.fubiniStudyHermitian ℂ
        (modalHilbertState edgePacket)
        (modalPhaseTangent edgePacket (fun k => frequency h (packetRates 4 k)))
        (modalPhaseTangent edgePacket (fun k => frequency h (packetRates 4 k)))).re) = Real.pi / 2 ∧
      ∀ n : ℕ, n < 4 → nativeOverlap 4 (packet 4 h edgePacket 0) (packet 4 h edgePacket n) ≠ 0 :=
  C19SpeedLimit.four_tick_fubiniStudy_witness
