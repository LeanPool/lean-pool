/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.WitnessCertificate
public import LeanPool.C19Airy.TauCetiBridge
meta import LeanPoolLinters.Challenge

/-! # Airy wave packets with a stationary center on a cubic lattice -/

challenge_pair

open C19Airy Ehrenfest Stage1Native.SharedAction

/-- The truncated cubic Fourier packet approaches a parabolically translated Airy profile
with an explicit tail bound. -/
public theorem problem_freeTruncation_airy_error :
    ∀ {R t y : ℝ}, 0 ≤ t → t ≤ R → 0 < (R - t) ^ 2 + y →
      ‖freeTruncation R t (y + t ^ 2) -
        phase (2 * t ^ 3 / 3 - t * (y + t ^ 2)) * airyProfile y‖ ≤ 8 / ((R - t) ^ 2 + y) :=
  C19Airy.freeTruncation_airy_error

/-- A single prepared spectrum meets a uniform amplitude budget on the fixed scan at
three native ticks. -/
public theorem problem_witness_cutoff_match :
    ∀ (j : Fin 3) (i : CubicSite), i ∈ witnessScan →
      |witnessGain * detector witnessDt witnessPacket (j.val * witnessStride) i -
        ‖freeTruncation 65536 (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale
            i)‖| ≤ 1 / 32 :=
  C19Airy.witness_cutoff_match

/-- The same centered packet has positive weight, a fixed intensity center, and a
positive peak second difference. -/
public theorem problem_explicit_witness :
    (∀ direction n, center direction (packetAt witnessDt witnessPacket n) =
      center direction (packetAt witnessDt witnessPacket 0)) ∧
    0 < weight witnessPacket ∧
    ∃ peaks : Fin 3 → CubicSite,
      (∀ j, peaks j ∈ witnessScan) ∧
      (∀ (j : Fin 3) i, i ∈ witnessScan →
        detector witnessDt witnessPacket (j.val * witnessStride) i ≤
        detector witnessDt witnessPacket (j.val * witnessStride) (peaks j)) ∧
      0 < ((peaks 2 (0 : Fin 3) : ℝ) - 2 * (peaks 1 (0 : Fin 3) : ℝ) +
        (peaks 0 (0 : Fin 3) : ℝ)) / ((witnessStride : ℝ) * witnessDt) ^ 2 :=
  C19Airy.explicit_witness

/-- Exact symmetric native limit identifies independently defined Ai with the factor 2π. -/
public theorem problem_airyProfile_eq_tauCeti :
    ∀ (y : ℝ), airyProfile y = ((2 * Real.pi * Real.airyAi y : ℝ) : ℂ) :=
  _root_.C19Airy.airyProfile_eq_tauCeti

/-- Native translated finite cutoff retains its explicit error against independent Ai. -/
public theorem problem_freeTruncation_tauCeti_error :
    ∀ {R t y : ℝ}, 0 ≤ t → t ≤ R → 0 < (R-t)^2+y →
      ‖freeTruncation R t (y+t^2) - phase (2*t^3/3-t*(y+t^2)) *
        ((2 * Real.pi * Real.airyAi y : ℝ) : ℂ)‖ ≤ 8/((R-t)^2+y) :=
  _root_.C19Airy.freeTruncation_tauCeti_error

/-- The certified three-tick native packet matches the independent translated Ai modulus with error
at most 1/16. -/
public theorem problem_witness_tauCeti_match :
    ∀ (j : Fin 3) (i : CubicSite), i ∈ witnessScan →
      abs (witnessGain*detector witnessDt witnessPacket (j.val*witnessStride) i -
        2 * Real.pi * |Real.airyAi
          (markerCoordinate 0 witnessScale i - (airyCadence*j.val)^2)|) ≤ 1/16 :=
  _root_.C19Airy.witness_tauCeti_match
