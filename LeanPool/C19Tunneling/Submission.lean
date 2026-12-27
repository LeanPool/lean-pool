/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Tunneling.OutgoingLead
public import LeanPool.C19Tunneling.Scattering
meta import LeanPoolLinters.Challenge

/-! # Finite lattice transmission and a static barrier obstruction -/

challenge_pair

open Tunneling

public theorem problem_constant_strip_decay :
    ∀ {z : ℂ}, 0 < z.im → Complex.normSq z = 1 →
      ∀ {r s : ℝ}, 1 < r → 0 ≤ s → r * s = 1 → 0 < r - s → 2 * z.re < r + s →
      ∀ n : ℕ,
        (1 + mismatch (r + s) z * (r / (r - s)) ^ 2)⁻¹ * (r⁻¹) ^ (2 * n) ≤
          transmission (r + s) z (n + 1) ∧
        transmission (r + s) z (n + 1) ≤ (mismatch (r + s) z)⁻¹ * (r⁻¹) ^ (2 * n) :=
  Tunneling.transmission_pow_bounds

public theorem problem_variable_strip_decay :
    ∀ {z : ℂ}, 0 < z.im → z.re ≤ 1 →
      ∀ {r s : ℝ}, 0 < r → 0 ≤ s → r * s = 1 → 2 ≤ r + s → 0 < 1 - s * z.re →
      ∀ {b : ℝ} {bs : List ℝ}, (∀ d ∈ b :: bs, r + s ≤ d) →
      rowTransmission z (b :: bs) ≤ 4 * ((1 - s * z.re)⁻¹) ^ 2 * (r⁻¹) ^ (2 * (b :: bs).length) :=
  Tunneling.row_transmission_bound

public theorem problem_outgoing_lead_obstruction :
    ∀ (p a : Profile) (i : ℤ), HarmonicProfile leadRate p a →
      (∀ j, a j ≠ 0) →
      SamePlane p a (outgoingWave leadAmplitude) (fun _ => 18) i →
      SamePlane p a (outgoingWave leadAmplitude) (fun _ => 18) (i + 1) →
      ∀ j : ℤ, a j = 18 :=
  Tunneling.sharp_lead_obstruction
