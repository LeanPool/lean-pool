/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Tunneling.OutgoingLead
public import LeanPool.C19Tunneling.Scattering
public import LeanPool.C19Tunneling.IndependentStrip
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

open Tunneling Tunneling.IndependentStrip Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

public theorem problem_independent_transmission_chebyshev :
    ∀ {z : ℂ} (_ : 0 < z.im) (_ : Complex.normSq z = 1)
    (b : ℝ) (n : ℕ),
      current ((incoming z (through b z n))⁻¹ * z,
      (incoming z (through b z n))⁻¹ * 1) / z.im =
      1 / (1 + (b - 2*z.re)^2 * ((U ℝ ((n : ℤ)-1)).eval (b/2))^2 / (4*z.im^2)) :=
  _root_.Tunneling.IndependentStrip.transmission_chebyshev

public theorem problem_independent_native_current_hyperbolic_from_chebyshev :
    ∀ {g θ : ℝ}
    (_ : 0 < g) (_ : 0 < Real.sin θ) (n : ℕ),
      current ((incoming (leadPhase θ) (through (2*Real.cosh g) (leadPhase θ) n))⁻¹ * leadPhase θ,
      (incoming (leadPhase θ) (through (2*Real.cosh g) (leadPhase θ) n))⁻¹ * 1) /
      (leadPhase θ).im =
      1 / (1 + ((Real.cosh g - Real.cos θ) / (Real.sin θ * Real.sinh g))^2 *
        (Real.sinh ((n : ℝ)*g))^2) :=
  _root_.Tunneling.IndependentStrip.native_current_hyperbolic_from_chebyshev

public theorem problem_independent_depth_jacobi_basis :
    ∀ (b : ℝ) (z : ℂ) (n : ℕ),
      depthValue b z n = z * jacobiFirst b n + (1 - (b : ℂ)*z) * jacobiSecond b n :=
  _root_.Tunneling.IndependentStrip.depth_jacobi_basis

public theorem problem_independent_depth_jacobi_boundary :
    ∀ (b : ℝ) (z : ℂ) (n : ℕ),
      TauCeti.JacobiMatrix.jacobiExpr (fun _ => 1) (fun _ => -b) (depthValue b z) n =
      if n = 0 then 1-(b : ℂ)*z else 0 :=
  _root_.Tunneling.IndependentStrip.depth_jacobi_boundary

public theorem problem_independent_native_jacobi_green :
    ∀ (b : ℝ) (z : ℂ) (n : ℕ),
      TauCeti.JacobiMatrix.wronskian (fun _ => 1) (fun j => conj (depthValue b z j))
      (depthValue b z) n = z - conj z :=
  _root_.Tunneling.IndependentStrip.native_jacobi_green

public theorem problem_independent_native_current_from_jacobi :
    ∀ (b : ℝ) (z : ℂ) (n : ℕ),
      current (through b z n) = z.im :=
  _root_.Tunneling.IndependentStrip.native_current_from_jacobi

public theorem problem_independent_imported_pair_wronskian :
    ∀ (b : ℝ) (n : ℕ),
      TauCeti.JacobiMatrix.wronskian (fun _ => 1) (jacobiSecond b) (jacobiFirst b) n = 1 :=
  _root_.Tunneling.IndependentStrip.imported_pair_wronskian

public theorem problem_independent_imported_strip_witness :
    current (through (5/2) Complex.I 1) = 1 ∧
      current ((incoming Complex.I (through (5/2) Complex.I 1))⁻¹ * Complex.I,
        (incoming Complex.I (through (5/2) Complex.I 1))⁻¹ * 1) / Complex.I.im = 16/41 :=
  _root_.Tunneling.IndependentStrip.imported_strip_witness
