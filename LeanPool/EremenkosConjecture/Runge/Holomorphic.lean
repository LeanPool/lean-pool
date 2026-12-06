/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import TauCeti.Analysis.Complex.Runge.Approximation
public import Mathlib.Topology.Algebra.Polynomial

/-! # Polynomial Runge approximation on full compact sets -/

@[expose] public section

open Polynomial
namespace Runge

/-- A holomorphic function near a compact set with connected complement can be
approximated there uniformly by polynomials. -/
theorem polynomial_approximation_of_holomorphic (K : Set ℂ) (hK : IsCompact K)
    (hconn : IsConnected Kᶜ) (U : Set ℂ) (hU : IsOpen U)
    (hKU : K ⊆ U) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z ∈ K, ‖f z - p.eval z‖ < ε :=
  hK.isConnected_compl_iff_forall_differentiableOn_exists_polynomial_norm_sub_lt.mp
    hconn U hU hKU f hf ε hε

end Runge
