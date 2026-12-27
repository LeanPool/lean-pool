/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
module

public import LeanPool.MandelbrotLocalConnectivity.LocalConnectivity
meta import LeanPoolLinters.Challenge

/-! # Local connectivity of the Mandelbrot set -/

challenge_pair

/-- The set of parameters whose critical orbit is bounded is locally connected. -/
public theorem mandelbrot_locallyConnected :
    LocallyConnectedSpace
      {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} :=
  MLC.mandelbrot_locallyConnected

/-- Every point of the Mandelbrot set has arbitrarily small connected neighborhoods. -/
public theorem mandelbrot_locallyConnected_metric :
    ∀ (S : Set ℂ),
      (∀ c : ℂ, c ∈ S ↔ ∃ C : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖ ≤ C) →
      ∀ c ∈ S, ∀ ε > 0, ∃ V : Set ℂ,
        V ⊆ S ∧ IsConnected V ∧ c ∈ V ∧ (∀ w ∈ V, ‖w - c‖ < ε) ∧
        ∃ δ > 0, ∀ w ∈ S, ‖w - c‖ < δ → w ∈ V :=
  MLC.mandelbrot_locallyConnected_metric
