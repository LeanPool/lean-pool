/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.SpatialRate
meta import LeanPoolLinters.Challenge

/-! # Fractional Talbot revivals on a cubic lattice -/

challenge_pair

open C19Talbot C19SpeedLimit C19Wigner Complex

/-- Reduced odd fractions have equal nonzero Gauss weights in magnitude. -/
public theorem problem_gaussWeight_odd_normSq :
    ∀ {p : ℤ} {q : ℕ} [NeZero q]
    (_ : IsCoprime p (q : ℤ)) (_ : Odd q) (r : ZMod q),
    normSq (gaussWeight p q r) = (q : ℝ)⁻¹ :=
  C19Talbot.gaussWeight_odd_normSq

/-- Reduced even fractions have a parity rule for their Gauss weights. -/
public theorem problem_gaussWeight_even_normSq :
    ∀ {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (_ : IsCoprime p ((2 * k : ℕ) : ℤ)) (r : ZMod (2 * k)),
    normSq (gaussWeight p (2 * k) r) =
      if r.val % 2 = k % 2 then 2 / ((2 * k : ℕ) : ℝ) else 0 :=
  C19Talbot.gaussWeight_even_normSq

/-- Exactly half the residues have nonzero weight for reduced even denominators. -/
public theorem problem_even_nonzero_weight_count :
    ∀ {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (_ : IsCoprime p ((2 * k : ℕ) : ℤ)),
    Nat.card {r : ZMod (2 * k) // gaussWeight p (2 * k) r ≠ 0} = k :=
  C19Talbot.even_nonzero_weight_count

/-- Actual committed ticks approach the three-dimensional rational revival at quadratic grid
rate. -/
public theorem problem_native_spatial_rational_revival :
    ∀ {ι : Type*} [Fintype ι] {h : ℝ} (_ : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (p : ℤ) (_ : 0 ≤ p) (q : ℕ) [NeZero q],
    let T := (p : ℝ) / q * revivalTime h
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : IntegerMode),
      ‖spatialEnvelope L h m a (atTick h (gridSpacing L) T) j x -
        (∑ r : Fin 3 → ZMod q, (∏ d, gaussWeight p q (r d)) *
          spatialInitial m a (spatialSample L x + fun d => translateBy q (r d)))‖ ≤
        packetRateCap h T m a * gridSpacing L^2 :=
  C19Talbot.native_spatial_rational_revival

/-- Actual committed ticks approach the eight quarter-revival translates at quadratic grid
rate. -/
public theorem problem_native_spatial_quarter_revival :
    ∀ {ι : Type*} [Fintype ι] {h : ℝ} (_ : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ),
    let T := (1/4 : ℝ) * revivalTime h
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : IntegerMode),
      ‖spatialEnvelope L h m a (atTick h (gridSpacing L) T) j x -
        (∑ r : Fin 3 → Bool, (∏ d, quarterAxisWeight (r d)) *
          spatialInitial m a (spatialSample L x + fun d => quarterAxisShift (r d)))‖ ≤
        packetRateCap h T m a * gridSpacing L^2 :=
  C19Talbot.native_spatial_quarter_revival
