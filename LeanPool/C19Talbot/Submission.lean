/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.SpatialRate
public import LeanPool.C19Talbot.TauCetiGaussPhase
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

open C19Talbot C19SpeedLimit C19Wigner Complex TauCeti.FiniteQuadraticModule

public theorem problem_tau_completed_square_center :
    ∀ {p : ℤ} {q : ℕ}
    (_ : IsCoprime p (q : ℤ)) (_ : Odd q) (r : ZMod q),
      ∃! b : ZMod q, (2 : ZMod q) * (p : ZMod q) * b = r :=
  _root_.C19Talbot.tau_completed_square_center

public theorem problem_tau_odd_native_weight_phase :
    ∀ {p : ℤ} {q : ℕ} [NeZero q]
    (_ : IsCoprime p (q : ℤ)) (hq : Odd q) (r b : ZMod q)
    (_ : (2 : ZMod q) * (p : ZMod q) * b = r),
      gaussWeight p q r = (q : ℂ)⁻¹ *
      ((Real.sqrt q : ℂ) * TauCeti.expCircle
        (ZMod.toRatAddCircle 8 (oddCyclic q hq (2*p)).gaussSign) *
          ZMod.stdAddChar (-(p : ZMod q)*b^2)) :=
  _root_.C19Talbot.tau_odd_native_weight_phase

public theorem problem_tau_third_native_phase :
    gaussWeight 1 3 1 = (3 : ℂ)⁻¹ *
      ((Real.sqrt 3 : ℂ) * TauCeti.expCircle
        (ZMod.toRatAddCircle 8 (oddCyclic 3 (by decide) 2).gaussSign) *
          ZMod.stdAddChar (-(1 : ZMod 3)*(2 : ZMod 3)^2)) ∧
    0 < normSq (gaussWeight 1 3 1) :=
  _root_.C19Talbot.tau_third_native_phase

public theorem problem_native_tau_odd_gauss_revival :
    ∀ {ι : Type*} [Fintype ι] {h : ℝ}
    (_ : StableBand h) (m : ι → ℤ) (a : ι → ℂ) (p : ℤ) (_ : 0 ≤ p)
    (q : ℕ) [NeZero q] (_ : IsCoprime p (q : ℤ)) (hq : Odd q)
    {ε : ℝ} (_ : 0 < ε),
      ∃ b : ZMod q → ZMod q, (∀ r, (2 : ZMod q)*(p : ZMod q)*b r = r) ∧
      ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : ℤ),
        ‖nativeEnvelope L h m a
          (atTick h (gridSpacing L) ((p : ℝ) / q * revivalTime h)) j x -
          (∑ r : ZMod q, ((q : ℂ)⁻¹ *
            ((Real.sqrt q : ℂ) * TauCeti.expCircle
              (ZMod.toRatAddCircle 8 (oddCyclic q hq (2*p)).gaussSign) *
                ZMod.stdAddChar (-(p : ZMod q)*(b r)^2))) *
            initialPacket m a (gridSpacing L * x + translateBy q r))‖ < ε :=
  _root_.C19Talbot.native_tau_odd_gauss_revival

public theorem problem_native_tau_odd_spatial_revival :
    ∀ {ι : Type*} [Fintype ι] {h : ℝ}
    (_ : StableBand h) (m : ι → IntegerMode) (a : ι → ℂ) (p : ℤ) (_ : 0 ≤ p)
    (q : ℕ) [NeZero q] (_ : IsCoprime p (q : ℤ)) (hq : Odd q),
      let T := (p : ℝ) / q * revivalTime h
    ∃ b : ZMod q → ZMod q, (∀ r, (2 : ZMod q)*(p : ZMod q)*b r = r) ∧
      ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : IntegerMode),
        ‖spatialEnvelope L h m a (atTick h (gridSpacing L) T) j x -
          (∑ r : Fin 3 → ZMod q, (∏ d, (q : ℂ)⁻¹ *
            ((Real.sqrt q : ℂ) * TauCeti.expCircle
              (ZMod.toRatAddCircle 8 (oddCyclic q hq (2*p)).gaussSign) *
                ZMod.stdAddChar (-(p : ZMod q)*(b (r d))^2))) *
            spatialInitial m a (spatialSample L x + fun d => translateBy q (r d)))‖ ≤
          packetRateCap h T m a * gridSpacing L^2 :=
  _root_.C19Talbot.native_tau_odd_spatial_revival
