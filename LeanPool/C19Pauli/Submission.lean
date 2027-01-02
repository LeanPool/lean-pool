/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Measured
public import LeanPool.C19Pauli.TauCetiComparison
public import LeanPool.C19Pauli.MathlibHilbertComparison
meta import LeanPoolLinters.Challenge

/-! # Sharp cubical spin uncertainty -/

challenge_pair

open LeanDirac C19Heisenberg C19Pauli

public theorem problem_optimal_factor :
    ∀ (p : Packet) (r : ℝ),
      (∀ (F : SpinField), 0 < intensity p.s F →
        ∀ a b c, Cyclic a b c → r * |avg p F c| ≤ sigma p F a * sigma p F b) ↔
      r ≤ 1/2 :=
  _root_.C19Pauli.optimal_factor

public theorem problem_corner_action :
    ∀ {L : ℕ} [NeZero L] (q : PeriodicCubicMomentum L → UniformCell2) (_hq : ∃ k, q k ≠ 0)
      (b : Bool) (u : Direction) (_hu : u.dot u = 1),
      (∀ r : ℝ, r ^ 2 = 1 →
        cornerShare q b u r = raw q u r / actionCharge q ∧
        0 ≤ cornerShare q b u r ∧ cornerShare q b u r ≤ 1) ∧
      cornerShare q b u 1 + cornerShare q b u (-1) = 1 ∧
      cornerShare q b u 1 * cornerShare q b u (-1) = measuredVariance q u :=
  _root_.C19Pauli.corner_action

public theorem problem_action_gap :
    ∀ {L : ℕ} [NeZero L] (q : PeriodicCubicMomentum L → UniformCell2) (_hq : ∃ k, q k ≠ 0)
      (u v : Direction) (_hu : u.dot u = 1) (_hv : v.dot v = 1),
      measuredVariance q u * measuredVariance q v -
        (u.dot v / 4 - reading q u * reading q v)^2 - ((u.cross v).dot (polarization q) / 2)^2 =
        (u.cross v).dot (u.cross v) * (1 - 4 * (polarization q).dot (polarization q)) / 16 :=
  _root_.C19Pauli.action_gap

public theorem problem_action_uncertainty :
    ∀ {L : ℕ} [NeZero L] (q : PeriodicCubicMomentum L → UniformCell2) (_hq : ∃ k, q k ≠ 0)
      (u v : Direction) (_hu : u.dot u = 1) (_hv : v.dot v = 1),
      |(u.cross v).dot (polarization q)| / 2 ≤
        Real.sqrt (measuredVariance q u) * Real.sqrt (measuredVariance q v) :=
  _root_.C19Pauli.action_uncertainty

public theorem problem_corner_sum :
    ∀ {L : ℕ} [NeZero L] (q : PeriodicCubicMomentum L → UniformCell2)
      (_hq : ∃ k, q k ≠ 0) (b : Bool),
      let term := fun a => cornerShare q b (axisDir a) 1 * cornerShare q b (axisDir a) (-1)
      1/2 ≤ term 0 + term 1 + term 2 :=
  _root_.C19Pauli.corner_sum

public theorem problem_action_sharp :
    ∀ (L : ℕ) [NeZero L] (i : Fin 2),
      let a := prepared L i
      reading a (axisDir 0) = (if i = 0 then -1/2 else 1/2 : ℝ) ∧
      measuredVariance a (axisDir 0) + measuredVariance a (axisDir 1) +
        measuredVariance a (axisDir 2) = 1/2 :=
  _root_.C19Pauli.action_sharp


open LeanDirac C19Pauli Complex Matrix C19Pauli.TauCetiComparison

public theorem problem_generator_eq :
    ∀ (u : Direction),
      nativeGenerator u = TauCeti.pauli (coordinates u) :=
  _root_.C19Pauli.TauCetiComparison.generator_eq

public theorem problem_both_native_blocks :
    ∀ (u : Direction) (z : CubicalCell4),
      top (along u z) = (fun j => (1 / 2 : ℂ) *
      (TauCeti.pauli (coordinates u)).mulVec (top z) j) ∧
    bot (along u z) = (fun j => (1 / 2 : ℂ) *
      (TauCeti.pauli (coordinates u)).mulVec (bot z) j) :=
  _root_.C19Pauli.TauCetiComparison.both_native_blocks

public theorem problem_native_product :
    ∀ (u v : Direction),
      nativeGenerator u * nativeGenerator v =
      (u.dot v : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • nativeGenerator (u.cross v) :=
  _root_.C19Pauli.TauCetiComparison.native_product

public theorem problem_native_commutator :
    ∀ (u v : Direction),
      nativeGenerator u * nativeGenerator v - nativeGenerator v * nativeGenerator u =
      (2 * I) • nativeGenerator (u.cross v) :=
  _root_.C19Pauli.TauCetiComparison.native_commutator

public theorem problem_native_determinant :
    ∀ (u : Direction),
      (nativeGenerator u).det = -((u.dot u : ℝ) : ℂ) :=
  _root_.C19Pauli.TauCetiComparison.native_determinant

public theorem problem_native_range :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
      (∃ u : Direction, nativeGenerator u = A) ↔ A.IsHermitian ∧ A.trace = 0 :=
  _root_.C19Pauli.TauCetiComparison.native_range

public theorem problem_both_native_projections :
    ∀ (u : Direction) (r : ℝ) (z : CubicalCell4),
      top (projectSpin u r z) = importedProjection u r (top z) ∧
    bot (projectSpin u r z) = importedProjection u r (bot z) :=
  _root_.C19Pauli.TauCetiComparison.both_native_projections

public theorem problem_projected_weight :
    ∀ (u : Direction) (r m E x y z : ℝ) (v : UniformCell2),
      nativeWeight u r m E x y z v =
      positiveFrequencyScale m E ^ 2 * uniformCell2Density (importedProjection u r v) +
      positiveFrequencyRatio m E ^ 2 *
        uniformCell2Density (importedProjection u r (positivePauliSpatial x y z v)) :=
  _root_.C19Pauli.TauCetiComparison.projected_weight

public theorem problem_crossed_axis_witness :
    uniformCell2Density (importedProjection (axisDir 2) 1 (basis 0)) = 1 / 2 ∧
    uniformCell2Density (importedProjection (axisDir 2) (-1) (basis 0)) = 1 / 2 :=
  _root_.C19Pauli.TauCetiComparison.crossed_axis_witness



open LeanDirac C19Pauli Complex Matrix C19Pauli.TauCetiComparison C19Pauli.MathlibHilbertComparison
open scoped InnerProductSpace

public theorem problem_independent_pauli_adjoint :
    ∀ (u : Direction),
      (TauCeti.pauli (coordinates u)).toEuclideanLin.adjoint =
      (TauCeti.pauli (coordinates u)).toEuclideanLin :=
  _root_.C19Pauli.MathlibHilbertComparison.independent_pauli_adjoint

public theorem problem_both_hilbert_blocks :
    ∀ (u : Direction) (v : CubicalCell4),
      spinOperator u (readInput (top v)) = readInput (top (along u v)) ∧
    spinOperator u (readInput (bot v)) = readInput (bot (along u v)) :=
  _root_.C19Pauli.MathlibHilbertComparison.both_hilbert_blocks

public theorem problem_both_hilbert_projections :
    ∀ (u : Direction) (r : ℝ) (v : CubicalCell4),
      projectionOperator u r (readInput (top v)) = readInput (top (projectSpin u r v)) ∧
    projectionOperator u r (readInput (bot v)) = readInput (bot (projectSpin u r v)) :=
  _root_.C19Pauli.MathlibHilbertComparison.both_hilbert_projections

public theorem problem_hilbert_operator_weights :
    ∀ (u : Direction) (r m E x y z : ℝ) (v : UniformCell2),
      nativeWeight u r m E x y z v =
      positiveFrequencyScale m E ^ 2 * ‖projectionOperator u r (readInput v)‖ ^ 2 +
      positiveFrequencyRatio m E ^ 2 *
        ‖projectionOperator u r (readInput (positivePauliSpatial x y z v))‖ ^ 2 :=
  _root_.C19Pauli.MathlibHilbertComparison.hilbert_operator_weights

public theorem problem_hilbert_complementary_pair :
    ∀ (u : Direction) (v : UniformCell2),
      projectionOperator u 1 (readInput v) + projectionOperator u (-1) (readInput v) =
      readInput v :=
  _root_.C19Pauli.MathlibHilbertComparison.hilbert_complementary_pair

public theorem problem_hilbert_nonzero_projection_witness :
    ‖projectionOperator (axisDir 2) 1 (readInput (basis 0))‖ ^ 2 = 1 / 2 ∧
    ‖projectionOperator (axisDir 2) (-1) (readInput (basis 0))‖ ^ 2 = 1 / 2 :=
  _root_.C19Pauli.MathlibHilbertComparison.hilbert_nonzero_projection_witness
