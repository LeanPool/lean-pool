/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Measured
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
