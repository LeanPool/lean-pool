/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Readout
meta import LeanPoolLinters.Challenge

/-! # Spin fractions from charge and face readings -/

challenge_pair

open LeanDirac (UniformCell2 uniformCell2Density)
open LeanEinstein.Stage1 LeanEinstein.V37Substrate
open C19Pauli C19Born C19Born.Angles

public theorem problem_unique_split :
    ∀ (u : Direction), u.dot u = 1 → ∀ v p m : UniformCell2,
      Split u v p m ↔ p = filter2 u 1 v ∧ m = filter2 u (-1) v :=
  _root_.C19Born.Angles.unique_split

public theorem problem_weights_from_action :
    ∀ (L : ℕ) [NeZero L] (v : UniformCell2), v ≠ 0 → ∀ u : Direction, u.dot u = 1 →
      let θ := angle (axis v) u
      let Q := actionCharge (rest L v)
      let plus := componentCharge L v u 1
      let minus := componentCharge L v u (-1)
      0 < Q ∧ plus + minus = Q ∧
      plus / Q = Real.cos (θ / 2) ^ 2 ∧ minus / Q = Real.sin (θ / 2) ^ 2 ∧
      ∀ b : Bool, cornerShare (rest L v) b u 1 = plus / Q ∧
                  cornerShare (rest L v) b u (-1) = minus / Q :=
  _root_.C19Born.Angles.weights_from_action

public theorem problem_all_steps :
    ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
      ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
      let f := run h (Live.flat v a c) (Live.flat v b d)
      FreelyEvolves h f ∧ ∀ n : ℕ,
        Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) =
          Live.turn a b / h * uniformCell2Density v ∧
        0 < Live.charge h (Live.read (f n)) (Live.read (f (n + 1))) ∧
        ∀ u : Direction, u.dot u = 1 →
          Live.fraction h (f n) (f (n + 1)) u 1 = Real.cos (angle (axis v) u / 2) ^ 2 ∧
          Live.fraction h (f n) (f (n + 1)) u (-1) = Real.sin (angle (axis v) u / 2) ^ 2 :=
  _root_.C19Born.Live.all_steps

public theorem problem_combined :
    ∀ (L : ℕ) [NeZero L] (u : Direction), u.dot u = 1 →
      ∃ p : C19Born.Field, ∀ {h : ℝ}, 0 < h → ∀ {v : UniformCell2}, v ≠ 0 →
        ∀ {a b : ℂ}, 0 < Live.turn a b → ∀ c d : C3,
        let f := run h (Live.flat v a c) (Live.flat v b d)
        let θ := angle (axis v) u
        let Q := actionCharge (rest L v)
        FreelyEvolves h f ∧ FreelyEvolves h (run h p (Optics.pulse v)) ∧
        Optics.pair h p v = (Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2) ∧
        Optics.pair h p v = (componentCharge L v u 1 / Q, componentCharge L v u (-1) / Q) ∧
        ∀ n : ℕ, Optics.pair h p v = (Live.fraction h (f n) (f (n + 1)) u 1,
          Live.fraction h (f n) (f (n + 1)) u (-1)) :=
  _root_.C19Born.Optics.combined
