/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Memory
public import LeanPool.C19Born.Trials
meta import LeanPoolLinters.Challenge

/-! # Spin fractions from charge and face readings -/

challenge_pair

open LeanDirac (UniformCell2 uniformCell2Density)
open LeanEinstein.Stage1 LeanEinstein.V37Substrate
open C19Pauli C19Born C19Born.Angles Filter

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

public theorem problem_symmetry_iff :
    ∀ {h : ℝ} {f : ℕ → C19Born.Field}, FreelyEvolves h f → ∀ k : ℕ,
      (Memory.swap (f k) = f k ∧ Memory.swap (f (k + 1)) = f (k + 1)) ↔
      (Memory.swap (f 0) = f 0 ∧ Memory.swap (f 1) = f 1) :=
  _root_.C19Born.Memory.symmetry_iff

public theorem problem_two_contacts :
    ∀ (a d : ℝ) (b c z w t : ℂ), w ≠ 0 → t ≠ 0 →
      ∀ {read : Memory.Read}, Memory.FairLabels read →
      ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
        let p := lab a b z
        let q := lab d c w
        let f := run h (Memory.mark p t) q
        let firstOff := run h (Memory.mark p t) (lab d c 0)
        let secondOff := run h p q
        FreelyEvolves h f ∧
        (f 2).psi arm 0 ≠ (firstOff 2).psi arm 0 ∧
        (f 2).psi arm = (secondOff 2).psi arm ∧
        (f 2).chi = (secondOff 2).chi ∧
        (f 3).psi arm 0 ≠ (secondOff 3).psi arm 0 ∧
        (∀ k n, run h (f k) (f (k + 1)) n = f (k + n)) ∧
        (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
        (∀ n, read f n = none) ∧ ∀ side N, Memory.counts read f side N = 0 :=
  _root_.C19Born.Memory.two_contacts

public theorem problem_equal_weights_no_wins :
    ∀ (a d : ℝ) (b c z w t : ℂ), w ≠ 0 → t ≠ 0 → ∀ sample : ℕ → ℕ,
      ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
        let p := lab a b z
        let q := lab d c w
        let f := run h (Memory.mark p t) q
        FreelyEvolves h f ∧
        (∀ r : ℝ, r ^ 2 = 1 → strength (f 1) 0 r = Complex.normSq w / 2) ∧
        0 < Complex.normSq w / 2 ∧
        (f 2).psi arm 0 ≠ (run h (Memory.mark p t) (lab d c 0) 2).psi arm 0 ∧
        (f 3).psi arm 0 ≠ (run h p q 3).psi arm 0 ∧
        (∀ n, Memory.stronger sample f n = none) ∧
        ∀ side N, Memory.counts (Memory.stronger sample) f side N = 0 :=
  _root_.C19Born.Memory.equal_weights_no_wins

public theorem problem_no_universal_half :
    ∀ (h : ℝ) (p q : ℂ → C19Born.Field) (read : (ℕ → C19Born.Field) → Bool),
      ∃ z : ℕ → ℂ, Function.Injective z ∧ (∀ n, Complex.normSq (z n) = 1) ∧
        (∀ n, FreelyEvolves h (run h (p (z n)) (q (z n)))) ∧
        ¬ Tendsto (C19Born.rate fun n => read (run h (p (z n)) (q (z n)))) atTop (nhds (1 / 2)) :=
  _root_.C19Born.no_universal_half
