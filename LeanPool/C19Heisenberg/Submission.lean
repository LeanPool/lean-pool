/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Heisenberg.Spin
meta import LeanPoolLinters.Challenge

/-! # Sharp C19 uncertainty -/

challenge_pair

open C19Heisenberg LeanDirac Filter Topology

public theorem problem_unique_gain :
    ∀ (a : Axis) (P : C19Heisenberg.Field → C19Heisenberg.Field) (g : ℝ),
      ((∀ (f : C19Heisenberg.Field) (c : ℂ), P (fun x => f x + c) = P f) ∧
        P (fun x => 1 + Complex.I * (x a : ℂ)) 0 = 1 ∧
        ∀ f x, flux a f x = g * (star (f x) * P f x).re) ↔
      g = 12 ∧ P = momentum a :=
  _root_.C19Heisenberg.unique_gain

public theorem problem_four_component :
    ∀ (s : Finset Site) (F : SpinField) (_hoff : ∀ x ∉ s, F x = 0)
      (_hh : ∀ x ∉ s, ∀ d, F (shift d x) = 0) (_hn : 0 < intensity s F) (a : Axis),
      |1 - spinChange s F a / 24| / 2 ≤ width s F (position a) * width s F (momentum a) :=
  _root_.C19Heisenberg.four_component

public theorem problem_optimal :
    ∀ (a : Axis) (c : ℝ),
      (∀ p : ℕ → Packet, LongWave p → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, c - ε ≤ (p n).product a) ↔ c ≤ 1/2 :=
  _root_.C19Heisenberg.optimal

public theorem problem_dirac_sharp :
    ∀ (q : UniformCell2) (_hq : 0 < uniformCell2Density q) (a : ℕ → Axis),
      (∀ n, 0 < intensity (bells n).s (restPacket (bells n) q)) ∧
      Tendsto (fun n => |1 - spinChange (bells n).s (restPacket (bells n) q) (a n) / 24| / 2)
        atTop (𝓝 (1/2)) ∧
      Tendsto (fun n =>
        width (bells n).s (restPacket (bells n) q) (position (a n)) *
          width (bells n).s (restPacket (bells n) q) (momentum (a n))) atTop (𝓝 (1/2)) :=
  _root_.C19Heisenberg.dirac_sharp
