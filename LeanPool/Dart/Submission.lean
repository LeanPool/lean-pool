/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Dart.Proofs.RingTheorems.T104
public import LeanPool.Dart.Proofs.RingTheorems.T123
public import LeanPool.Dart.Proofs.RingTheorems.T48
public import LeanPool.Dart.Proofs.RingTheorems.T77
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_T48.{u} :
    ∀ {R : Type u} [Ring R],
      (DartLean.P13 : (a : Type u) → [Ring a] → Prop) R →
        (DartLean.P52 : (a : Type u) → [Ring a] → Prop) R :=
  _root_.DartLean.T48

public theorem problem_T77.{u_1} :
    ∀ {R : Type u_1} [Ring R],
      (DartLean.P19 : (a : Type u_1) → [Ring a] → Prop) R ↔
        DartLean.P64.right R ∧ DartLean.P80.right R :=
  _root_.DartLean.T77

public theorem problem_T104.{u_1} :
    ∀ {R : Type u_1} [Ring R],
      DartLean.P82.left R ∨ DartLean.P82.right R →
        (DartLean.P45 : (a : Type u_1) → [Ring a] → Prop) R :=
  _root_.DartLean.T104

public theorem problem_T123.{u_1} :
    ∀ {R : Type u_1} [Ring R],
      (DartLean.P45 : (a : Type u_1) → [Ring a] → Prop) R →
        (DartLean.P27 : (a : Type u_1) → [Ring a] → Prop) R :=
  _root_.DartLean.T123
