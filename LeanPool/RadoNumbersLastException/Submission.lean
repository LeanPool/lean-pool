/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RadoNumbersLastException.UpperHalf
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rado_last_exception :
    ∀ (k : Nat),
      3 ≤ k →
        (∀ (c : Nat),
            RadoNu.LowerHalf.cstar k < c →
              k % 2 = 1 ∨ c % 2 = 0 →
                (∀ (col : Nat → Bool),
                    ∃ (x : Nat),
                      ∃ (y : Nat),
                        ∃ (z : Nat),
                          (1 ≤ x ∧ x ≤ RadoNu.LowerHalf.LB c k) ∧
                            (1 ≤ y ∧ y ≤ RadoNu.LowerHalf.LB c k) ∧
                              (1 ≤ z ∧ z ≤ RadoNu.LowerHalf.LB c k) ∧
                                x + y + c = k * z ∧ col x = col y ∧ col y = col z) ∧
                  ∃ (col : Nat → Bool),
                    ∀ (x y z : Nat),
                      1 ≤ x →
                        x < RadoNu.LowerHalf.LB c k →
                          1 ≤ y →
                            y < RadoNu.LowerHalf.LB c k →
                              1 ≤ z →
                                z < RadoNu.LowerHalf.LB c k →
                                  x + y + c = k * z → ¬(col x = col y ∧ col y = col z)) ∧
          ∃ (col : Nat → Bool),
            ∀ (x y z : Nat),
              1 ≤ x →
                x ≤ RadoNu.LowerHalf.LB (RadoNu.LowerHalf.cstar k) k →
                  1 ≤ y →
                    y ≤ RadoNu.LowerHalf.LB (RadoNu.LowerHalf.cstar k) k →
                      1 ≤ z →
                        z ≤ RadoNu.LowerHalf.LB (RadoNu.LowerHalf.cstar k) k →
                          x + y + RadoNu.LowerHalf.cstar k = k * z →
                            ¬(col x = col y ∧ col y = col z) :=
  _root_.RadoNu.rado_last_exception

public theorem problem_rado_eq_LB :
    ∀ {k c : Nat},
      3 ≤ k →
        RadoNu.LowerHalf.cstar k < c →
          RadoNu.Valid c k → RadoNu.IsRado c k (RadoNu.LowerHalf.LB c k) :=
  _root_.RadoNu.rado_eq_LB

public theorem problem_not_forced_cstar :
    ∀ {k : Nat},
      3 ≤ k →
        ¬RadoNu.Forced (RadoNu.LowerHalf.cstar k) k
            (RadoNu.LowerHalf.LB (RadoNu.LowerHalf.cstar k) k) :=
  _root_.RadoNu.not_forced_cstar

public theorem problem_nu_iff :
    ∀ (k : Nat),
      3 ≤ k →
        ∀ (v : Nat),
          (∀ (c : Nat),
              v ≤ c → RadoNu.Valid c k → RadoNu.IsRado c k (RadoNu.LowerHalf.LB c k)) ↔
            RadoNu.LowerHalf.cstar k < v :=
  _root_.RadoNu.nu_iff

public theorem problem_nu_5_eq_66 :
    (∀ (c : Nat), 66 ≤ c → RadoNu.Valid c 5 → RadoNu.IsRado c 5 (RadoNu.LowerHalf.LB c 5)) ∧
      ¬∀ (c : Nat), 65 ≤ c → RadoNu.Valid c 5 → RadoNu.IsRado c 5 (RadoNu.LowerHalf.LB c 5) :=
  _root_.RadoNu.nu_5_eq_66
