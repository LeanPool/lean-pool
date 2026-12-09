/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Magma1518.Family
public import LeanPool.Magma1518.OneGenerated
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_table :
    ∀ {G : Type} (op : G → G → G),
      Magma1518.Law1518 op →
        Magma1518.Law3862 op →
          ∀ (x u v : G), Magma1518.inT op x u → Magma1518.inT op x v → op u v = op v v :=
  _root_.Magma1518.table

public theorem problem_cube :
    ∀ {G : Type} (op : G → G → G),
      Magma1518.Law1518 op →
        Magma1518.Law3862 op →
          ∀ (x : G), op (op (op x x) (op x x)) (op (op x x) (op x x)) = x :=
  _root_.Magma1518.cube

public theorem problem_words_in_T :
    ∀ {G : Type} (op : G → G → G),
      Magma1518.Law1518 op →
        Magma1518.Law3862 op →
          ∀ (x : G) (w : Magma1518.W), Magma1518.inT op x (Magma1518.ev op x w) :=
  _root_.Magma1518.words_in_T

public theorem problem_one_or_three :
    ∀ {G : Type} (op : G → G → G),
      Magma1518.Law1518 op →
        Magma1518.Law3862 op →
          ∀ (x : G),
            op x x = x ∧ op (op x x) (op x x) = x ∨
              op x x ≠ x ∧ op (op x x) (op x x) ≠ x ∧ op (op x x) (op x x) ≠ op x x :=
  _root_.Magma1518.one_or_three

public theorem problem_family_members :
    (Magma1518.Law1518 Magma1518.F5.op ∧
        ¬Magma1518.Law47 Magma1518.F5.op ∧
          ¬Magma1518.Law614 Magma1518.F5.op ∧
            ¬Magma1518.Law817 Magma1518.F5.op ∧ ¬Magma1518.Law3862 Magma1518.F5.op) ∧
      Magma1518.Law1518 Magma1518.F13.op ∧
        ¬Magma1518.Law47 Magma1518.F13.op ∧
          ¬Magma1518.Law614 Magma1518.F13.op ∧
            ¬Magma1518.Law817 Magma1518.F13.op ∧ ¬Magma1518.Law3862 Magma1518.F13.op :=
  _root_.Magma1518.family_members
