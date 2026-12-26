/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.ExactSolution
public import LeanPool.ColumnGeometry.PlaneSolution
meta import LeanPoolLinters.Challenge

/-!
# Two sharp bounds on coordinate positions

The first problem asks for a common full-support witness. The second counts positions
in an affine span with repetitions of the same column allowed.
-/

challenge_pair

open LeanPool.ColumnGeometry Finset

public theorem problem_collision_extrema :
    open scoped Classical in
    (∀ (C : Code) [Fintype C] (_d : Module.finrank (ZMod 2) C = 8)
      (_w : ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28),
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1 : ℤ) else 0) ≤ 4 ∧ 67 ≤ (univ.filter fun x : C => weight x.val = 24).card) ∧
    ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧
      (∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28) ∧
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1 : ℤ) else 0) = 4 ∧
      ∀ [Fintype C], (univ.filter fun x : C => weight x.val = 24).card = 67 :=
  LeanPool.ColumnGeometry.collisionExtrema

public theorem problem_plane_maximum :
    IsGreatest {k : ℕ | ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ AllowedWeights C ∧
      ∃ (a b d : Position) (S : Finset Position), S.card = k ∧
        ∀ x : C, x.val b = x.val a → x.val d = x.val a →
          ∀ j ∈ S, x.val j = x.val a} 6 :=
  LeanPool.ColumnGeometry.planeMaximum
