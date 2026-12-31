/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Approaches face interval -/

@[expose] public section

open LPPDifferentiability Filter
open scoped Topology

namespace LPP.Busemann

/-- GRS arXiv:1510.00860v2, (3.8): escaping endpoints whose normalized
horizontal coordinates have limit inferior and superior inside the face
interval. Only finitely many early terms can have zero level. -/
def approachesFaceInterval (v : ℕ → ℕ × ℕ)
    (left right : InteriorDirection) : Prop :=
  Tendsto (fun n => (v n).1 + (v n).2) atTop atTop ∧
  (left.val.1 : ℝ) ≤
    liminf (fun n : ℕ =>
      ((v n).1 : ℝ) / (((v n).1 + (v n).2 : ℕ) : ℝ)) atTop ∧
  limsup (fun n : ℕ =>
      ((v n).1 : ℝ) / (((v n).1 + (v n).2 : ℕ) : ℝ)) atTop ≤
    (right.val.1 : ℝ)

end LPP.Busemann
