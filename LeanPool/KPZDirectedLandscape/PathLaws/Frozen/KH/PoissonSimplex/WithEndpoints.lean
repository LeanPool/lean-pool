/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Fin.Tuple.Basic

/-! # With endpoints -/

@[expose] public section

universe u

namespace PathLaws.Simplex

/-- Adjoin specified initial and terminal coordinates to a finite vector. -/
def withEndpoints {α : Type u} (k : ℕ) (x y : α) (v : Fin k → α) :
    Fin (k + 2) → α :=
  Fin.cons x (Fin.snoc v y)

end PathLaws.Simplex

end
