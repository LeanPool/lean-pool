/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Sym2

/-! # Edge weights induced by a symmetric matrix -/

@[expose] public section

namespace SidorenkoCases

/-- Evaluate a symmetric weight matrix on the endpoints of an edge. -/
def evalEdgeM {V : Type*} {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (φ : V → Fin N) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => M (φ u) (φ v), fun u v => hMsym (φ u) (φ v)⟩ e

end SidorenkoCases
