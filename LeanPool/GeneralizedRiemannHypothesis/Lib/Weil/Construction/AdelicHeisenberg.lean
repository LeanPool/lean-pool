/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.NumberTheory.UpsilonValues
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdeleSelfDual
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.ElementOfMatrix

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Adelic vacuum function and Heisenberg cocycle of the standard hermitian form. -/

@[expose] public section

namespace GRH

open Matrix Real WeilData

/-- The vacuum on adelic vectors: exp(−π ∑_{i,τ} Im(τj)|x_{i,τ}|²) times ψ_f(½c₀j x_f*x_f) if
the finite part x_f lies in αÔ^n, and 0 otherwise. -/
noncomputable def vacuumFn {E} [Field E] [CMType E]
  [WeilData E] {n} [Fintype n] (x : n → 𝔸 E) := (-∑ i, ∑ w, π * (Φ w j).im * ‖(x i).1 w‖ ^ 2).exp *
  ite (∀ i, α⁻¹.val * (x i).2 ∈ Ô E) (ψf E ((traceOne * j / 2 : E) * ∑ i, star (x i).2 *
      (x i).2)).val 0

/-- The Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½j h(y,x)), h being the
standard hermitian form of signs s. -/
noncomputable def adelicHeis E [Field E] [CMType E]
    [WeilData E] {n} [Fintype n] (s : n → ℤˣ) : Heisenberg (n → 𝔸 E) := by refine ⟨fun x y ↦
  stdAddChar E (toAdele (j / 2) * star y ⬝ᵥ stdForm E s *ᵥ x), ?_, ?_, fun x ↦
  stdAddChar_half (_ : 𝔸 E) ▸ ?_, ?_, .subtypeVal (by fun_prop)⟩ <;> simp [mul_add, neg_div,
  AddChar.map_add_eq_mul, ← star_dotProduct, star_mulVec_dotProduct, Circle.norm_coe]

end GRH
