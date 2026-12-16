/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.Statement
public import Mathlib.Data.Nat.Log

/-! Theorem 1.1(1) of Gupta's quasipolynomial manuscript gives quasipolynomial size
bounds and polylogarithmic rank and step in a 200-local group. -/

@[expose] public section
namespace BGT

/-- The local structure theorem with quasipolynomial bounds in the doubling parameter. -/
def Theorem11Quasipoly : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (Nat.clog 2 k)
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        A.card ≤ 2 ^ (u ^ quasipolyLossExponent) * P.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ quasipolyLossExponent) ∧ (A : Set G) ⊆ L.pair X P) ∧
        r ≤ u ^ quasipolyStructureExponent ∧ s ≤ u ^ quasipolyStructureExponent ∧
        C ≤ (2 : ℝ) ^ (u ^ quasipolyStructureExponent) ∧ CosetNormal L P r s C

end BGT
