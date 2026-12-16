/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.QuasiRankStatement

/-! A joint global subgroup theorem. The only part left out of
the logarithmic rank bound is finite central torsion in the
nilpotent quotient. This file depends on Mathlib alone. -/

@[expose] public section
namespace BGT
open scoped Pointwise commutatorElement

open Classical in
/-- All rank estimates apply to all subgroups. The first kernel
lies in the generating ball, the second is precisely the inverse
image of central torsion, and the third consists of all torsion. -/
def Corollary12CentralRank : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (Nat.clog 2 k)
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (V : Subgroup G) (I L J : Subgroup V) (_ : I.Normal) (_ : L.Normal) (_ : J.Normal)
          (T : Finset G) (r d : ℕ),
        1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ ∈ T) ∧
        T ^ (7 * u + 1) ⊆ A ^ 4 ∧ Subgroup.closure (T : Set G) = V ∧
        A.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) * T.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) ∧ A ⊆ X * T) ∧
        (A.image (QuotientGroup.mk (s := V))).card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) ∧
        Finite I ∧ (I.map V.subtype : Set G) ⊆ T ∧
        (∃ H : Subgroup V, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        I ≤ L ∧ L ≤ J ∧ Finite L ∧ Finite J ∧
        (∀ x, x ∈ J ↔ IsOfFinOrder x) ∧
        (∀ x, x ∈ L ↔ x ∈ J ∧ QuotientGroup.mk' I x ∈ Subgroup.center (V ⧸ I)) ∧
        2 ^ r ≤ 2 * k ^ 7 ∧ Subgroup.upperCentralSeries (V ⧸ I) (r + 1) = ⊤ ∧
        AllSubgroupsRank ((V ⧸ I) ⧸ Subgroup.center (V ⧸ I)) r ∧
        2 ^ d ≤ k ^ 7 ∧ Subgroup.upperCentralSeries (V ⧸ J) d = ⊤ ∧ AllSubgroupsRank (V ⧸ J) d ∧
        2 ^ (r + d) ≤ 2 * k ^ 14 ∧ AllSubgroupsRank (V ⧸ L) (r + d)

end BGT
