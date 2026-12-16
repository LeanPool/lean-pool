/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log

/-! Generator rank of the global subgroup. The set witnessing the
volume and translate estimates is symmetric and closed under taking
commutators. The covering centers in the hypothesis are arbitrary. -/

@[expose] public section
namespace BGT
open scoped Pointwise commutatorElement

open Classical in
/-- All subgroups have at most r generators. -/
def AllSubgroupsRank (H : Type) [Group H] (r : ℕ) : Prop :=
  ∀ V : Subgroup H, ∃ Y : Finset H, Y.card ≤ r ∧ Subgroup.closure (Y : Set H) = V

open Classical in
/-- The first finite normal subgroup lies in the displayed set in
the fourth power. The larger one is the full torsion subgroup. -/
def Corollary12ModuloTorsion : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (Nat.clog 2 k)
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (V : Subgroup G) (I J : Subgroup V) (_ : I.Normal) (_ : J.Normal)
          (T : Finset G) (r : ℕ),
        1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ ∈ T) ∧
        T ^ (7 * u + 1) ⊆ A ^ 4 ∧ Subgroup.closure (T : Set G) = V ∧
        A.card ≤ 2 ^ (u ^ projectedRootDigitExponent) * T.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ projectedRootDigitExponent) ∧ A ⊆ X * T) ∧
        (A.image (QuotientGroup.mk (s := V))).card ≤ 2 ^ (u ^ projectedRootDigitExponent) ∧
        Finite I ∧ (I.map V.subtype : Set G) ⊆ T ∧ Group.IsNilpotent (V ⧸ I) ∧
        (∃ H : Subgroup V, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        I ≤ J ∧ Finite J ∧ (∀ x, x ∈ J ↔ IsOfFinOrder x) ∧
        2 ^ r ≤ k ^ 7 ∧ Subgroup.upperCentralSeries (V ⧸ J) r = ⊤ ∧ AllSubgroupsRank (V ⧸ J) r

open Classical in
/-- In a torsion-free ambient group the subgroup itself has
logarithmic class and logarithmic rank, including all its subgroups. -/
def Corollary12TorsionFree : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (Nat.clog 2 k)
    ∀ (G : Type) [Group G] [DecidableEq G], (∀ g : G, IsOfFinOrder g → g = 1) →
    ∀ A : Finset G, (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (V : Subgroup G) (T : Finset G) (r : ℕ),
        1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ ∈ T) ∧
        T ^ (7 * u + 1) ⊆ A ^ 4 ∧ Subgroup.closure (T : Set G) = V ∧
        A.card ≤ 2 ^ (u ^ projectedRootDigitExponent) * T.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ projectedRootDigitExponent) ∧ A ⊆ X * T) ∧
        (A.image (QuotientGroup.mk (s := V))).card ≤ 2 ^ (u ^ projectedRootDigitExponent) ∧
        2 ^ r ≤ k ^ 7 ∧ Subgroup.upperCentralSeries V r = ⊤ ∧ AllSubgroupsRank V r

end BGT
