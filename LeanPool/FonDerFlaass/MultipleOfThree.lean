/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordCore
public import LeanPool.FonDerFlaass.MultipleOfThree.Clone
public import LeanPool.FonDerFlaass.MultipleOfThree.Ferrers
public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalFrozen

/-! # Multiple Of Three -/

@[expose] public section

theorem Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture : (by
  classical
  exact
    ∀ (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop),
      (∀ u, ¬ Γ u u) →
      (∀ u v, Γ u v → ¬ Γ v u) →
      (¬ ∃ a b c d : Fin (3 * n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) →
      let FDF : Finset (Finset (Fin (3 * n))) :=
        ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      2 * FDF.card ≤ n ^ 2 * (5 * n - 3)) := by
  apply Fdf.frozen_from_ineq
  intro V S G n ho hc hs
  refine Fdf.coord_complete ?_ S G n ho hc hs
  intro R A B r hR hclean hd hr ha hb
  exact Fdf.qsum_clone_bounds A B r hR hclean hd hr ha hb
    (fun R' hor hcl hzero => Fdf.qsum_ferrers R' A B r hor hcl hd hr ha hb hzero)
