/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Whisker
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Planar

/-! The Euler equality for a new outside band and the two signed realizations. -/
@[expose] public section

namespace IdentitySystem.Diagrams
open Monoid
variable {G : Type*} [Group G] {m : ℕ} {rows : Fin m → Row G m}

theorem whiskerRule (rows : Fin m → Row G m) : WhiskerRule rows := by
  intro D V _ _ _ M j n
  apply ((M.whiskerRibbon j n).planar_iff).mpr
  exact OAI.KervaireRibbon.planar_whisker _ _ _ M.fixed (M.ribbon.planar_iff.mp M.planar)

theorem Realized.conjGenerator {x : Word G m} (h : Realized rows x) (j : Fin m) :
    Realized rows (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹) := by
  simpa only [zpow_one] using h.conjLetter (whiskerRule rows) j 1 (Or.inl rfl)

theorem Realized.conjInverse {x : Word G m} (h : Realized rows x) (j : Fin m) :
    Realized rows ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j)) := by
  simpa only [zpow_neg, zpow_one, inv_inv] using
    h.conjLetter (whiskerRule rows) j (-1) (Or.inr rfl)

end IdentitySystem.Diagrams
