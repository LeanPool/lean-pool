/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ProperTimes
public import LeanPool.FiniteStateNormality.Agafonov.ResidualClasses

/-!
# Kamae Weiss Source
-/

@[expose] public section

open scoped ENNReal

namespace Agafonov

/-- The 1975 binary statement in quotient-class and selected-position notation.
The equivalence below checks its representation; `kamae_weiss_source` proves it. -/
def KamaeWeissSourceTheorem : Prop :=
  ∀ S : List (Fin 2) → Prop, (selectedResidualClasses S).Finite →
    ∀ x : ℕ → Fin 2, IsNormal x →
      ∀ h : (languageSelector S).InfiniteOutput x,
        Filter.limsup (Selector.selectedIndexRatio h) Filter.atTop < ∞ →
        IsNormal (Selector.selectedStream h)

/-- The project's target is equivalent to the source's finite selected quotient and
finite upper selected-index ratio formulation, for every normal input. -/
theorem kamaeWeissTheorem_iff_source : KamaeWeissTheorem ↔ KamaeWeissSourceTheorem := by
  constructor
  · intro h S hS x hx hI hp
    exact h S ((finiteSelectedResiduals_iff_finite_classes S).mpr hS)
      x (Selector.selectedStream hI) hx
      ((Selector.properOutput_iff_limsup_selectedIndexRatio hI).mpr hp)
      (Selector.produces_selectedStream hI)
  · intro h S hS x y hx hp hy
    let hI := hp.infiniteOutput
    have hn := h S ((finiteSelectedResiduals_iff_finite_classes S).mp hS) x hx hI
      ((Selector.properOutput_iff_limsup_selectedIndexRatio hI).mp hp)
    have he := (Selector.produces_selectedStream hI).unique hy hI
    exact he ▸ hn

end Agafonov
