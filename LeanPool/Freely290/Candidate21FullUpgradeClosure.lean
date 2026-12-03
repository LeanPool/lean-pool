/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21DeterminantCatalog

/-! # Candidate 21 full upgrade closure

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

/-- Classification only: universality of every target remains an explicit hypothesis. -/
theorem candidate21FullUpgradeClosure {Q : QuadraticForm ℤ M}
    (htargets :
      ∀ i : Fin 540,
        ∀ f : (Fin 4 → ℤ) →ₗ[ℤ] M,
          Q.comp f = (candidate21FullUpgradeQuadTarget i).toQuadraticForm' → Universal Q)
    (c : Candidate21FullUpgradeCode) (hc : Candidate21FullUpgradeValid c)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M) (hf : Q.comp f = candidate21FullUpgradeForm c) :
    Universal Q :=
  by
  obtain ⟨i, T, hT⟩ := Candidate21DeterminantCatalog.classify c hc
  have joined :
    Q.comp (f.comp T) =
      (cyclicEscalationMatrix 5 0 (-2) (-3) 23
          (Candidate21DeterminantCatalog.cross i)).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    exact
      (congrArg (fun P : QuadraticForm ℤ (Fin 4 → ℤ) ↦ P (T x)) hf).trans
        (congrArg (fun P : QuadraticForm ℤ (Fin 4 → ℤ) ↦ P x) hT)
  exact htargets i (f.comp T) joined

end Freely290
