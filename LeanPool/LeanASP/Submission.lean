/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Dependency
public import LeanPool.LeanASP.Modularity
public import LeanPool.LeanASP.StrongEquivalence
meta import LeanPoolLinters.Challenge

/-! # Executable answer set semantics -/

challenge_pair

open LeanASP

/-- Stable models are precisely the minimal models of their reduct. -/
public theorem minimal_reduct : ∀ {α : Type} [DecidableEq α] (P : Program α) (I : Interp α),
    IsStableModel P I ↔ Models (reduct P I) I ∧
      ∀ J : Interp α, (∀ x ∈ J, x ∈ I) → Models (reduct P I) J → ∀ x ∈ I, x ∈ J :=
  LeanASP.stable_iff_minimal_reduct

/-- For a tight program, satisfaction of the completion characterizes stable models. -/
public theorem tight_completion : ∀ {α : Type} [DecidableEq α]
    {P : Program α} {I : Interp α} {level : α → Nat},
    Tight P level → (∀ x ∈ I, x ∈ P.atoms) →
      (IsStableModel P I ↔ Sat I P.completion) :=
  LeanASP.stable_iff_sat_completion_of_tight

/-- Completion and the formulas for genuine positive loops characterize stability. -/
public theorem strict_loops : ∀ {α : Type} [DecidableEq α] {P : Program α} {I : Interp α},
    (∀ x ∈ I, x ∈ P.atoms) →
      (IsStableModel P I ↔
        Sat I P.completion ∧ ∀ L, IsLoopStrict P L → (P.loopFormula L).eval I = true) :=
  LeanASP.stable_iff_sat_completion_strictLoops

/-- The equilibrium models of the formula translation are the stable models. -/
public theorem equilibrium : ∀ {α : Type} [DecidableEq α] (P : Program α) (T : Interp α),
    IsEquilibrium P.toFormulas T ↔ IsStableModel P T :=
  LeanASP.equilibrium_iff_stable

/-- Strong equivalence is equivalence in here-and-there logic. -/
public theorem strong_equivalence : ∀ {α : Type} [DecidableEq α] (Γ Δ : List (Formula α)),
    StronglyEquiv Γ Δ ↔ HTEquiv Γ Δ :=
  LeanASP.stronglyEquiv_iff_htEquiv

/-- Splitting a normal program lets each part be solved separately. -/
public theorem splitting : ∀ {α : Type} [DecidableEq α] {P : Program α} {U : List α},
    Splits P U → ∀ I : Interp α,
      (IsStableModel P I ↔
        IsStableModel (bottomOf P U) (I.filter (fun x ↦ decide (x ∈ U))) ∧
          IsStableModel (evalTop P U (I.filter (fun x ↦ decide (x ∈ U))))
            (I.filter (fun x ↦ decide (x ∉ U)))) :=
  LeanASP.splitting_theorem
