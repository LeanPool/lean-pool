/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TuttePath.PathTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_path_theorem.{u_1} :
    ∀ {α : Type u_1} (M : Matroid α) [M.Finite],
      TutteFormalization.Connected M →
        ∀ (Γ : Set (Set α)),
          TutteFormalization.ModularCut M Γ →
            ∀ (F : Set α),
              TutteFormalization.Indecomposable M F →
                F ≠ M.E →
                  ∀ (X Y : Set α),
                    TutteFormalization.IsHyperplane M X →
                      TutteFormalization.IsHyperplane M Y →
                        F ⊆ X →
                          F ⊆ Y →
                            X ∉ Γ →
                              Y ∉ Γ →
                                ∃ (p : TutteFormalization.TuttePath M),
                                  p.origin = X ∧ p.terminus = Y ∧ p.On F ∧ p.Off Γ :=
  _root_.TutteFormalization.path_theorem
