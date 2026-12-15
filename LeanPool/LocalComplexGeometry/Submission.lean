/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LocalComplexGeometry.Palomar
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_localAnalyticNullstellensatz :
    ∀ {n s : ℕ} {f : Fin s → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ},
      (∀ (i : Fin s), AnalyticAt ℂ (f i) 0) →
        AnalyticAt ℂ g 0 →
          (∀ᶠ (x : Fin n → ℂ) in nhds 0, (∀ (i : Fin s), f i x = 0) → g x = 0) →
            ∃ (N : ℕ),
              0 < N ∧
                ∃ (h : Fin s → (Fin n → ℂ) → ℂ),
                  (∀ (i : Fin s), AnalyticAt ℂ (h i) 0) ∧
                    (nhds 0).EventuallyEq (β := ℂ) (fun (x : Fin n → ℂ) ↦ g x ^ N)
                      fun (x : Fin n → ℂ) ↦ ∑ i : Fin s, h i x * f i x :=
  _root_.LocalComplexGeometry.localAnalyticNullstellensatz
