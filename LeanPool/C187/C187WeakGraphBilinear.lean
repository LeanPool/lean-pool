/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalWeakResolvent
import all LeanPool.C187.C187PhysicalWeakResolvent

/-! Bilinear solver interfaces reused for bounded physical cutoffs. -/

@[expose] public section

open scoped InnerProductSpace

namespace C187.PassB

/-- The linear coordinate-derivative map from the oscillator graph to real L². -/
noncomputable def weakGraphDerivative {N M : ℕ} {ωx ωy : ℝ}
    (i : Fin (N + M) × Fin 2) :
    oscillatorHilbertGraph N M ωx ωy →ₗ[ℝ] ConfigurationL2 N M where
  toFun z := z.val.snd.fst i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real inner product pulled back through a linear map. -/
noncomputable abbrev weakGraphInnerPull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (j : E →ₗ[ℝ] F) :
    LinearMap.BilinForm ℝ E := (innerₗ F).compl₁₂ j j

theorem weakGraphInnerPull_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (j : E →ₗ[ℝ] F) (x y : E) :
    weakGraphInnerPull j x y = ⟪j x, j y⟫_ℝ := rfl

theorem weakGraphBilin_bound_of_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : LinearMap.BilinForm ℝ E) {c : ℝ} (hSym : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) (hbound : ∀ x, B x x ≤ c * ‖x‖ ^ 2) (x y : E) :
    ‖B x y‖ ≤ c * ‖x‖ * ‖y‖ := bilin_bound_of_diag B hSym hpos hbound x y

theorem exists_weakGraphBilin_solver {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : X →L[ℝ] X →L[ℝ] ℝ} (hB : IsCoercive B) (J : X →L[ℝ] H) :
    ∃ S : H →L[ℝ] X, ∀ f : H, (∀ y, B (S f) y = ⟪f, J y⟫_ℝ) :=
  (solve_coercive_bilin hB J).imp fun _ h f => (h f).1

end C187.PassB

end
