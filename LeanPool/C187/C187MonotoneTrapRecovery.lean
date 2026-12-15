/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MonotoneFormLimit
public import LeanPool.C187.C187MonotoneFormSolutions
public import LeanPool.C187.C187TrapGraphProjection

/-! Recover the native signed oscillator weak solution after removing the trap clipping. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace C187.PassB

private theorem diagonal_le_source_of_convergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (hmono : ∀ y, Monotone (fun n => B n y y)) (f : E →L[ℝ] ℝ)
    (u : ℕ → E) (hsol : ∀ n y, B n (u n) y = f y) {x : E}
    (hx : Tendsto u atTop (𝓝 x)) (n : ℕ) : B n x x ≤ f x := by
  have hdiag : Continuous (fun y : E => B n y y) :=
    (B n).continuous.clm_apply continuous_id
  apply le_of_tendsto_of_tendsto (hdiag.continuousAt.tendsto.comp hx)
    (f.continuous.continuousAt.tendsto.comp hx)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hmono (u m) hm).trans_eq (hsol m (u m))

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "X" => Configuration N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "E" => oscillatorHilbertEraseTrap N M ωx ωy
local notation "J₀" => oscillatorHilbertState N M 0 0

/-- The increasing trap solutions converge to the given native weak solution
when the exact trapped form reads back on pairs of trapped states. -/
theorem tendsto_weakGraphSolutions_of_trapRecovery
    (B : ℕ → G₀ →L[ℝ] G₀ →L[ℝ] ℝ) (A : LinearMap.BilinForm ℝ G)
    (hSym : ∀ n x y, B n x y = B n y x)
    (hSymA : ∀ x y, A x y = A y x)
    {c : ℝ} (hc : 0 < c) (hLower : ∀ n x, c * ‖x‖ ^ 2 ≤ B n x x)
    (hMono : ∀ x, Monotone (fun n => B n x x))
    (hTrap : ∀ n x, B n x x - B 0 x x =
      ∫ a : X, min (oscillatorWeight ωx ωy a) n * (J₀ x a) ^ 2)
    (hDiag : ∀ y, Tendsto (fun n => B n (E y) (E y)) atTop (𝓝 (A y y)))
    (hInjective : ∀ {x y : G}, (∀ z, A x z = A y z) → x = y)
    (f : G₀ →L[ℝ] ℝ) (u : ℕ → G₀) (hsol : ∀ n y, B n (u n) y = f y)
    (v : G) (hv : ∀ y, A v y = f (E y)) :
    Tendsto u atTop (𝓝 (E v)) := by
  obtain ⟨x, hx⟩ := exists_tendsto_monotone_form_solutions B hSym hMono hc hLower f u hsol
  have hPSD (n : ℕ) (x : G₀) : 0 ≤ B n x x :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hLower n x)
  have hBound (n : ℕ) :
      (∫ a : X, min (oscillatorWeight ωx ωy a) n * (J₀ x a) ^ 2) ≤ f x := by
    rw [← hTrap]
    exact (sub_le_self _ (hPSD 0 x)).trans
      (diagonal_le_source_of_convergence B hMono f u hsol hx n)
  have hRestored := exists_oscillatorHilbertEraseTrap_eq_of_bounded_trap_integrals
    (ωx := ωx) (ωy := ωy) x hBound
  rcases hRestored with ⟨y, hy⟩
  have hyLim : Tendsto u atTop (𝓝 (E y)) := hy.symm ▸ hx
  have hL := monotone_form_limit_weak_solution E B A
    hSym hPSD hMono hSymA hDiag f u hsol y hyLim
  have hyp : y = v := hInjective (fun z => (hL z).trans (hv z).symm)
  exact hyp ▸ hyLim

end C187.PassB
