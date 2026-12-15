/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedSignedPathLaplace
public import LeanPool.C187.C187BoundedPathLaplaceWeak

/-! The weak equation for the bounded signed path transform at the shifted form. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Y" => KatoEuclideanConfiguration L
local notation "ι" => (Fin L ⊕ Fin L)

attribute [local irreducible] configSignedPathLaplace configTerminalOccupationLaplace in
/-- At a discount above the norm bound of any bounded signed potential, the
actual continuous-path terminal transform satisfies the real weak equation.
The shifted form uses the forcing F + (B - W) u at free rate rate + B. -/
theorem bounded_configSignedPathLaplace_weak_form
    {W : X → ℝ} (hW : Measurable W) {B rate : ℝ} (hWbound : ∀ x, |W x| ≤ B)
    (hRate : B < rate) {F : X → ℝ≥0∞} (hF : Measurable F)
    {A : ℝ≥0∞} (hA : A ≠ ∞) (hFa : ∀ x, F x ≤ A) (hFint : (∫⁻ x, F x) ≠ ∞) :
    let e := katoEuclideanEquiv L
    let U := configSignedPathLaplace W F rate
    let u (x : Y) := (U (e.symm x)).toReal
    let g (x : Y) := (F (e.symm x) +
      ENNReal.ofReal (B - W (e.symm x)) * U (e.symm x)).toReal
    ∃ hu : MemLp u 2 volume, ∃ hg : MemLp g 2 volume, ∃ Du : ι → Y → ℝ,
      ∃ hDu : ∀ i, MemLp (Du i) 2 volume, HasWeakPartials u Du ∧
        ∀ {v : Y → ℝ} {Dv : ι → Y → ℝ} (hv : MemLp v 2 volume)
          (hDv : ∀ i, MemLp (Dv i) 2 volume) (_hWv : HasWeakPartials v Dv),
          freeMixedWeakForm (rate + B) hu hv hDu hDv = ⟪hg.toLp g, hv.toLp v⟫_ℝ := by
  intro e U u g
  let D (x : X) := ENNReal.ofReal (B - W x)
  have hD : Measurable D := (measurable_const.sub hW).ennreal_ofReal
  have hB : 0 ≤ B := (abs_nonneg (W 0)).trans (hWbound 0)
  have hQ : 0 < rate + B := add_pos_of_pos_of_nonneg (hB.trans_lt hRate) hB
  have hDb (x : X) : D x ≤ ENNReal.ofReal (2 * B) := by
    apply ENNReal.ofReal_le_ofReal
    have hx := (abs_le.mp (hWbound x)).1
    linarith
  have hsmall : ENNReal.ofReal (2 * B) * ENNReal.ofReal (rate + B)⁻¹ < 1 := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hB), ENNReal.ofReal_lt_one]
    simpa only [div_eq_mul_inv, one_mul] using
      ((div_lt_iff₀ hQ).mpr (show 2 * B < 1 * (rate + B) by linarith))
  have hPath : U = configTerminalOccupationLaplace D F (rate + B) :=
    funext (configSignedPathLaplace_eq_positive hW hWbound F rate)
  dsimp only [u, g]
  rw [hPath]
  exact bounded_configTerminalOccupationLaplace_weak_form hQ hD hF
    ENNReal.ofReal_ne_top hA hDb hFa hFint hsmall

end C187.PassB
