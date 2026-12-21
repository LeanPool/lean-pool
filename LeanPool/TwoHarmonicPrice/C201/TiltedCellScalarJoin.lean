/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201.TiltedCellSpike
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Tilted Cell Scalar Join -/

@[expose] public section

noncomputable section

namespace C201.TiltedCell

/-- The actual state attached to a scalar mode solution and its first derivative. -/
def scalarState (m : ℝ) (f f₁ g : ℝ → ℂ) (t : ℝ) : State :=
  (f t, (m : ℂ) * f₁ t, g t)

/-- A genuine solution of the scalar second-order mode equation supplies the exact ODE input.
-/
theorem scalarMode_hasDerivAt_state {m b ε : ℝ} {n : ℤ} {ρ : ℝ → ℝ} {f f₁ f₂ g : ℝ → ℂ}
    {t : ℝ} (hm : m ≠ 0) (hf : HasDerivAt f (f₁ t) t) (hf₁ : HasDerivAt f₁ (f₂ t) t)
    (hg : HasDerivAt g ((Complex.I * (n : ℂ)) * g t) t)
    (hmode :
      -(m : ℂ) * f₂ t - (b : ℂ) * f₁ t + ((ρ t : ℂ) + ((ε * (n : ℝ) ^ 2 : ℝ) : ℂ)) * f t =
        (ρ t : ℂ) * g t) :
    HasDerivAt (scalarState m f f₁ g)
      (cellA m b ε n (scalarState m f f₁ g t) + ρ t • cellJ (scalarState m f f₁ g t)) t := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hd := hf.prodMk ((hf₁.const_mul (m : ℂ)).prodMk hg)
  convert hd using 1
  · rfl
  · rw [cellODE_readback]
    simp only [scalarState, Complex.ofReal_div]
    apply Prod.ext
    · dsimp
      field_simp
    · apply Prod.ext
      · dsimp
        field_simp
        linear_combination hmode
      · rfl

end C201.TiltedCell
