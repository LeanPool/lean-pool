/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11ExactDerivative
public import LeanPool.C187.C187AdditiveNodalCount

/-! On a literal longitudinal wall, including the double seams, the
ground subtraction vanishes in the exact physical derivative integral. -/

@[expose] public section

open MeasureTheory Set

namespace C187.PassB

theorem eq11_on_longitudinal_wall {N M : ℕ} {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (w : KatoPlane → ℝ) (E c : ℝ)
    (x : Configuration N M) (hWall : ¬ OffLongitudinalWalls x)
    (d : ℝ) (hEq : IntegrableOn (fun t =>
      @groundSubtractedMehlerRow N M ωx ωy w E c (zeroCouplingWavefunction ωx ωy) t x) (Ioi
          (0 : ℝ)) ∧
      d = -(∫ t in Ioi (0 : ℝ),
        @groundSubtractedMehlerRow N M ωx ωy w E c (zeroCouplingWavefunction ωx ωy) t x)) :
    let p t := Real.exp (t*E) * (∫ y : Configuration N M,
      @configurationHarmonicMehler N M ωx ωy t x y *
      (@configurationPairWeight N M w y * zeroCouplingWavefunction ωx ωy y))
    IntegrableOn p (Ioi (0 : ℝ)) ∧ d = -(∫ t in Ioi (0 : ℝ), p t) := by
  have hZero : zeroCouplingWavefunction ωx ωy x = 0 :=
    not_ne_iff.mp (hWall ∘ (zeroCouplingWavefunction_nonzero_iff hx hy x).mp)
  simpa only [groundSubtractedMehlerRow, hZero, mul_zero, sub_zero] using hEq

end C187.PassB
