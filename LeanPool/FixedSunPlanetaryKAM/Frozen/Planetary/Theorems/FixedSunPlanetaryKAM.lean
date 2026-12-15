/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsDiophantine
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.HamiltonianVectorField
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.SymplecticForm
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.Phase
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.FixedKolmogorovSet
import LeanPool.FixedSunPlanetaryKAM.Provider.Planetary.FixedSunPlanetaryKAM

/-!
# Frozen theorem `KAM.Planetary.fixedSunPlanetaryKAM`

KAM-dev's decision D20 records Scott Armstrong's freeze of the track P statements on 2026-10-27.
KAM-dev recorded the seal on 2026-10-29. The same-day indentation fix completed the proof call
to `KAM.Provider.Planetary.fixedSunPlanetaryKAM`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace KAM.Planetary

/-- P-FIXED is Armstrong and Komargodski's Newtonian fixed-center deduction.
Its background includes Lemma 64 and Proposition 77 of Féjoz's January 2007 revision of
his 2004 paper, and the analytic KAM result in Chierchia and Pusateri's 2009 Theorem 4.
The perturbing term is the Newtonian mutual interaction, with small coupling `eps`. -/
theorem fixedSunPlanetaryKAM {n : ℕ} (hn : 2 ≤ n)
    (G m0 : ℝ) (m a : Fin n → ℝ)
    (hG : 0 < G) (hm0 : 0 < m0) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hsep : ∀ i j, i < j → a i < a j)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ eps0 d D : ℝ, 0 < eps0 ∧ 0 < d ∧ d < D ∧
      ∀ eps : ℝ, 0 < eps → eps < eps0 →
        ∃ S : Set (Phase (n * 2)), 0 < volume S ∧ volume S < ⊤ ∧
          FixedKolmogorovSet G m0 m a eps eta d D S :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KAM.Provider.Planetary.fixedSunPlanetaryKAM
      hn G m0 m a hG hm0 hm ha hsep eta heta
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KAM.Planetary

end
-- FROZEN_ANCHOR_SUFFIX_END
