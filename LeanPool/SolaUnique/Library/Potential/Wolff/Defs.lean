/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Wolff potential and the Wolff energy

the Wolff potential `wolff p hp m x R` of Section 2.6 of the paper (open Euclidean balls, frozen
`PLaplace.len`) and its energy `wolffEnergy p hp m R = ∫ W^m(y, R) dm(y)`
(spec `lean-spec/groups/wolff.md`, "Potential"). The exponent is a real `p` with an explicit
proof of `1 < p`. Every later layer imports these definitions; none redefines them.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- The Wolff potential `W^m(x, R) = ∫₀^R (m(B(x, t)) / t^{n-p})^{1/(p-1)} dt/t`, `p > 1`, with
open Euclidean balls. -/
noncomputable def wolff {n : ℕ} (p : ℝ) (_hp : 1 < p)
    (m : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (R : ℝ) : ENNReal :=
  ∫⁻ t in Set.Ioo 0 R,
    ((m {y | len (y - x) < t} / ENNReal.ofReal t ^ ((n : ℝ) - p)) ^
      (1 / (p - 1))) / ENNReal.ofReal t

/-- The Wolff energy `E(p, m, R) = ∫ W^m(y, R) dm(y)`, `p > 1`. -/
noncomputable def wolffEnergy {n : ℕ} (p : ℝ) (hp : 1 < p)
    (m : Measure (Fin n → ℝ)) (R : ℝ) : ENNReal :=
  ∫⁻ y, wolff p hp m y R ∂m

end PLaplace

end
