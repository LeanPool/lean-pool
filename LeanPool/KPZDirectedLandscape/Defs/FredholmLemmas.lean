/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinor
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmTerm
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf

/-! Supporting theorems for the Fredholm definitions. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The CDF as the series of certified terms (landscape.tex lines 685–705, MQR (A.1)). -/
theorem mqrCdf_eq_tsum_fredholmTerm {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ)
    (hmqr : ∀ k, Integrable (fredholmMinor (mqrExtendedKernel h r ξ hξ))
      (fredholmMinorMeasure b k)) :
    mqrCdf h r ξ hξ b = ∑' k, fredholmTerm b (mqrExtendedKernel h r ξ hξ) k (hmqr k) :=
  rfl

end KPZDirectedLandscape

end
