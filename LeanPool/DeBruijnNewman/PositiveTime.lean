/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante, Lean Pool contributors
-/
module

public import LeanPool.DeBruijnNewman.PolynomialApproximation
public import LeanPool.DeBruijnNewman.Zeros

/-! # The Riemann hypothesis and real-rootedness at positive heat times -/

public section

namespace DBN

/-- De Bruijn's monotonicity from the time-zero transform. -/
theorem deBruijn {t : ℝ} (ht : 0 ≤ t) (h : OnlyRealZeros (H 0)) : OnlyRealZeros (H t) :=
  deBruijn_of_isRealRootedLimit ht (H_zero_approx_by_polynomials h)

/-- The Riemann hypothesis is equivalent to real-rootedness at every positive heat time. -/
theorem riemannHypothesis_iff : RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → OnlyRealZeros (H t) :=
  ⟨fun h _ ht ↦ deBruijn ht.le (onlyRealZeros_H_zero h),
    riemannHypothesis_of_onlyRealZeros_H_pos⟩

end DBN
