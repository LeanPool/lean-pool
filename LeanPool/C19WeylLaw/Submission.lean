/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under MIT license as described in the original repository LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open WeylC19 Filter Metric
open scoped Topology

/-- Off-spectrum radii exist arbitrarily far out. -/
public theorem problem_arbitrarily_large_off_spectrum_radius
    (boxLength : ℝ) (hbox : 0 < boxLength) (R : ℝ) :
    ∃ r : ℝ, R < r ∧
      ∀ label : Fin 3 → ℤ,
        integerBoxStiffness boxLength label ≠
          (12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2 :=
  arbitrarily_large_off_spectrum_radius boxLength hbox R

/-- Ordered native spatial Weyl law with one scalar character per label. -/
public theorem problem_ordered_native_spatial_weyl
    (boxLength : ℝ) (hbox : 0 < boxLength)
    (site : LeanDirac.InfiniteCubicSite) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ r : ℝ, R ≤ r →
        (∀ label : Fin 3 → ℤ,
          integerBoxStiffness boxLength label ≠
            (12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2) →
        ∀ᶠ L : ℕ in atTop, ∀ hnonzero : L ≠ 0,
          dist
            ((@finiteSpectralCount L ⟨hnonzero⟩
              ((boxLength / L) ^ 2 *
                ((12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2)) : ℝ) /
              r ^ 3)
            (Real.pi * 4 / 3) < ε :=
  ordered_native_spatial_weyl boxLength hbox site
