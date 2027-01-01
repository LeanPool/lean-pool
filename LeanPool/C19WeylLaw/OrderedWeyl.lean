/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.RealQuadraticCount

/-!
# Ordered spatial Weyl law for the C19 action-derived vacuum branch

At each fixed off-spectrum threshold, the complete native finite Fourier
count eventually equals the full continuum comparison count. The latter
has the three-dimensional ball coefficient at every large real radius.
The quantifiers below put lattice refinement inside the high-radius limit;
they do not assert an unproved simultaneous window or a physical-clock law.
-/

@[expose] public section

namespace WeylC19

open Filter Metric
open scoped Topology
noncomputable section

/-- There are off-spectrum radii arbitrarily far out. Choosing the square
root of a half-integer squared radius supplies an explicit witness; this
prevents the ordered high-radius statement from being vacuous. -/
theorem arbitrarily_large_off_spectrum_radius
    (boxLength : ℝ) (hbox : 0 < boxLength) (R : ℝ) :
    ∃ r : ℝ, R < r ∧
      ∀ label : Fin 3 → ℤ,
        integerBoxStiffness boxLength label ≠
          (12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let r : ℝ := Real.sqrt ((N : ℝ) ^ 2 + 1 / 2)
  have hradicand : 0 ≤ (N : ℝ) ^ 2 + 1 / 2 := by positivity
  have hrsq : r ^ 2 = (N : ℝ) ^ 2 + 1 / 2 :=
    Real.sq_sqrt hradicand
  have hrnonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNr : (N : ℝ) < r := by nlinarith
  refine ⟨r, hN.trans hNr, ?_⟩
  intro label
  rw [hrsq]
  exact half_integer_radius_avoids boxLength hbox N label

/-- After choosing a sufficiently large spectral radius, every off-spectrum
threshold at that radius has the three-dimensional Weyl coefficient on all
sufficiently fine native C19 tori. The required torus size may depend on
the radius. The spectral variable is the action-derived spatial stiffness
excess, with the C19 quadratic factor 12 retained. -/
theorem ordered_native_spatial_weyl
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
            (Real.pi * 4 / 3) < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ :=
    (Metric.tendsto_atTop.1
      (continuum_real_radius_asymptotic boxLength hbox)) ε hε
  refine ⟨R, ?_⟩
  intro r hr hav
  have hcount := fixed_threshold_count_eventually boxLength
    ((12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2)
    site hbox hav
  filter_upwards [hcount] with L hL
  intro hnonzero
  rw [hL hnonzero]
  exact hR r hr

end
end WeylC19
