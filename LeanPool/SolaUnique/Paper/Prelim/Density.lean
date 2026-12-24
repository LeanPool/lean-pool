/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Density

/-! # Prelim: Density -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:density`. A bounded Lipschitz domain has a uniform lower
volume bound for small Euclidean balls centered anywhere in its closure. -/
theorem eq_density {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    ∃ cΩ rΩ : ℝ, 0 < cΩ ∧ 0 < rΩ ∧
      ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ∀ r : ℝ, 0 < r → r ≤ rΩ →
        cΩ * r ^ n ≤ volume.real ((euclidBall x r : Set (Fin n → ℝ)) ∩ Ω) := by
  obtain ⟨cΩ, rΩ, hcΩ, hrΩ, hDensity⟩ := exists_density_radius Ω hΩb hΩL
  exact ⟨cΩ, rΩ, hcΩ, hrΩ, fun x hx r hr hrr => (hDensity r hr hrr).1 x hx⟩

end PLaplace.Paper

end
