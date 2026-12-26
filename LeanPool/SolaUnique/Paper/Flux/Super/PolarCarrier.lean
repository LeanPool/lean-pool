/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Potential.PolarCarrier

/-! # Super: Polar Carrier -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:super#polar-carrier`: the concentrated
part of the Riesz measure of the superharmonic representative is carried by its infinite
values. -/
theorem lem_super.polar_carrier {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hb u) (m : Measure Q)
    (hm : Positive.IsRieszMeasure Q b u m) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ md mc : Measure Q, m = md + mc →
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → md E = 0) →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ mc Nᶜ = 0) →
      ∀ᵐ x : Q ∂mc, u (x : Fin n → ℝ) = ⊤ := by
  intro md mc hsplit hd hc
  have h := thm_potential.polar_carrier Q p hp hpn b hb u hu m hm md mc hsplit hd hc
  simpa only [ae_iff, ← lt_top_iff_ne_top] using h

end PLaplace.Paper

end
