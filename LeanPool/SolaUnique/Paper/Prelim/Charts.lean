/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Charts
public import LeanPool.SolaUnique.Library.Geometry.Reflection.Defs

/-! # Prelim: Charts -/

public section

open scoped NNReal

namespace PLaplace.Paper

/-- `eq:charts`. A bounded Lipschitz domain admits a finite cover of its
boundary by bi-Lipschitz charts with the prescribed upper, middle and lower pieces.
The target of `Ψ j` is the open set `Uⱼ`. The reflection `R` in the last coordinate is
`PLaplace.reflectLast`. -/
theorem eq_charts {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) :
    let Q : Set (Fin (k + 1) → ℝ) := openBox (n := k + 1) (fun _ => -1) (fun _ => 1)
    let Qplus := Q ∩ {y | 0 < y (Fin.last k)}
    let Qzero := Q ∩ {y | y (Fin.last k) = 0}
    let Qminus := Q ∩ {y | y (Fin.last k) < 0}
    ∃ (m : ℕ) (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)),
      frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target ∧
      ∀ j, (Ψ j).source = Q ∧
        (∃ L₁ L₂ : ℝ≥0, LipPair (Ψ j) L₁ L₂) ∧
        ⇑(Ψ j) '' Qplus = (Ψ j).target ∩ Ω ∧
        ⇑(Ψ j) '' Qzero = (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
        ⇑(Ψ j) '' Qminus = (Ψ j).target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
  obtain ⟨m, Ψ, A, hcover, hchart⟩ := exists_boundary_charts Ω hΩb hΩL
  refine ⟨m, Ψ, hcover, fun j => ?_⟩
  obtain ⟨hsource, hlip, hplus, hzero, hminus⟩ := hchart j
  exact ⟨hsource, ⟨A, A, hlip⟩, hplus, hzero, hminus⟩

end PLaplace.Paper

end
