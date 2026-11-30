/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry

/-!
# The cyclic vertices are exactly the boundary intersections

Source: §2.1, lines 185–193 and §2.2, lines 209–213 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG: `G03_ChebyshevCornerEnumeration`.
-/

@[expose] public section

namespace Hilbert16.ChebyshevGeometry

/-- The vertices of the source geometry enumerate exactly the boundary points where
two distinct factors vanish.

Source: §2.1, lines 185–193; DAG `G03_ChebyshevCornerEnumeration`.
Proof: Each listed vertex is on the boundary and its corner chart supplies two
distinct vanishing factors. Conversely the six ordered distinct pairs of three
factors reduce to A/B, B/C or A/C. The first two are in the recorded vertex range.
The A/C pair is excluded by the geometry's unused-bottom-point assertion. No
derivative, saddle or dynamical hypothesis is needed.
-/
theorem Geometry.vertex_range_eq_intersections {s : ℕ} (g : Geometry s) :
    Set.range g.vertex = {p | p ∈ ChebyshevData.boundary s ∧
      ∃ i j : Fin 3, i ≠ j ∧ factor s i p = 0 ∧ factor s j p = 0} := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨c⟩ := g.corner_chart k
    exact ⟨g.vertex_on_boundary k, c.first, c.second, c.distinct,
      c.first_zero, c.second_zero⟩
  · rintro ⟨hp, i, j, hij, hi, hj⟩
    rw [g.vertex_range]
    fin_cases i <;> fin_cases j <;> simp_all only [factor, Set.mem_ofPred_eq, ne_eq] <;>
      try (first | exact Or.inl ⟨hi, hj⟩ | exact Or.inl ⟨hj, hi⟩ |
        exact Or.inr ⟨hi, hj⟩ | exact Or.inr ⟨hj, hi⟩)
    · exact ((g.unused_bottom_outside p hi hj).2 hp).elim
    · exact ((g.unused_bottom_outside p hj hi).2 hp).elim

end Hilbert16.ChebyshevGeometry
