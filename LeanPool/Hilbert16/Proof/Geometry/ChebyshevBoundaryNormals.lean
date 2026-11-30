/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HeightControl
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith

/-!
# Vertical normals on the exact Chebyshev boundary

Source: §2.1, lines 178–193, and §2.2, line 205, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G01E_ChebyshevBoundaryNormals`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData

/-- Boundary points lie above the bottom; both roof normals point upward and the
bottom normal points downward. Source: §2.1, lines 178–193; §2.2, line 205.

The closed half-plane `y ≥ c₀` contains the strict domain and hence its closure
and frontier. Since `c₀>0`, the vertical derivative `2y` of A is positive there.
Height control gives positivity of the vertical derivative `H'(y)` of B.
The derivative of C in the vertical direction is identically `-1`. -/
theorem boundary_vertical_normals (s : ℕ) (hs : 2 ≤ s) (p : ℝ × ℝ)
    (hp : p ∈ boundary s) :
    bottomLevel ≤ p.2 ∧
      0 < fderiv ℝ (A s) p (0, 1) ∧
      0 < fderiv ℝ (B s) p (0, 1) ∧
      fderiv ℝ C p (0, 1) = -1 := by
  have hclosed : IsClosed {z : ℝ × ℝ | bottomLevel ≤ z.2} :=
    isClosed_le continuous_const continuous_snd
  have hsubset : domain s ⊆ {z : ℝ × ℝ | bottomLevel ≤ z.2} := by
    intro z hz
    have hC := hz.2.2
    dsimp [C] at hC
    change bottomLevel ≤ z.2
    linarith
  have hy : bottomLevel ≤ p.2 :=
    closure_minimal hsubset hclosed (frontier_subset_closure hp)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _⟩ := heightControl s hs
  obtain ⟨hA, hB, hC⟩ := (factor_derivatives s).2.2.2 p
  have hAy := congrArg Prod.snd hA
  have hBy := congrArg Prod.snd hB
  have hCy := congrArg Prod.snd hC
  dsimp only at hAy hBy hCy
  refine ⟨hy, ?_, ?_, hCy⟩
  · rw [hAy]
    have hc : (0 : ℝ) < bottomLevel := by norm_num [bottomLevel]
    linarith
  · rw [hBy]
    exact hH p.2 hy

end Hilbert16.ChebyshevGeometry
