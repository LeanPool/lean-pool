/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinRectangleCountAux

/-!
# Counting sites in a rectangle

Source: Part V, Section 6.2 ("Let `m = ⌈C_* F²⌉` bound the number of sites in one rectangle.
Surround its lattice sites
in the physical plane by disjoint squares of side `S`, then apply `E⁻¹`. All resulting sets have
area uniformly
bounded below, and they lie in the original rectangle enlarged by a fixed distance. This gives the
claimed uniform
`C_*`"). Deterministic geometry.
The sites of the translate `Λ = c + S ℤ²` are indexed by `k ∈ ℤ²` at position `pos k = c + S k`. In
the coordinates
`w = E⁻¹ pos k` the plane is cut into half-open rectangles of side lengths `ℓ F²` (first coordinate)
and `ℓ`
(second), `ℓ = H + 2`, indexed by floors. For `E` in a fixed compact set of invertible matrices,
every rectangle holds
at most `C_* F²` sites, uniformly in the translate `c`, the rectangle, `F ≥ 1` and `E`.
-/

@[expose] public section

open Set Matrix

namespace AhlbergHoffman.Strict.Improvement

/-- At most `C_* F²` sites of a translate of `S ℤ²` lie in one rectangle of side lengths `(H+2) F²`
and `H + 2` in
the coordinates `E⁻¹ z` (Part V, Section 6.2). -/
theorem thin_rectangle_count (𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ)) (h𝓔 : IsCompact 𝓔)
    (hdet : ∀ E ∈ 𝓔, E.det ≠ 0) (S H : ℝ) (hS : 0 < S) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Fin 2 → ℝ), ∀ E ∈ 𝓔, ∀ F : ℕ, 1 ≤ F → ∀ idx : ℤ × ℤ,
      let pos : ℤ × ℤ → Fin 2 → ℝ := fun k => ![c 0 + S * (k.1 : ℝ), c 1 + S * (k.2 : ℝ)]
      let rect : ℤ × ℤ → ℤ × ℤ := fun k =>
        (⌊(E⁻¹ *ᵥ pos k) 0 / ((H + 2) * (F : ℝ) ^ 2)⌋, ⌊(E⁻¹ *ᵥ pos k) 1 / (H + 2)⌋)
      {k : ℤ × ℤ | rect k = idx}.Finite ∧
        (({k : ℤ × ℤ | rect k = idx}.ncard : ℕ) : ℝ) ≤ C * (F : ℝ) ^ 2 := by
  obtain ⟨B, -, hB⟩ := ThinRectangleCountAux.exists_entry_bound 𝓔 h𝓔
  refine ⟨(((2 * ⌈2 * B * (H + 2) / S⌉₊ + 1) ^ 2 : ℕ) : ℝ), by positivity, ?_⟩
  intro c E hE F hF idx pos rect
  obtain ⟨hfin, hcard⟩ :=
    ThinRectangleCountAux.rect_finite_ncard_le E (hdet E hE) (hB E hE) hS hH c F hF idx
  refine ⟨hfin, ?_⟩
  have hc : ({k : ℤ × ℤ | rect k = idx}.ncard : ℕ) ≤
      (2 * ⌈2 * B * (H + 2) / S⌉₊ + 1) ^ 2 * F ^ 2 := hcard
  exact_mod_cast hc

end AhlbergHoffman.Strict.Improvement
