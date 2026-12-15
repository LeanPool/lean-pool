/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConeConstantsAux

/-!
# The margin constant `κ` of `𝒞₁ ⊂ int 𝒞₂` (first paragraph of the proof of Part V, Lemma 8.2)

Source: Part V, Section 8.2: "Use `p_i¹, p_i²` for the coordinates of `x_i` in the two boundary
generators of `𝒞₂` normalized by `h(e_j) = 1`. Their sum is
`h(x_i)`. At every good step `Δp_i^r ≥ κ K` (`r = 1, 2`), `Δh_i ≥ c K`. The good displacement has
length at least `K/2` and direction in `𝒞₁` strictly
inside `𝒞₂`. The constant `κ > 0` may depend on that margin. The lower bound for `h` on these cones
gives `c > 0` uniform in the final enlargement. At
every step `|Δp_i^r| ≤ C' K`, uniformly by bounded coordinate conversion." Deterministic and
generic, in the `(A,B)` coordinates `v = ξ(d)` of a
direction vector: `E = [e₁ e₂]` is the matrix of boundary generators of the cone `𝒞₂ = {E t : t ≥
0}` (invertible), `C₁` a closed cone
(`hcone`) with `C₁ ∖ {0}` in the interior of `𝒞₂` (both coordinates `p = E⁻¹ v` positive: `hint`).
Then there is `κ > 0` (depending on `E, C₁`) with
`p_r(v) ≥ κ ‖v‖_∞` for every `v ∈ C₁` and `r = 1, 2` (compactness of the unit sphere of `C₁`,
homogeneity), hence `Δh = p₁ + p₂ ≥ 2 κ ‖v‖` when
`h(e_j) = 1`, i.e. `c = 2κ`; and `|p_r(v)| ≤ (|E⁻¹_{r0}| + |E⁻¹_{r1}|) ‖v‖_∞ = C'_r ‖v‖` for all
`v`, uniformly for `E` in a compact family
(the entries of `E⁻¹` are bounded there). Used by `extraction_pathwise` to supply the constants `κ,
c, C'` of `orderedPieces`. No dependencies.
-/

@[expose] public section

open Matrix

namespace AhlbergHoffman.Strict.Improvement

/-- The cone coordinates of a closed cone strictly inside the cone `E ℝ₊²` are bounded below by `κ
‖v‖`, and above by the entries of `E⁻¹`
(Part V, Section 8.2). -/
theorem coneConstants (E : Matrix (Fin 2) (Fin 2) ℝ) (_hE : E.det ≠ 0) (C₁ : Set (Fin 2 → ℝ))
    (hcl : IsClosed C₁) (hcone : ∀ v ∈ C₁, ∀ t : ℝ, 0 ≤ t → t • v ∈ C₁)
    (hint : ∀ v ∈ C₁, v ≠ 0 → 0 < (E⁻¹ *ᵥ v) 0 ∧ 0 < (E⁻¹ *ᵥ v) 1) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ v ∈ C₁, κ * ‖v‖ ≤ (E⁻¹ *ᵥ v) 0 ∧ κ * ‖v‖ ≤ (E⁻¹ *ᵥ v) 1) ∧
      ∀ (v : Fin 2 → ℝ) (r : Fin 2), |(E⁻¹ *ᵥ v) r| ≤ (|E⁻¹ r 0| + |E⁻¹ r 1|) * ‖v‖ := by
  obtain ⟨κ, hκ, hlow⟩ := ConeConstantsAux.exists_kappa E⁻¹ C₁ hcl hcone hint
  exact ⟨κ, hκ, hlow, ConeConstantsAux.abs_mulVec_le E⁻¹⟩

end AhlbergHoffman.Strict.Improvement
