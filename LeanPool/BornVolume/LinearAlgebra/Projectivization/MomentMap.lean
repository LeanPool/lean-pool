/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Born probability vector of a ray (the torus moment map)

For a ray `[z]` of `ℂᴺ`, `momentMap [z] i = ‖zᵢ‖² / ‖z‖² = |⟨eᵢ, z⟩|² / ‖z‖²`: the Born
probability vector of the pure state `[z]` in the standard basis. It does not depend on the
representative, and it takes values in the probability simplex. It is also the moment map of the
coordinate-phase torus action on `ℂℙ^(N-1)` for the Fubini–Study form, up to the normalising
factor of that form. This file proves only the coordinate facts; the symplectic statement that
justifies the name is not formalised here.

## Main declarations

* `Projectivization.momentMap`, defined through Mathlib's chosen representative `rep`.
* `momentMap_mk`: its value on `mk ℂ ψ hψ` is `‖ψ i‖² / ‖ψ‖²`.
* `momentMap_sum_eq_one`: the coordinates sum to `1`.
* `momentMap_mk_eq_inner_sq`: for a unit vector, `momentMap [ψ] i = ‖⟨eᵢ, ψ⟩‖²`.

## References

* I. Bengtsson, K. Życzkowski, *Geometry of Quantum States*, 2nd ed., Cambridge University
  Press, 2017, §4.7 (Symplectic geometry and the Fubini–Study measure).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Born probability vector** of a ray, `Φ([z])ᵢ = ‖zᵢ‖²/‖z‖²`; also the torus
moment map. Well defined on the projective point (scale invariant; see `momentMap_mk`). -/
noncomputable def momentMap (p : ℙ ℂ (EuclideanSpace ℂ ι)) (i : ι) : ℝ :=
  ‖p.rep i‖ ^ 2 / ‖p.rep‖ ^ 2

omit [DecidableEq ι] in
/-- The moment coordinates sum to one: the image lands in the standard simplex. -/
lemma momentMap_sum_eq_one (p : ℙ ℂ (EuclideanSpace ℂ ι)) :
    ∑ i, momentMap p i = 1 := by
  have hrep2 : ‖p.rep‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr p.rep_ne_zero)
  unfold momentMap
  rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, div_self hrep2]

omit [DecidableEq ι] in
/-- The coordinate ratio `‖vᵢ‖²/‖v‖²` is invariant under nonzero rescaling of `v`
(the projective well-definedness of `momentMap`). -/
lemma momentRatio_smul (c : ℂ) (hc : c ≠ 0) (v : EuclideanSpace ℂ ι) (i : ι) :
    ‖(c • v) i‖ ^ 2 / ‖c • v‖ ^ 2 = ‖v i‖ ^ 2 / ‖v‖ ^ 2 := by
  rw [PiLp.smul_apply, smul_eq_mul, norm_smul, norm_mul, mul_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

omit [DecidableEq ι] in
/-- The moment map evaluated at a representative `ψ`: `Φ([ψ])ᵢ = ‖ψᵢ‖²/‖ψ‖²`.
The value depends only on `ψ` (not on the chosen `rep`), by scale invariance. -/
lemma momentMap_mk (ψ : EuclideanSpace ℂ ι) (hψ : ψ ≠ 0) (i : ι) :
    momentMap (mk ℂ ψ hψ) i = ‖ψ i‖ ^ 2 / ‖ψ‖ ^ 2 := by
  obtain ⟨a, ha⟩ :=
    (mk_eq_mk_iff ℂ (mk ℂ ψ hψ).rep ψ (rep_ne_zero _) hψ).mp (mk_rep _)
  unfold momentMap
  rw [← ha]
  simp only [Units.smul_def]
  exact momentRatio_smul (↑a) (Units.ne_zero a) ψ i

/-- **The moment coordinate is a squared overlap.** For a unit vector `ψ`, the `i`-th coordinate
of the moment map at `[ψ]` equals `‖⟨eᵢ, ψ⟩‖²` for the standard basis vector
`eᵢ = EuclideanSpace.single i 1`. -/
theorem momentMap_mk_eq_inner_sq (ψ : EuclideanSpace ℂ ι) (hψ0 : ψ ≠ 0)
    (hψ : ‖ψ‖ = 1) (i : ι) :
    momentMap (mk ℂ ψ hψ0) i = ‖inner ℂ (EuclideanSpace.single i (1 : ℂ)) ψ‖ ^ 2 := by
  rw [momentMap_mk ψ hψ0 i, hψ, one_pow, div_one,
      EuclideanSpace.inner_single_left, map_one, one_mul]

end Projectivization
