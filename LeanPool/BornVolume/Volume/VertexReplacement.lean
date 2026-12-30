/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The vertex-replacement maps

Coning the simplex from a point `b` (the stellar subdivision at `b`) cuts it into cells, one
opposite each vertex. In free coordinates `Fin M → ℝ`, where the simplex is
`{t | 0 ≤ tₖ, ∑ tₖ ≤ 1}` with vertices `0, e₀, …, e_{M-1}`:

* the cell opposite vertex `eᵢ` is the image of the simplex under `replaceMap b i`, the linear map
  whose matrix is the identity with column `i` replaced by `b`;
* the cell opposite the origin `0` (the last outcome) is the image under the affine map
  `x ↦ apexLin b x + b`, where `apexLin b x = x − (∑ⱼ xⱼ) • b`.

The main theorems use the images of the open simplex. These agree with the closed cells up to
sets of Lebesgue measure zero.

`replaceMap b i` has determinant `bᵢ` (`replaceMap_det`, Cramer's rule on the identity), so it
scales Lebesgue measure on `Fin N → ℝ` by `bᵢ` (`replaceMap_image_volume`):

```
volume (replaceMap b i '' s) = ofReal (bᵢ) · volume s.
```
-/

@[expose] public section

open MeasureTheory Matrix

namespace BornVolume

variable {N : ℕ}

/-- The **vertex-replacement map**: the linear map on `Fin N → ℝ` whose matrix is
the identity with column `i` replaced by `b`. It sends the free-coordinate simplex to the cell
opposite vertex `eᵢ` of the simplex coned from `b`. -/
noncomputable def replaceMap (b : Fin N → ℝ) (i : Fin N) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  Matrix.toLin' ((1 : Matrix (Fin N) (Fin N) ℝ).updateCol i b)

/-- The determinant of the vertex-replacement map is `bᵢ` (Cramer's rule on the identity). -/
lemma replaceMap_det (b : Fin N → ℝ) (i : Fin N) :
    LinearMap.det (replaceMap b i) = b i := by
  rw [replaceMap, Matrix.toLin'_apply', Matrix.det_mulVecLin, ← Matrix.cramer_apply,
    Matrix.cramer_one]
  rfl

/-- **The vertex-replacement map scales Lebesgue measure by `bᵢ`** (`bᵢ ≥ 0`), for every set
`s`. When `0 < volume s < ∞` this says `volume (replaceMap b i '' s) / volume s = bᵢ`. -/
lemma replaceMap_image_volume (b : Fin N → ℝ) (i : Fin N) (hb : 0 ≤ b i)
    (s : Set (Fin N → ℝ)) :
    volume (replaceMap b i '' s) = ENNReal.ofReal (b i) * volume s := by
  rw [Measure.addHaar_image_linearMap volume (replaceMap b i) s, replaceMap_det,
      abs_of_nonneg hb]

section Apex

variable {M : ℕ}

/-- The linear part of the affine map onto the cell opposite the origin `0` (the last outcome):
`apexLin b x = x − (∑ⱼ xⱼ) • b`, with matrix `1 − b ⊗ 𝟙`. -/
noncomputable def apexLin (b : Fin M → ℝ) : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
  Matrix.toLin' (1 - Matrix.of (fun (k : Fin M) (_ : Fin M) => b k))

end Apex

end BornVolume
