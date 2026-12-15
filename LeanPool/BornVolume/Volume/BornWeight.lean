/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.MomentDirichletN
public import LeanPool.BornVolume.Volume.CellMeasure

/-!
# Born weights are Fubini–Study volumes

The main theorems, in two forms. `momentMap p` is the Born probability vector of the ray `p`
(also the moment map of the torus action). Let `μ` be any Borel probability measure on `ℂℙᴹ`
invariant under the unitary group `U(M+1)`. By `fsMeasure_unique` it is the Fubini–Study
measure, so the theorems proved for `fsMeasure p₀` transfer to `μ`.

1. `born_vector_uniform_of_invariant`: the Born vector of a `μ`-random pure state is uniformly
   distributed on the probability simplex. In the free coordinates `(Φ₀, …, Φ_{M-1})` its law is
   `M!` times Lebesgue measure on the open simplex.
2. `born_weight_eq_measure_cell`, `born_weight_eq_measure_apexCell`: for a unit vector `ψ`, the
   Born weight `‖ψᵢ‖² = |⟨eᵢ, ψ⟩|²` equals the `μ`-measure of the set of states whose Born vector
   lies in the cell opposite vertex `i` of the simplex coned from the Born vector of `[ψ]`. The
   cells depend on `ψ`. These follow from form 1.

These theorems say that Born weights are Fubini–Study volumes; they do not derive the Born rule.

In free coordinates the Born vector is `p ↦ (k ↦ momentMap p (Fin.castSucc k))`: its last
coordinate is determined by the others, since the coordinates sum to `1`.
-/

@[expose] public section

open MeasureTheory Set Matrix Matrix.UnitaryGroup Projectivization
open scoped ENNReal

namespace BornVolume

variable {M : ℕ}

/-- In free coordinates, the moment map is `ratioN` of the full moment map, because the moment
coordinates sum to `1`. -/
theorem freeMoment_eq_ratioN :
    (fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k))
      = fun p : CPN (M + 1) => ratioN (fun i => momentMap p i) := by
  funext p k
  simp [ratioN, momentMap_sum_eq_one]

/-- The free moment coordinates of the ray of a unit vector are its squared coordinate moduli. -/
theorem ratioN_momentMap_mk (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ0 : ψ ≠ 0) (hψ : ‖ψ‖ = 1) :
    ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j)
      = fun k => ‖ψ (Fin.castSucc k)‖ ^ 2 := by
  funext k
  rw [ratioN_momentMap_castSucc ψ hψ0 hψ k, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- **Born weights are Fubini–Study volumes: the cell opposite vertex `i`.** Let `μ` be a unitarily
invariant probability measure on `ℂℙᴹ` and `ψ` a unit vector, with Born vector
`b = (‖ψ₀‖², …, ‖ψ_{M-1}‖²)` in free coordinates. The states whose Born vector lies in
`replaceMap b i '' openSimplexFree`, the cell opposite vertex `i` of the simplex coned from `b`,
have `μ`-measure equal to the Born weight `‖ψᵢ‖²`. The cell depends on `ψ`. -/
theorem born_weight_eq_measure_cell (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ]
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p => U • p) μ = μ)
    (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ : ‖ψ‖ = 1) (i : Fin M) :
    μ ((fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k)) ⁻¹'
        (replaceMap (fun k => ‖ψ (Fin.castSucc k)‖ ^ 2) i '' openSimplexFree))
      = ENNReal.ofReal (‖ψ (Fin.castSucc i)‖ ^ 2) := by
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (CPN (M + 1)))
  rw [fsMeasure_unique p₀ μ hμ, freeMoment_eq_ratioN, ← ratioN_momentMap_mk ψ hψ0 hψ,
    fsMeasure_preimage_cell p₀ ψ hψ0 hψ i, EuclideanSpace.inner_single_left, map_one,
    one_mul]

/-- **Born weights are Fubini–Study volumes: the cell opposite the last vertex.** With `μ`, `ψ`
and `b` as in `born_weight_eq_measure_cell`, the states whose Born vector lies in the cell opposite
the last vertex, the image of the open simplex under the affine map `x ↦ apexLin b x + b`, have
`μ`-measure equal to the Born weight `‖ψ_M‖²`. -/
theorem born_weight_eq_measure_apexCell (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ]
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p => U • p) μ = μ)
    (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ : ‖ψ‖ = 1) :
    μ ((fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k)) ⁻¹'
        ((fun x => apexLin (fun k => ‖ψ (Fin.castSucc k)‖ ^ 2) x
          + fun k => ‖ψ (Fin.castSucc k)‖ ^ 2) '' openSimplexFree))
      = ENNReal.ofReal (‖ψ (Fin.last M)‖ ^ 2) := by
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (CPN (M + 1)))
  rw [fsMeasure_unique p₀ μ hμ, freeMoment_eq_ratioN, ← ratioN_momentMap_mk ψ hψ0 hψ,
    fsMeasure_preimage_apexCell p₀ ψ hψ0 hψ, EuclideanSpace.inner_single_left, map_one,
    one_mul]

/-- The Fubini–Study form of `born_vector_uniform_of_invariant`: the free-coordinate moment map
pushes `fsMeasure p₀` forward to `M!` times Lebesgue measure on the open simplex. -/
theorem map_momentMap_fsMeasure (p₀ : CPN (M + 1)) :
    Measure.map (fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k))
        (fsMeasure p₀)
      = (Nat.factorial M : ℝ≥0∞) • volume.restrict openSimplexFree := by
  rw [freeMoment_eq_ratioN]
  exact map_ratioN_momentMap_fsMeasure p₀

/-- **Born weights are Fubini–Study volumes: the Born vector of a random state is uniform.**
For a pure state chosen with any unitarily invariant probability measure `μ` on `ℂℙᴹ`, the Born
probability vector is uniformly distributed on the probability simplex: in free coordinates its
law is `M!` times Lebesgue measure on the open simplex `{t | 0 < tₖ, ∑ tₖ < 1}`. -/
theorem born_vector_uniform_of_invariant (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ]
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p => U • p) μ = μ) :
    Measure.map (fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k)) μ
      = (Nat.factorial M : ℝ≥0∞) • volume.restrict openSimplexFree := by
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (CPN (M + 1)))
  rw [fsMeasure_unique p₀ μ hμ]
  exact map_momentMap_fsMeasure p₀

end BornVolume
