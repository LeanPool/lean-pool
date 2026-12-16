/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.LinearAlgebra.Projectivization.Unitary
public import LeanPool.BornVolume.LinearAlgebra.Projectivization.MeasureSpace
public import LeanPool.BornVolume.LinearAlgebra.Matrix.UnitaryHaar
public import Mathlib.Topology.Instances.Matrix

/-!
# The Fubini–Study measure on complex projective space

The unitarily invariant Borel probability measure on `ℙ ℂ (EuclideanSpace ℂ ι)`, built as the
pushforward of the Haar probability measure `unitaryHaarProb` under the orbit map
`U ↦ U • p₀` for a base point `p₀`. The central `U(1)` acts trivially on rays, so `U(N)`- and
`SU(N)`-invariance are the same condition; this is the measure usually called the
`SU(N)`-invariant Fubini–Study measure. `FubiniStudyUnique.lean` shows it is the only invariant
probability measure, so it does not depend on `p₀`.

## Main definitions and results

- `Matrix.UnitaryGroup.orbitMap p₀`: `U ↦ U • p₀`.
- `Matrix.UnitaryGroup.fsMeasure p₀`: `Measure.map (orbitMap p₀) unitaryHaarProb`.
- `orbit_map_continuous`, `orbit_map_measurable`, `instIsProbabilityMeasureFsMeasure`,
  `fsMeasure_smul_invariant` (`U(N)`-invariance).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped LinearAlgebra.Projectivization

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The orbit map -/

/-- For any fixed vector `v`, the map `M ↦ Matrix.toEuclideanLin M v` is
continuous in `M`. Routes through `Continuous.matrix_mulVec` and
`PiLp.continuous_toLp`. -/
lemma toEuclideanLin_apply_continuous (v : EuclideanSpace ℂ ι) :
    Continuous (fun M : Matrix ι ι ℂ => (Matrix.toEuclideanLin M) v) := by
  change Continuous (fun M : Matrix ι ι ℂ =>
      (WithLp.toLp 2 (M *ᵥ (WithLp.ofLp v))
        : EuclideanSpace ℂ ι))
  refine (PiLp.continuous_toLp _ _).comp ?_
  exact Continuous.matrix_mulVec continuous_id continuous_const

/-- A unitary matrix's `toEuclideanLin` action preserves non-zero.
Routes through `toEuclideanLinearEquiv`'s injectivity. -/
lemma toEuclideanLin_unitary_apply_ne_zero
    (U : Matrix.unitaryGroup ι ℂ)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    (Matrix.toEuclideanLin U.val) v ≠ 0 := by
  intro h
  apply hv
  exact (toEuclideanLinearEquiv U).injective (h.trans (LinearEquiv.map_zero _).symm)

/-- The orbit map at `p₀`, `U ↦ U • p₀`. -/
noncomputable def orbitMap (p₀ : ℙ ℂ (EuclideanSpace ℂ ι)) :
    Matrix.unitaryGroup ι ℂ → ℙ ℂ (EuclideanSpace ℂ ι) :=
  fun U => U • p₀

/-- The orbit map is continuous.

Decomposition: `U • p = mk' ⟨(toEuclideanLin U.val) p.rep, nonzero⟩`
via the compHom action on the Projectivization MulAction. The
non-zero proof routes through `toEuclideanLin_unitary_apply_ne_zero`. -/
lemma orbit_map_continuous (p : ℙ ℂ (EuclideanSpace ℂ ι)) :
    Continuous (orbitMap p) := by
  -- Rewrite the orbit map as Projectivization.mk' of the matrix action on p.rep.
  have h_eq : orbitMap p = fun U : Matrix.unitaryGroup ι ℂ =>
      Projectivization.mk' ℂ
        ⟨(Matrix.toEuclideanLin U.val) p.rep,
         toEuclideanLin_unitary_apply_ne_zero U p.rep_ne_zero⟩ := by
    funext U
    change U • p = _
    conv_lhs => rw [← p.mk_rep]
    rfl
  rw [h_eq]
  refine Projectivization.continuous_mk'.comp ?_
  refine Continuous.subtype_mk ?_ _
  exact (toEuclideanLin_apply_continuous p.rep).comp continuous_subtype_val

/-- The orbit map is measurable. -/
lemma orbit_map_measurable (p : ℙ ℂ (EuclideanSpace ℂ ι)) :
    Measurable (orbitMap p) :=
  (orbit_map_continuous p).measurable

/-! ## The Fubini–Study measure -/

/-- **Fubini–Study measure** at reference point `p₀`. Defined as the
pushforward of the probability-normalised Haar measure on the unitary
group under the orbit map `U ↦ U • p₀`. -/
noncomputable def fsMeasure (p₀ : ℙ ℂ (EuclideanSpace ℂ ι)) :
    Measure (ℙ ℂ (EuclideanSpace ℂ ι)) :=
  Measure.map (orbitMap p₀) unitaryHaarProb

/-- Pushforward of a probability measure by a measurable map is a
probability measure. -/
instance instIsProbabilityMeasureFsMeasure
    (p₀ : ℙ ℂ (EuclideanSpace ℂ ι)) :
    IsProbabilityMeasure (fsMeasure p₀) := by
  unfold fsMeasure
  exact inferInstance

/-! ## `U(N)`-invariance -/

/-- Compatibility lemma: `(U' • ·) ∘ orbitMap p₀ = orbitMap p₀ ∘ (U' * ·)`.
The MulAction axiom `(U' * U) • p₀ = U' • (U • p₀)` makes the two
forms equal as functions. -/
lemma smul_comp_orbitMap (U' : Matrix.unitaryGroup ι ℂ)
    (p₀ : ℙ ℂ (EuclideanSpace ℂ ι)) :
    (fun p => U' • p) ∘ orbitMap p₀ = orbitMap p₀ ∘ (fun U => U' * U) := by
  funext U
  change U' • (U • p₀) = (U' * U) • p₀
  exact smul_smul U' U p₀

/-- **U(N)-invariance of the Fubini–Study measure.** For any unitary
`U'`, pushing forward `fsMeasure p₀` by the action of `U'`
yields the same measure.

Proof via the chain:
1. unfold `fsMeasure` to expose `(orbitMap p₀).map unitaryHaarProb`;
2. compose maps via `Measure.map_map` to push `U' • ·` through the orbit map;
3. use `smul_comp_orbitMap` to re-express the composition as
   `orbitMap p₀ ∘ (U' * ·)`;
4. push the multiplication-by-`U'` map back inside via `Measure.map_map`;
5. invoke `unitaryHaarProb`'s left-invariance (`IsMulLeftInvariant`,
   inherited from `unitaryHaarProb_isHaarMeasure`) to kill the
   inner pushforward. -/
theorem fsMeasure_smul_invariant
    (U' : Matrix.unitaryGroup ι ℂ)
    (p₀ : ℙ ℂ (EuclideanSpace ℂ ι)) :
    Measure.map (fun p => U' • p) (fsMeasure p₀)
      = fsMeasure p₀ := by
  unfold fsMeasure
  rw [Measure.map_map (continuous_const_smul U').measurable
        (orbit_map_measurable p₀)]
  rw [smul_comp_orbitMap]
  rw [← Measure.map_map (orbit_map_measurable p₀)
        (measurable_const_mul U')]
  congr 1
  exact map_mul_left_eq_self unitaryHaarProb U'

end Matrix.UnitaryGroup
