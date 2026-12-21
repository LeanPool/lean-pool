/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MetricComposition
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.TwoPoint

/-!
# Fields on a time grid are functions of the adjacent slabs (A-K4 node U12, part 1)

For a strictly increasing grid `t₀ < t₁ < ⋯ < t_{n-1}` and a field `K` satisfying the
metric composition law (`metric_composition`, a least upper bound, not necessarily attained),
every value `K(x, t_p; y, t_q)` with `p < q` is an iterated supremum over rational intermediate
points of the adjacent slabs `K_{t_j, t_{j+1}}`:
`K(x, t_p; y, t_{p+k+1}) = sup_{z ∈ ℚ} K(x, t_p; z, t_{p+k}) + K(z, t_{p+k}; y, t_{p+k+1})`.
The map `gridComp` is measurable in the slabs. This replaces the attained-maximum
uniqueness theorem of the DOV package, whose third clause needs the shape theorem.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport

/-- The `j`-th adjacent slab, extended by `0` past the end of the grid. -/
@[expose] noncomputable def slabAt {N : ℕ} (S : Fin N → C(ℝ × ℝ, ℝ)) (j : ℕ) : C(ℝ × ℝ, ℝ) :=
  if h : j < N then S ⟨j, h⟩ else 0

/-- Iterated rational metric composition of the adjacent slabs `p, p + 1, …, p + k`. -/
@[expose] noncomputable def gridComp {N : ℕ} (S : Fin N → C(ℝ × ℝ, ℝ)) (p : ℕ) :
    ℕ → ℝ → ℝ → ℝ
  | 0, x, y => slabAt S p (x, y)
  | k + 1, x, y => ⨆ q : ℚ, gridComp S p k x q + slabAt S (p + k + 1) (q, y)

theorem measurable_slabAt_apply {N : ℕ} (j : ℕ) (z : ℝ × ℝ) :
    Measurable fun S : Fin N → C(ℝ × ℝ, ℝ) => slabAt S j z := by
  by_cases h : j < N
  · simp only [slabAt, h, ↓reduceDIte]
    exact (continuous_eval_const z).measurable.comp (measurable_pi_apply _)
  · simp only [slabAt, h, ↓reduceDIte]
    exact measurable_const

theorem measurable_gridComp {N : ℕ} (p k : ℕ) (x y : ℝ) :
    Measurable fun S : Fin N → C(ℝ × ℝ, ℝ) => gridComp S p k x y := by
  induction k generalizing y with
  | zero => exact measurable_slabAt_apply p (x, y)
  | succ k ih =>
    exact Measurable.iSup fun q => (ih q).add (measurable_slabAt_apply _ _)

variable {n : ℕ} (t : Fin n → ℝ) (ht : StrictMono t)

/-- The adjacent slabs `K_{t_j, t_{j+1}}`, `j < n - 1`, of a field on the grid `t`. -/
@[expose] def gridSlabs (K : Field) : Fin (n - 1) → C(ℝ × ℝ, ℝ) := fun j =>
  fieldSlab (t ⟨j, by omega⟩) (t ⟨j + 1, by omega⟩) (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))) K

theorem measurable_gridSlabs : Measurable (gridSlabs t ht) :=
  Measurable.of_eval fun _ => measurable_fieldSlab _ _ _

theorem slabAt_gridSlabs (K : Field) (j : ℕ) (hj : j + 1 < n) (z : ℝ × ℝ) :
    slabAt (gridSlabs t ht K) j z =
      fieldAt K (t ⟨j, by omega⟩) (t ⟨j + 1, hj⟩) (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
        z.1 z.2 := by
  simp only [slabAt, show j < n - 1 by omega, ↓reduceDIte, gridSlabs, fieldSlab_apply]

theorem fieldAt_congr {K : Field} {s t s' t' : ℝ} (h₁ : s = s') (h₂ : t = t') (hst : s < t)
    (hst' : s' < t') (x y : ℝ) : fieldAt K s t hst x y = fieldAt K s' t' hst' x y := by
  subst h₁ h₂
  rfl

/-- On the metric-composition event, a field value at two grid times is the iterated rational
composition of the adjacent slabs. -/
theorem fieldAt_eq_gridComp_of {K : Field}
    (hK : ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
      IsLUB (range fun z => fieldAt K s u hsu x z + fieldAt K u t hut z y)
        (fieldAt K s t (hsu.trans hut) x y))
    (p k : ℕ) (hpk : p + k + 1 < n) (x y : ℝ) :
    fieldAt K (t ⟨p, by omega⟩) (t ⟨p + k + 1, hpk⟩) (ht (Fin.mk_lt_mk.mpr (by omega))) x y =
      gridComp (gridSlabs t ht K) p k x y := by
  induction k generalizing y with
  | zero => exact (slabAt_gridSlabs t ht K p hpk (x, y)).symm
  | succ k ih =>
    have hsu : t ⟨p, by omega⟩ < t ⟨p + k + 1, by omega⟩ := ht (Fin.mk_lt_mk.mpr (by omega))
    have hut : t ⟨p + k + 1, by omega⟩ < t ⟨p + (k + 1) + 1, hpk⟩ :=
      ht (Fin.mk_lt_mk.mpr (by omega))
    have hlub := hK _ _ _ x y hsu hut
    rw [← ciSup_rat_eq_of_isLUB (show Continuous fun z => fieldAt K _ _ hsu x z + fieldAt K _ _ hut
      z y
      from (fieldRow _ _ hsu x K).continuous.add (fieldColumn _ _ hut y K).continuous) hlub]
    · simp only [gridComp]
      refine iSup_congr fun q => ?_
      rw [← ih (by omega) q, slabAt_gridSlabs t ht K (p + k + 1) (by omega) ((q : ℝ), y)]
      rfl

/-- **Grid representation.** Under `metric_composition μ`, almost surely, for all grid indices
`p < q` and all `x, y`, `K(x, t_p; y, t_q) = gridComp (gridSlabs K) p (q - p - 1) x y`. -/
theorem ae_fieldAt_eq_gridComp {μ : FieldLaw} (hμ : metric_composition μ) :
    ∀ᵐ K ∂(μ : Measure Field), ∀ (p q : Fin n) (hpq : p < q) (x y : ℝ),
      fieldAt K (t p) (t q) (ht hpq) x y = gridComp (gridSlabs t ht K) p (q - p - 1) x y := by
  filter_upwards [hμ] with K hK p q hpq x y
  have hq : (q : ℕ) = p + ((q : ℕ) - p - 1) + 1 := by
    have := Fin.lt_def.mp hpq
    omega
  have h := fieldAt_eq_gridComp_of t ht hK p ((q : ℕ) - p - 1) (by omega) x y
  have hq' : q = ⟨p + ((q : ℕ) - p - 1) + 1, by omega⟩ := Fin.ext hq
  rw [← h]
  exact fieldAt_congr rfl (congrArg t hq') _ _ x y

end KPZIdentification.DZ

end
