/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBornRuleDerivation at exact revision
5f66a5b8cbee6eedd7d631f214adfcc77788992f.
Preserve the upstream MIT repository license notice.
-/
module

public import LeanPool.C19Born.TauCetiComparison
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Exact independent orthogonal projections for both native rest-input
spin filters. The reference complex amplitudes determine the native axis
and the external one-dimensional subspace before either projection is
evaluated. This is a two-outcome mathematical weight comparison; it does
not derive a physical detector event or probability distribution. -/

@[expose] public section

noncomputable section
namespace C19Born.MathlibProjectionComparison
open LeanDirac C19Pauli C19Born.Angles C19Born.TauCetiComparison
open scoped InnerProductSpace ComplexConjugate

/-- The complex span of the native readout of the reference spinor. -/
def referenceLine (w : UniformCell2) : Submodule ℂ Carrier := ℂ ∙ readInput w

/-- The native positive filter is the actual Mathlib orthogonal projection
onto the ray of the reference, including normalization for non-unit inputs. -/
theorem positive_filter_eq (v w : UniformCell2) (hw : w ≠ 0) :
    readInput (filter2 (axis w) 1 v) =
      (referenceLine w).starProjection (readInput v) := by
  unfold referenceLine
  rw [Submodule.starProjection_singleton ℂ, read_norm_sq, inner_readout]
  apply WithLp.ofLp_injective
  funext j
  change filter2 (axis w) 1 v j =
    ((conj (w 0) * v 0 + conj (w 1) * v 1) / (uniformCell2Density w : ℂ)) * w j
  have hn := (positive_source_density w hw).ne'
  fin_cases j <;> apply Complex.ext <;>
    simp [filter2, block, axis, Complex.mul_re, Complex.mul_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
    field_simp [hn] <;>
    simp only [uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply] <;> ring

theorem native_filters_sum (v w : UniformCell2) :
    readInput (filter2 (axis w) 1 v) + readInput (filter2 (axis w) (-1) v) =
      readInput v := by
  apply WithLp.ofLp_injective
  funext j
  change filter2 (axis w) 1 v j + filter2 (axis w) (-1) v j = v j
  simp [filter2]
  ring

/-- The opposite native filter is not merely an assigned probability: it
is the independent orthogonal projection on the complementary subspace. -/
theorem negative_filter_eq (v w : UniformCell2) (hw : w ≠ 0) :
    readInput (filter2 (axis w) (-1) v) =
      (referenceLine w)ᗮ.starProjection (readInput v) := by
  have h := native_filters_sum v w
  rw [positive_filter_eq v w hw] at h
  exact add_left_cancel (h.trans (Submodule.starProjection_add_starProjection_orthogonal
    (K := referenceLine w) (readInput v)).symm)

/-- Both operators are actual symmetric idempotent Mathlib projections;
their ranges are complementary orthogonal subspaces and they sum to the
identity on the full Hilbert carrier. -/
theorem independent_projection_pair (w : UniformCell2) :
    (referenceLine w).starProjection.IsSymmetricProjection ∧
      (referenceLine w)ᗮ.starProjection.IsSymmetricProjection ∧
      ∀ v : Carrier, (referenceLine w).starProjection v +
        (referenceLine w)ᗮ.starProjection v = v := by
  exact ⟨Submodule.isSymmetricProjection_starProjection _,
    Submodule.isSymmetricProjection_starProjection _,
    fun v => Submodule.starProjection_add_starProjection_orthogonal v⟩

theorem independent_norm_partition (v w : UniformCell2) (hw : w ≠ 0) :
    uniformCell2Density v =
      uniformCell2Density (filter2 (axis w) 1 v) +
      uniformCell2Density (filter2 (axis w) (-1) v) := by
  rw [← read_norm_sq v, ← read_norm_sq (filter2 (axis w) 1 v),
    ← read_norm_sq (filter2 (axis w) (-1) v), positive_filter_eq v w hw,
    negative_filter_eq v w hw]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection (readInput v) (referenceLine w)

/-- Normalized squared norms of both independent orthogonal projections
are the actual component-to-total charges derived from the native action. -/
theorem native_charge_to_projector_norms (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0) :
    componentCharge L v (axis w) 1 / actionCharge (rest L v) =
      ‖(referenceLine w).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 ∧
    componentCharge L v (axis w) (-1) / actionCharge (rest L v) =
      ‖(referenceLine w)ᗮ.starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 := by
  rw [← positive_filter_eq v w hw, ← negative_filter_eq v w hw,
    read_norm_sq, read_norm_sq, read_norm_sq,
    component_ratio L hv, component_ratio L hv]
  exact ⟨(agreement L hv (axis w) 1 false).2.symm,
    (agreement L hv (axis w) (-1) false).2.symm⟩

/-- The independent projector norm weights and independent projective ray
transition probability give the same two normalized probabilities, and the
sum is exactly one. -/
theorem independent_projector_ray_probabilities (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0) :
    let p := (sourceRay w hw).rayTransitionProbability (sourceRay v hv)
    let a := ‖(referenceLine w).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2
    let b := ‖(referenceLine w)ᗮ.starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2
    a = p ∧ b = 1 - p ∧ a + b = 1 := by
  intro p a b
  have h := native_charge_to_projector_norms L v w hv hw
  have q := native_charge_to_reference_ray L v w hv hw
  have ha : a = p := h.1.symm.trans q.1
  have hb : b = 1 - p := h.2.symm.trans q.2
  exact ⟨ha, hb, by rw [ha, hb]; ring⟩

/-- The original coordinate-basis outcomes in particular coincide with
Mathlib's independent unit-vector orthogonal projectors, for either label
and all nonzero prepared rest inputs. -/
theorem coordinate_projection_probability (v : UniformCell2) (hv : v ≠ 0) (j : Fin 2) :
    ‖(ℂ ∙ coordinateBasis j).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 =
      importedProbability v hv j := by
  rw [Submodule.starProjection_unit_singleton ℂ (coordinate_norm j), coordinate_inner,
    norm_smul, coordinate_norm, mul_one, Complex.sq_norm, read_norm_sq,
    imported_probability_eq]

theorem coordinate_native_outcomes (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) =
      ‖(ℂ ∙ coordinateBasis j).starProjection (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 :=
  (native_charge_to_ray L v hv j).trans (coordinate_projection_probability v hv j).symm

end C19Born.MathlibProjectionComparison
