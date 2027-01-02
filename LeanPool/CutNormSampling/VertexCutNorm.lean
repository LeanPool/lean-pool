/-
Copyright (c) 2026 Christophe Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christophe Vuong
-/
module

public import LeanPool.CutNormSampling.FaceCoordinates

/-!
# The vertex cut norm of a kernel

A kernel is a function of the coordinates indexed by the nonempty proper subsets of `Fin k`. Its
vertex cut norm tests it against products of `k` functions with values in `[0, 1]`, where the
function number `i` only reads the coordinate of the vertex `i`. For `k = 2` this is the cut norm of
graphons, in its form with test functions.

The kernels are not assumed symmetric, and the norm does not see the coordinates of the faces with
two or more vertices, except through the kernel. For `k ≥ 3` it is weaker than the norms used for
counting lemmas.

## Main definitions

* `IsVertexCutTest`, `vertexCutNorm`.

## Main results

* `abs_integral_mul_prod_le_vertexCutNorm`: each test is at most the norm.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {k : ℕ}

/-- The test functions of the vertex cut norm: `u_i` is measurable, has values in `[0, 1]` and only
reads the coordinate of the vertex `i`. -/
structure IsVertexCutTest (u : Fin k → (LowerFace (Fin k) k → I) → ℝ) : Prop where
  measurable : ∀ i, Measurable (u i)
  mem_Icc : ∀ i x, u i x ∈ Set.Icc (0 : ℝ) 1
  dependsOn : ∀ i, DependsOn (u i) {s | s.val = {i}}

/-- The **vertex cut norm** of a kernel. -/
noncomputable def vertexCutNorm (K : (LowerFace (Fin k) k → I) → ℝ) : ℝ :=
  ⨆ u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsVertexCutTest u},
    |∫ x, K x * ∏ i, u.val i x|

/-- The defining bound of the vertex cut norm, for a kernel bounded by `C`. -/
theorem abs_integral_mul_prod_le_vertexCutNorm {K : (LowerFace (Fin k) k → I) → ℝ} {C : ℝ}
    (hK : ∀ x, |K x| ≤ C) {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} (hu : IsVertexCutTest u) :
    |∫ x, K x * ∏ i, u i x| ≤ vertexCutNorm K := by
  refine le_ciSup (f := fun u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsVertexCutTest u} =>
    |∫ x, K x * ∏ i, u.val i x|) ⟨C, ?_⟩ ⟨u, hu⟩
  rintro _ ⟨v, rfl⟩
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure (LowerFace (Fin k) k → I)))
    (f := fun x => K x * ∏ i, v.val i x) (C := C) (ae_of_all _ fun x => ?_)
  · simpa using h
  · have h0 : 0 ≤ ∏ i, v.val i x := Finset.prod_nonneg fun i _ => (v.property.mem_Icc i x).1
    have h1 : ∏ i, v.val i x ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (v.property.mem_Icc i x).1)
        fun i _ => (v.property.mem_Icc i x).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hK x)

end HypergraphLimits
