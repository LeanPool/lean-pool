/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Model

/-! # Iterated differentiation by generators with the latest letter first -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

/-- The derivative of a map along the field labeled by a single letter. -/
def along (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (i : ι) (f : F → F) (y : F) :=
  fderiv ℝ f y (coordinateWord V (.leaf i) y)

/-- Iterated differentiation along the fields in a word. -/
def iterate (V : ι → VectorForm.Field 𝓘(ℝ, F) F) :
    {k : ℕ} → (Fin k → ι) → (F → F) → F → F
  | 0, _, f => f
  | _+1, w, f => iterate V (Fin.tail w) (along V (w 0) f)

omit [Fintype ι] in
theorem smooth_along (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (i : ι) (c : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along V i f) :=
  (c.fderiv_right (by simp)).clm_apply
    (contMDiff_vectorSpace_iff_contDiff.mp (V i).property)

omit [Fintype ι] in
theorem smooth_iterate (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (w : Fin k → ι) (c : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iterate V w f) := by
  induction k generalizing f with
  | zero => exact c
  | succ k ih => exact ih _ (smooth_along V (w 0) c)

/-- The term of a given degree obtained by pairing word derivatives with signature
coefficients. -/
def term (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (φ : E → Axis ι N → ℝ)
    (f : F → F) (k : ℕ) (y : F) (x : E) :=
  ∑ w : Fin k → ι, read N w (φ x) • iterate V w f y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem term_zero (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (φ : E → Axis ι N → ℝ)
    (f : F → F) (y : F) (x : E) : term V φ f 0 y x = f y := by
  simp [term,read,iterate]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem term_origin (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (e : φ 0 = 0)
    (f : F → F) (k : ℕ) (y : F) : term V φ f (k+1) y 0 = 0 := by
  simp [term,e,read_zero]

omit [FiniteDimensional ℝ E] in
theorem smooth_term (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (h : ContDiff ℝ ∞ φ) (c : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (term V φ f k).uncurry :=
  ContDiff.sum fun w _ => ((smooth_read _ w).comp (h.comp contDiff_snd)).smul
    ((smooth_iterate V w c).comp contDiff_fst)

end
end LiYau.Signature
