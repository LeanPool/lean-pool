/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Scale

/-! # A bracket-generating model of all iterated integrals through a given length -/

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

theorem model (ι : Type*) [Fintype ι] (N : ℕ) :
    ∃ (S : Set (Word ι)) (_ : Fintype S)
      (U : ι → VectorForm.Field 𝓘(ℝ,S → ℝ) (S → ℝ)) (φ : (S → ℝ) → Axis ι N → ℝ),
      (∀ z, BracketRank U z) ∧ ScaledMap U fields φ 1 ∧ φ 0 = 0 := by
  have d := homogeneous (ι:=ι) (N:=N)
  obtain ⟨S,h,b⟩ := Graded.basis d level_pos
  let _ := h.fintype
  let w := fun u : S => u.val
  have l (i : S) : 0 < Graded.degrees w i := Graded.length_pos _
  have g := b.degree d
  have j := b.rank d level_pos
  refine ⟨S,inferInstance,b.model,Graded.endpoint fields w level 0 1,?_,
    b.projection d level_pos 0,?_⟩
  · exact g.global_rank (realCoordinates S) l j
  exact Graded.BasisWords.origin d level_pos w 0 1

omit [Fintype ι] in
theorem read_zero (N : ℕ) (w : Fin (k + 1) → ι) : read N w 0 = 0 := by
  simp [read]

omit [FiniteDimensional ℝ E] in
open scoped Classical in
theorem read_derivative (h : ScaledMap U fields φ 1)
    (w : Fin (k + 1) → ι) (l : k < N) (i : ι) (x : E) :
    fderiv ℝ (read N w ∘ φ) x ((U i).val x) =
      if w 0 = i then read N (Fin.tail w) (φ x) else 0 := by
  let u : Axis ι N := ⟨⟨k,l⟩,w⟩
  let R : (Z) →L[ℝ] ℝ := ContinuousLinearMap.proj u
  have e : read N w = R := by funext z; simp [read,l,R,u]
  have b := h.push i x
  rw [mfderiv_eq_fderiv,one_smul] at b
  rw [e,(R.hasFDerivAt.comp x (h.smooth.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
  change R (fderiv ℝ φ x ((U i).val x)) = _
  change fderiv ℝ φ x ((U i).val x) = generator i (φ x) at b
  rw [b]
  rfl

end
end LiYau.Signature
