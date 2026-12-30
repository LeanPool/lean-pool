/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.CharP.Pi
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.EqualLinesOrbit
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.LatticeChart

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Under `Grading.SpansLattice`, the inclusion U(X) → U(V) maps a congruence
subgroup mod π into `Kf`; base case of the support bound. -/

@[expose] public section

namespace GRH

open Filling Matrix Space
variable {E X ι} [Field E] [CMType E] [Fintype ι] {ε s N} {V : Space E ι ε}
  (Y : Grading V N (X ⊕ _) s) {a π}
attribute [local simp] mul_assoc flagOrder BlockTriangular gradedLatticeBasis diagonal coe_divStar
  division_def

/-- A translate lying in the chosen compact subgroup gives a near-line witness at depth zero. -/
lemma Grading.hasNearLines_zero {x Q K n} (hL : Y.SpansLattice a π (divStar a ^ n)) (l : K ≤ Kf ..)
    (H : ∃ r ∈ Y.besselFin, r * x ∈ K) : Y.HasNearLines a Q n 0 x := by
  obtain ⟨⟨k, h, e⟩, r, hr, hk⟩ := hL, inv_surjective.exists.1 H
  refine ⟨_ * r * _ * (V.xFin * k⁻¹), _, ⟨.mul (M := V.ratCoordMatrixFin r) ?t ?g, by
    simpa using mul_mem h (l hk), (mul_apply_string_of_blockTriangular ?t ?g · |>.trans ?_)⟩,
    fun _ _ ↦ by rw [sub_self]; simp⟩ <;> simp [besselFin,
    mem_besselGroup_iff, ratCoordMatrix_inr, apply_ite, ↓reindex_equiv
    Y.indexEquiv] at hr <;> simp [reindex_equiv Y.indexEquiv, apply_ite Units.val, *] <;> grind

variable [Fintype X]

private lemma inclXFin_sub_one_eq {u : unitary (𝔸f E)} (hL : Y.SpansLattice a π u) :
    ∃ R : Matrix (X ⊕ Unit) ι (𝔸f E), IsIntMatrix (Ô E) R ∧ ∀ h : Gf E (X ⊕ Unit),
      (Y.inclXFin h).val.val - 1 = Rᴴ * ((if Odd s then
        scaleAt π⁻¹.val (Sum.inr ()) * ((h.val.val - 1) * scaleAt (star π⁻¹.val) (Sum.inr ()))
        else h.val.val - 1) * R) := by
  -- In rational coordinates the element acts as `h` on `X ⊕ Unit` and as `1` on the string, so its
  -- matrix is `1 + Aᴴ (h - 1) A`, with `A` the rows of `V.xFin = gradedLatticeBasis · k` indexed by
  -- `X ⊕ Unit`. These are the rows `R` of `k`, the last divided by `star π` when `s` is odd.
  obtain ⟨k, hk, xFin_eq⟩ := hL
  set e : (X ⊕ Unit) ⊕ Fin s ≃ ι := Y.indexEquiv with he
  set R : Matrix (X ⊕ Unit) ι (𝔸f E) := of fun x ↦ k.val (e (Sum.inl x)) with hR
  refine ⟨R, fun x ↦ hk.isIntMatrix _, fun h ↦ ?_⟩
  have h_conj : (Y.inclXFin h).val.val - 1 =
      V.xFin⁻¹ * (V.ratCoordMatrixFin (Y.inclXFin h) - 1) * V.xFin := by
    simp [ratCoordMatrixFin, sub_mul, mul_sub, mul_assoc]
  set D : Matrix (X ⊕ Unit) (X ⊕ Unit) (𝔸f E) :=
    if Odd s then scaleAt (star π⁻¹.val) (Sum.inr ()) else 1 with hD
  -- The Gram matrix times `(h ⊕ 1) - 1` lives on the block `X ⊕ Unit`, where it is `h - 1`.
  have h_block : V.J.map (algebraMap E (𝔸f E)) * (gradedBlocks e e h.val.val 1 - 1) =
      reindex e e (fromBlocks (h.val.val - 1) 0 0 0) := by
    apply Matrix.ext
    intro i j
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := e.surjective i, e.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Y.gram_eq, ← he, gradedGram, Matrix.one_apply, mul_sub, Matrix.mul_apply,
        ← e.sum_comp]
  -- The rows of `V.xFin` in that block are those of `R`, the last divided by `star π` for odd `s`.
  have h_rows : V.xFin.val.submatrix (e ∘ Sum.inl) id = D * R := by
    apply Matrix.ext
    intro x j
    cases x <;> by_cases hs : Odd s <;>
      simp [xFin_eq, hD, hR, hs, Matrix.mul_apply, ← e.sum_comp]
  have h_restrict (A : Matrix (X ⊕ Unit) (X ⊕ Unit) (𝔸f E)) :
      V.xFin.valᴴ * reindex e e (fromBlocks A 0 0 0) * V.xFin.val = (D * R)ᴴ * A * (D * R) := by
    rw [← h_rows]
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, ← e.sum_comp]
  rw [h_conj, Units.inv_eq_of_mul_eq_one_left gram_xFin, Y.ratCoordMatrixFin_inclXFin,
    Matrix.mul_assoc _ (V.J.map _), h_block, h_restrict, hD]
  have adjoint : (scaleAt (star π⁻¹.val) (Sum.inr ()) : Matrix (X ⊕ Unit) _ (𝔸f E))ᴴ =
      scaleAt π⁻¹.val (Sum.inr ()) := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    · subst j
      by_cases last : i = Sum.inr () <;> simp [last]
    · simp [eq, Ne.symm eq]
  split
  · simp only [conjTranspose_mul, Matrix.mul_assoc, adjoint]
  · simp [Matrix.mul_assoc]

/-- The grading inclusion carries the indicated congruence subgroup into the finite level. -/
lemma Grading.inclXFin_mem_Kf {P u h} (hL : Y.SpansLattice a π u) (p : IsSplitSquarefree P N π)
    (H : h.val ∈ congruenceGL (Ô E ∙ ↑π) .inr) : Y.inclXFin h ∈ Kf .. := by
  obtain ⟨R, integral, matrix⟩ := inclXFin_sub_one_eq Y hL
  have entries := matrix h
  by_cases odd : Odd s
  · have step := isIntMatrix_scaleAt_sub_one π (Sum.inr ()) (by grind [IsSplitSquarefree]) H
    simp only [ite_eq_left odd] at entries
    rw [mem_Kf, ← sub_add_cancel (Y.inclXFin h).val.val 1, entries]
    exact (integral.isInt_conjTranspose.mul (step.mul integral)).add .one
  · have step := H.1.isIntMatrix.sub .one
    simp only [ite_eq_right odd] at entries
    rw [mem_Kf, ← sub_add_cancel (Y.inclXFin h).val.val 1, entries]
    exact (integral.isInt_conjTranspose.mul (step.mul integral)).add .one

end GRH
