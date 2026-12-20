/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.ExtendPattern

/-! Equation (1) before quotienting by relabelling. The two marks may differ
and each active position may have any number of inactive leaves. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

noncomputable section Density

variable {A B V : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The degree deficit at the image of an active position, as in (1). -/
def deficit (v : V) : ℝ := 1 - (H.degree v : ℝ) / D

/-- The weight contributed by a single mark. -/
def markWeight (p : A × A) (π : A → V) : ℝ :=
  weightAt H w (π p.1) (π p.2)

/-- The contribution of a map to the numerator of (1) before testing adjacency. -/
def mapWeight (p q : A × A) (leaves : A → ℕ) (π : A → V) : ℝ :=
  markWeight H w p π * markWeight H w q π *
    ∏ i, deficit H D (π i) ^ leaves i

/-- The unnormalised sum in (1). -/
def numerator (adj : A → A → Bool) (p q : A × A) (leaves : A → ℕ) : ℝ :=
  ∑ π : A → V, if RespectsAdjacency H adj π then mapWeight H w D p q leaves π else 0

/-- The density in (1) before choosing a canonical representative. -/
def density (adj : A → A → Bool) (p q : A × A) (leaves : A → ℕ) : ℝ :=
  numerator H w D adj p q leaves / (2 * (D : ℝ) ^ (Fintype.card A - 2) * W₂ H w)

omit [DecidableEq V] in
theorem density_eq_tK (K : Pattern) :
    density H w D K.data.adjacent K.data.firstMark K.data.secondMark
      (fun i => (K.data.leaves i).val) = tK K H w D := by
  simp only [density, numerator, mapWeight, deficit, markWeight, tK, Pattern.Active,
    Fintype.card_fin, Faithful, RespectsAdjacency]
  congr 1
  exact Finset.sum_congr rfl fun π _ => by split_ifs <;> rfl

omit [DecidableEq V] in
theorem density_swap (adj : A → A → Bool) (p q : A × A) (leaves : A → ℕ) :
    density H w D adj p q leaves = density H w D adj q p leaves := by
  simp only [density, numerator, mapWeight, mul_comm (markWeight H w p _) (markWeight H w q _)]

/-- The two orientations of a mark count the same edge weight. -/
def MarkRel (σ : A ≃ B) (p : A × A) (q : B × B) : Prop :=
  (σ p.1, σ p.2) = q ∨ (σ p.2, σ p.1) = q

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] in
theorem markWeight_relabel (σ : A ≃ B) (p : A × A) (q : B × B)
    (h : MarkRel σ p q) (π : A → V) :
    markWeight H w p π = markWeight H w q (π ∘ σ.symm) := by
  rcases h with h | h
  · rw [← h]
    simp [markWeight]
  · rw [← h]
    simpa [markWeight] using weightAt_comm (H := H) (w := w) (π p.1) (π p.2)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem respectsAdjacency_relabel (σ : A ≃ B)
    (adjA : A → A → Bool) (adjB : B → B → Bool)
    (hAdj : ∀ i j, adjA i j = adjB (σ i) (σ j)) (π : A → V) :
    RespectsAdjacency H adjA π ↔ RespectsAdjacency H adjB (π ∘ σ.symm) := by
  constructor
  · intro h i j hij
    simpa only [Function.comp_apply, hAdj, σ.apply_symm_apply] using
      h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  · intro h i j hij
    simpa only [Function.comp_apply, hAdj, σ.symm_apply_apply] using
      h (σ i) (σ j) (σ.injective.ne hij)

omit [DecidableEq V] in
/-- Relabelling active positions and reorienting marks preserve (1). -/
theorem density_relabel (σ : A ≃ B) (adjA : A → A → Bool) (adjB : B → B → Bool)
    (p q : A × A) (p' q' : B × B) (leavesA : A → ℕ) (leavesB : B → ℕ)
    (hAdj : ∀ i j, adjA i j = adjB (σ i) (σ j))
    (hLeaves : ∀ i, leavesA i = leavesB (σ i))
    (hp : MarkRel σ p p') (hq : MarkRel σ q q') :
    density H w D adjA p q leavesA = density H w D adjB p' q' leavesB := by
  unfold density numerator
  rw [Fintype.card_congr σ]
  congr 1
  apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl V))
  intro π
  change (if RespectsAdjacency H adjA π then mapWeight H w D p q leavesA π else 0) =
    (if RespectsAdjacency H adjB (π ∘ σ.symm) then
      mapWeight H w D p' q' leavesB (π ∘ σ.symm) else 0)
  refine ite_congr (propext (respectsAdjacency_relabel H σ adjA adjB hAdj π)) ?_ (fun _ => rfl)
  intro _
  unfold mapWeight
  rw [markWeight_relabel H w σ p p' hp, markWeight_relabel H w σ q q' hq]
  have hprod :
      (∏ i : A, deficit H D (π i) ^ leavesA i) =
        ∏ i : B, deficit H D (π (σ.symm i)) ^ leavesB i := by
    apply Fintype.prod_equiv σ
    intro i
    simp [hLeaves]
  simpa only [Function.comp_apply] using congrArg
    (fun x => markWeight H w p' (π ∘ σ.symm) * markWeight H w q' (π ∘ σ.symm) * x) hprod

omit [DecidableEq V] in
/-- The mark order is immaterial when (1) is passed to a canonical pattern. -/
theorem density_relabel_or_swap (σ : A ≃ B) (adjA : A → A → Bool) (adjB : B → B → Bool)
    (p q : A × A) (p' q' : B × B) (leavesA : A → ℕ) (leavesB : B → ℕ)
    (hAdj : ∀ i j, adjA i j = adjB (σ i) (σ j))
    (hLeaves : ∀ i, leavesA i = leavesB (σ i))
    (hMarks : (MarkRel σ p p' ∧ MarkRel σ q q') ∨ (MarkRel σ p q' ∧ MarkRel σ q p')) :
    density H w D adjA p q leavesA = density H w D adjB p' q' leavesB := by
  rcases hMarks with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact density_relabel H w D σ adjA adjB p q p' q' leavesA leavesB hAdj hLeaves hp hq
  · rw [density_swap H w D adjB p' q' leavesB]
    exact density_relabel H w D σ adjA adjB p q q' p' leavesA leavesB hAdj hLeaves hp hq

end Density

end EN.Certificate
