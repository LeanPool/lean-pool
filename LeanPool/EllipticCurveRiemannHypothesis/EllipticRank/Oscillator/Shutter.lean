/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Standard
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Glaze.Scope
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Share

/-! # Projection and permutation matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open scoped Classical in
theorem Glaze.swap_finset {I : Type*} (s t : Finset I) (h : s.card = t.card) :
    ∃ σ : Equiv.Perm I, ∀ i, σ i ∈ t ↔ i ∈ s := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ e)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨σ,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
  · obtain ⟨j,hj⟩ := e.surjective ⟨_,hi⟩
    have : σ j = σ i := (hσ j).trans (congrArg Subtype.val hj)
    rw [← σ.injective this]; exact j.property
  · have hj : σ i = e ⟨i,hi⟩ := hσ ⟨i,hi⟩
    rw [hj]; exact (e _).property

namespace Glaze
namespace Film
variable {I : Type}

open scoped Classical in
/-- The diagonal real matrix projecting onto the coordinates in `s`. -/
def mask (s : Finset I) : Matrix I I ℝ :=
  Matrix.diagonal (fun i => if i ∈ s then 1 else 0)

open scoped Classical in
/-- The permutation matrix of `σ`, with entry one where `σ i = j`. -/
def spin (σ : Equiv.Perm I) : Matrix I I ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

variable [Fintype I]

omit [Fintype I] in
open scoped Classical in
lemma mask_guard [Finite I] (s : Finset I) : Guard 0 (mask s) := by
  cases nonempty_fintype I
  exact Guard.diagonal _ le_rfl (by intro; split <;> simp)

omit [Fintype I] in
open scoped Classical in
lemma spin_guard [Finite I] (σ : Equiv.Perm I) : Guard 0 (spin σ) := by
  cases nonempty_fintype I
  apply Guard.iff.mpr
  intro i
  rw [Finset.sum_eq_single (σ i)]
  · simp [spin,weight]
  · intro j _ h; simp [spin,h.symm]
  · simp

open scoped Classical in
lemma read (s : Finset I) (M : Matrix I I ℝ) (i j) : (mask s * M) i j = if i ∈ s then M i j else
    0 := by
  by_cases h : i ∈ s <;> simp [mask,Matrix.diagonal_mul,h]

open scoped Classical in
lemma move (σ : Equiv.Perm I) (M : Matrix I I ℝ) (i j) : (spin σ * M) i j = M (σ i) j := by
  simp [spin,Matrix.mul_apply]

open scoped Classical in
lemma exchange (s t : Finset I) (h : s.card = t.card) :
    ∃ F G : Matrix I I ℝ, Guard 0 F ∧ Guard 0 G ∧ mask s = F * (mask t * G) := by
  obtain ⟨σ,g⟩ := Glaze.swap_finset s t h
  refine ⟨_,_,spin_guard σ,spin_guard σ.symm,?_⟩
  ext i j
  rw [move,read]
  simp only [g]
  simp [mask, Matrix.diagonal_apply, spin]
  split_ifs <;> rfl

end Film
end Glaze
namespace Square.Params
open NSA HFinset Glaze

variable (z : Params)

open scoped Classical in
/-- The internal version of the diagonal projection matrix onto `s`. -/
@[internal] def shutter (s : HFinset z.coords) : z.realGrid := ★(Glaze.Film.mask s)

open scoped Classical in
lemma coords_nonempty : Nonempty z.coords := by zstd z; infer_instance

open scoped Classical in
theorem shutter_scoped (s) : z.Scoped 0 (z.shutter s) := by
  zstd z
  exact Glaze.Film.mask_guard s

open scoped Classical in
theorem shutter_fix (s) (M : z.realGrid) (h : ∀ i j, i ∉ s → M i j = 0) :
    z.shutter s * M = M := by
  zstd z with h
  ext i j; rw [Film.read]; split
  · rfl
  · exact (h i j ‹_›).symm

open scoped Classical in
theorem shutter_univ : z.shutter (univ _) = 1 := by
  zstd z
  ext i j
  simp [Film.mask,Matrix.diagonal_apply,Matrix.one_apply]

open scoped Classical in
theorem shutter_idem (s) : z.shutter s * z.shutter s = z.shutter s := by
  zstd z
  ext i j; rw [Film.read]; split
  · rfl
  · simp [Film.mask,Matrix.diagonal_apply, ‹¬ i ∈ s›]

open scoped Classical in
theorem shutter_disjoint (s t) (h : Separate s t) :
    z.shutter s * z.shutter t = 0 ∧ z.shutter (s ∪ t) = z.shutter s + z.shutter t := by
  zstd z with h
  constructor
  · ext i j; rw [Film.read]; split
    · simp [Film.mask,Matrix.diagonal_apply, Finset.disjoint_left.mp h ‹i ∈ s›]
    · rfl
  · ext i j
    by_cases e : i ∈ s
    · simp [Film.mask, Matrix.diagonal_apply,e,Finset.disjoint_left.mp h e]
    · simp [Film.mask, Matrix.diagonal_apply,e]
      split_ifs <;> rfl

open scoped Classical in
theorem shutter_exchange (s t : HFinset z.coords) (h : card s = card t) :
    ∃ F G, z.Scoped 0 F ∧ z.Scoped 0 G ∧ z.shutter s = F * (z.shutter t * G) := by
  zstd z with h; exact Glaze.Film.exchange _ _ h

end Square.Params
end OAI.NumberTheory.RankCircuits
