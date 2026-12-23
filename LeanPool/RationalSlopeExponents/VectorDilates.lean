/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Running
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Transfer scalar estimates to an arbitrary rational vector space.
The linear functional need only separate one finite set. -/

@[expose] public section

noncomputable section
namespace Slopes.Vectors
open Finset Dilates Slopes.Dilation Interpolation
variable {V : Type} [AddCommGroup V] [Module ℚ V]

open Classical in
lemma nonzero (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ x ∈ S, x ≠ 0 → f x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases h : a = 0
    · refine ⟨f, fun x hx hn ↦ hf x ?_ hn⟩
      exact (mem_insert.mp hx).resolve_left (fun e ↦ hn (e.trans h))
    have ha := mt (Module.forall_dual_apply_eq_zero_iff ℚ a).mp h
    push Not at ha
    obtain ⟨g, hg⟩ := ha
    obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ((insert a S).image (fun x ↦ -f x / g x))
    refine ⟨f + r • g, fun x hx hn he ↦ ?_⟩
    change f x + r * g x = 0 at he
    by_cases hv : g x = 0
    · rw [hv, mul_zero, add_zero] at he
      rcases mem_insert.mp hx with rfl|hx
      · exact hg hv
      exact hf x hx hn he
    exact hr (mem_image.mpr ⟨x, hx, (div_eq_iff hv).mpr (by linarith)⟩)

open Classical in
lemma separate (A : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, Set.InjOn f ↑A := by
  obtain ⟨f, hf⟩ := nonzero (minus A A)
  refine ⟨f, fun x hx y hy he ↦ ?_⟩
  by_contra hn
  exact hf _ (minus_iff.mpr ⟨x, hx, y, hy, rfl⟩)
    (sub_ne_zero.mpr hn) (by rw [map_sub, he, sub_self])

open Classical in
/-- The pointwise difference between A and its scalar multiple in a rational vector space. -/
def diff (A : Finset V) (r : ℚ) := minus A (A.image (r • ·))

open Classical in
lemma compatible (A : Finset V) (r : ℚ) (f : V →ₗ[ℚ] ℚ) :
    (diff A r).image f = minus (A.image f) (scale r (A.image f)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, w, hw, rfl⟩ := minus_iff.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    exact minus_iff.mpr ⟨_, mem_image_of_mem f hx, _,
      mem_image_of_mem (r * ·) (mem_image_of_mem f hy), by simp⟩
  intro hz
  obtain ⟨u, hu, v, hv, rfl⟩ := minus_iff.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
  exact mem_image.mpr ⟨_, minus_iff.mpr ⟨x, hx, _, mem_image_of_mem (r • ·) hy, rfl⟩, by simp⟩

variable {A : Finset V} {R : List ℚ} {s : ℚ} {D C : ℕ} {K : ℝ}

open Classical in
theorem transfer (hs : Bound R s C) (ha : A.Nonempty) (hk : 1 ≤ K)
    (h₁ : ((minus A A).card : ℝ) ≤ K * A.card)
    (hr : ∀ r ∈ R, ((diff A r).card : ℝ) ≤ K * A.card) :
    ((diff A s).card : ℝ) ≤ K ^ C * A.card := by
  obtain ⟨f, hf⟩ := separate (A ∪ diff A s)
  have ha' : (A.image f).card = A.card :=
    card_image_of_injOn (fun _ hx _ hy ↦ hf (mem_union_left _ hx) (mem_union_left _ hy))
  have ht : ((diff A s).image f).card = (diff A s).card :=
    card_image_of_injOn (fun _ hx _ hy ↦ hf (mem_union_right _ hx) (mem_union_right _ hy))
  have good (r) (h : ((diff A r).card : ℝ) ≤ K * A.card) : Good (A.image f) r K := by
    unfold Good
    rw [← compatible, ha']
    exact (Nat.cast_le.mpr card_image_le).trans h
  have hh := hs _ (ha.image f) K hk (good 1 (by simpa [diff] using h₁))
    (fun r h ↦ good r (hr r h))
  unfold Good at hh
  rwa [← compatible, ht, ha'] at hh

open Classical in
theorem polynomial (he : Eval R D D s) (ha : A.Nonempty) (hk : 1 ≤ K)
    (h₁ : ((minus A A).card : ℝ) ≤ K * A.card)
    (hr : ∀ r ∈ R, ((diff A r).card : ℝ) ≤ K * A.card) :
    ((diff A s).card : ℝ) ≤ K ^ rowBudget R.length D * A.card :=
  transfer (polynomial_rows he) ha hk h₁ hr

open Classical in
theorem rational (he : Ratio R s D) (ha : A.Nonempty) (hk : 1 ≤ K)
    (h₁ : ((minus A A).card : ℝ) ≤ K * A.card)
    (hr : ∀ r ∈ R, ((diff A r).card : ℝ) ≤ K * A.card) :
    ((diff A s).card : ℝ) ≤ K ^ (2 * rowBudget R.length D) * A.card :=
  transfer (ratio_rows he) ha hk h₁ hr

end Slopes.Vectors
