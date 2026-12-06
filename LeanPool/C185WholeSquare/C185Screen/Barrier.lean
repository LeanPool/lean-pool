/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Splice

/-!
# Screening barriers

Bound the probability that the replicas share no safe cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {I : Type*} [Fintype I]
/-- The left or right endpoint of a candidate cut among ten disjoint pairs of sites. -/
def endpt (j : Fin 10) (b : Bool) : Fin 20 :=
  ⟨2*j.val + if b then 1 else 0, by split <;> omega⟩
/-- Both endpoint heights of the candidate cut are at least the threshold in both replicas. -/
def safe (p : Fin 20 ↪ I) (s : ℝ) (z : Pair I) (j : Fin 10) : Prop :=
  ∀ b, s ≤ z.1 (p (endpt j b)) ∧ s ≤ z.2 (p (endpt j b))
/-- Configurations with at least five distinct sites below the threshold in the side window. -/
def low5 (p : Fin 20 ↪ I) (s : ℝ) : Set (I → ℝ) :=
  {x | ∃ f : Fin 5 ↪ Fin 20, ∀ k, x (p (f k)) < s}
omit [Fintype I] in
theorem measurable_low5 (p : Fin 20 ↪ I) (s : ℝ) : MeasurableSet (low5 p s) := by
  simp only [low5,ofPred_exists,ofPred_forall]
  measurability
theorem low5_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (hr : s ≤ r) (p : Fin 20 ↪ I) :
    (C185Collar.iid μ I).real (low5 p s) ≤ Fintype.card (Fin 5 ↪ Fin 20) * (c*s)^5 := by
  simp only [low5,ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans_eq
  simpa using Finset.sum_congr (s₁ := Finset.univ) rfl (fun (f : Fin 5 ↪ Fin 20) _ =>
    C185Collar.low_sites_mass H hs hr (f.trans p))

omit [Fintype I] in
theorem blocked (p : Fin 20 ↪ I) (s : ℝ) (z : Pair I) (h : ¬∃ j, safe p s z j) :
    z.1 ∈ low5 p s ∨ z.2 ∈ low5 p s := by
  classical
  let A (x : I → ℝ) := Finset.univ.filter fun j : Fin 10 => ∃ b, x (p (endpt j b)) < s
  have un : A z.1 ∪ A z.2 = Finset.univ := by
    ext j; simp only [Finset.mem_union,A,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    by_contra! hn
    exact h ⟨j,fun b => ⟨hn.1 b,hn.2 b⟩⟩
  have key (x) (hx : 5 ≤ (A x).card) : x ∈ low5 p s := by
    have hn : Nonempty (Fin 5 ↪ ↥(A x)) := by
      apply Function.Embedding.nonempty_of_card_le; simpa using hx
    let f := hn.some
    have hh (k : Fin 5) : ∃ b, x (p (endpt (f k).val b)) < s :=
      (Finset.mem_filter.mp (f k).property).2
    let g (k : Fin 5) := endpt (f k).val (hh k).choose
    refine ⟨⟨g,?_⟩,fun k => (hh k).choose_spec⟩
    intro i j eq
    apply f.injective; apply Subtype.ext; apply Fin.ext
    have he := congrArg Fin.val eq
    dsimp [g,endpt] at he
    split at he <;> split at he <;> omega
  have hc := Finset.card_union_le (A z.1) (A z.2)
  rw [un] at hc
  have h10 : Finset.univ.card (α := Fin 10) = 10 := by simp
  rw [h10] at hc
  by_cases ha : 5 ≤ (A z.1).card
  · exact Or.inl (key _ ha)
  · exact Or.inr (key _ (by omega))

theorem barrier_bound {W : Type*} [Fintype W] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {c r s : ℝ} (H : C185Physical.LinearTail μ c r)
    (hs : 0 ≤ s) (hr : s ≤ r) (f : (I → ℝ) → W) (hf : ∀ w, MeasurableSet (fiber f w))
    (p : Fin 20 ↪ I) :
    (joint (C185Collar.iid μ I) f).real {z | ¬∃ j, safe p s z j} ≤
      2 * (Fintype.card (Fin 5 ↪ Fin 20) : ℝ) * (c*s)^5 := by
  let A := low5 p s
  have inc : {z | ¬∃ j, safe p s z j} ⊆ (A ×ˢ univ) ∪ (univ ×ˢ A) := by
    intro z hz
    rcases blocked p s z hz with h | h
    · exact Or.inl ⟨h,trivial⟩
    · exact Or.inr ⟨trivial,h⟩
  apply (measureReal_mono inc).trans ((measureReal_union_le ..).trans ?_)
  have m := replica_marginals (C185Collar.iid μ I) f hf A (measurable_low5 p s)
  rw [m.1,m.2]
  linarith [low5_bound H hs hr p]
end C185Screen
