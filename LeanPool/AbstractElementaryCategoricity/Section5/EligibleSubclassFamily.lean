/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
Intersections of set-many eligible subclasses (Convention 5.3).

A level common to set-many constructions, each valid on its own eligible subclass, is found by
a diagonal climb: at every step go above a point of each class, take the supremum over the index
set, and repeat `ω` times. The limit lies in every class because each class is closed under
strictly increasing countable suprema. Used for the uniform level of Theorem 10.9.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal Set

namespace EligibleSubclass

/-- The intersection of a nonempty set-indexed family of eligible subclasses of `S` is an
eligible subclass of `S`. -/
theorem iInter {S : Set Cardinal.{u}} {ι : Type u} [Nonempty ι] {T : ι → Set Cardinal.{u}}
    (h : ∀ i, EligibleSubclass S (T i)) : EligibleSubclass S (⋂ i, T i) := by
  refine ⟨fun μ hμ => (h (Classical.arbitrary ι)).1 (mem_iInter.1 hμ _), fun κ => ?_, ⟨?_⟩⟩
  · let nx : ι → Cardinal.{u} → Cardinal.{u} := fun i x =>
      Classical.choose ((h i).2.1 (Order.succ x))
    have hnx : ∀ i x, Order.succ x ≤ nx i x ∧ nx i x ∈ T i := fun i x =>
      Classical.choose_spec ((h i).2.1 (Order.succ x))
    let δ : ℕ → Cardinal.{u} := fun k => Nat.rec κ (fun _ d => ⨆ i, nx i d) k
    have hδs : ∀ k, δ (k + 1) = ⨆ i, nx i (δ k) := fun k => rfl
    have hle : ∀ i k, nx i (δ k) ≤ δ (k + 1) := fun i k => by
      rw [hδs]
      exact le_ciSup bddAbove_of_small i
    have hlt : ∀ i k, δ k < nx i (δ k) := fun i k =>
      (Order.lt_succ (δ k)).trans_le (hnx i (δ k)).1
    have hδ0 : δ 0 = κ := rfl
    refine ⟨sSup (range δ), hδ0 ▸ le_csSup bddAbove_of_small (mem_range_self 0),
      mem_iInter.2 fun i => ?_⟩
    let f : ℕ → Cardinal.{u} := fun k => nx i (δ k)
    have hf : StrictMono f := strictMono_nat_of_lt_succ fun k =>
      (hle i k).trans_lt (hlt i (k + 1))
    have hsup : sSup (range f) = sSup (range δ) := by
      apply le_antisymm
      · refine csSup_le (range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        exact (hle i k).trans (le_csSup bddAbove_of_small (mem_range_self (k + 1)))
      · refine csSup_le (range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        exact (hlt i k).le.trans (le_csSup bddAbove_of_small (mem_range_self k))
    rw [← hsup]
    exact (h i).2.2.sup f (fun k => (hnx i _).2) hf
  · intro f hf hstrict
    exact mem_iInter.2 fun i => (h i).2.2.sup f (fun n => mem_iInter.1 (hf n) i) hstrict

end EligibleSubclass

end
end AEC
