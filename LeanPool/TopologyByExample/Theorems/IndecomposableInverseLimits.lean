/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
public import Mathlib.Topology.Connected.Clopen

/-!
# Compact subsets and indecomposability of inverse limits

Compact subsets of a sequential inverse limit are determined by all their
coordinate images. This gives the indecomposable inverse-sequence criterion
used for the bucket-handle continuum and solenoids.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample

/-- A space cannot be covered by two proper compact connected subsets. -/
def IndecomposableSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsCompact A → IsPreconnected A → IsCompact B → IsPreconnected B →
    A ∪ B = univ → A = univ ∨ B = univ

namespace SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, C(X (n + 1), X n))

/-- Agreement in a later coordinate implies agreement in every earlier coordinate. -/
theorem projection_eq_of_le {n m : ℕ} (hnm : n ≤ m) {x y : Limit f}
    (he : projection f m x = projection f m y) : projection f n x = projection f n y := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst n
    exact he
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · subst n
      exact he
    · apply ih (Nat.le_of_lt_succ h)
      simpa only [bonding_projection] using congrArg (f m) he

/-- If all later bonding restrictions are injective, one projection separates the subset. -/
theorem injOn_projection_of_injOn_bonding {A : Set (Limit f)} (n : ℕ)
    (hf : ∀ m, n ≤ m → InjOn (f m) (projection f (m + 1) '' A)) :
    InjOn (projection f n) A := by
  intro x hx y hy he
  have hlater (k : ℕ) : projection f (n + k) x = projection f (n + k) y := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      apply hf (n + k) (by omega) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      simpa only [bonding_projection] using ih
  apply Subtype.ext
  funext m
  rcases le_total m n with hm | hm
  · exact projection_eq_of_le f hm he
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hlater k

variable [∀ n, T2Space (X n)]

/-- A compatible point belongs to a compact set exactly when each coordinate does. -/
theorem mem_compact_iff_projections {A : Set (Limit f)} (hA : IsCompact A) (x : Limit f) :
    x ∈ A ↔ ∀ n, projection f n x ∈ projection f n '' A := by
  refine ⟨fun hx n ↦ mem_image_of_mem _ hx, ?_⟩
  intro hx
  let F : ℕ → Set (Limit f) := fun n ↦ A ∩ {y | projection f n y = projection f n x}
  have hclosed (n : ℕ) : IsClosed (F n) :=
    hA.isClosed.inter (isClosed_eq (projection f n).continuous continuous_const)
  have hcompact (n : ℕ) : IsCompact (F n) :=
    hA.inter_right (isClosed_eq (projection f n).continuous continuous_const)
  have hnonempty (n : ℕ) : (F n).Nonempty := by
    obtain ⟨y, hy, he⟩ := hx n
    exact ⟨y, hy, he⟩
  have hmono : Antitone F := by
    intro n m hnm y hy
    exact ⟨hy.1, projection_eq_of_le f hnm hy.2⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hmono.directed_ge hnonempty hcompact hclosed
  have hyx : y = x := Subtype.ext (funext fun n ↦ (mem_iInter.mp hy n).2)
  exact hyx ▸ (mem_iInter.mp hy 0).1

/-- Inclusion of every coordinate image implies inclusion in a compact subset. -/
theorem subset_of_projection_images_subset {A B : Set (Limit f)} (hB : IsCompact B)
    (h : ∀ n, projection f n '' A ⊆ projection f n '' B) : A ⊆ B := by
  intro x hx
  exact (mem_compact_iff_projections f hB x).mpr fun n ↦ h n (mem_image_of_mem _ hx)

/-- Compact subsets with the same coordinate images are equal. -/
theorem eq_of_projection_images_eq {A B : Set (Limit f)} (hA : IsCompact A) (hB : IsCompact B)
    (h : ∀ n, projection f n '' A = projection f n '' B) : A = B :=
  Subset.antisymm (subset_of_projection_images_subset f hB fun n ↦ (h n).subset)
    (subset_of_projection_images_subset f hA fun n ↦ (h n).symm.subset)

/-- Cofinally many full coordinate images make a compact subset the whole limit. -/
theorem eq_univ_of_cofinally_full_projections {A : Set (Limit f)} (hA : IsCompact A)
    (hfull : ∀ n, ∃ m, n ≤ m ∧ projection f m '' A = univ) : A = univ := by
  apply eq_univ_of_forall
  intro x
  apply (mem_compact_iff_projections f hA x).mpr
  intro n
  obtain ⟨m, hnm, hm⟩ := hfull n
  obtain ⟨y, hy, he⟩ := (show projection f m x ∈ projection f m '' A by rw [hm]; trivial)
  exact ⟨y, hy, projection_eq_of_le f hnm he⟩

omit [∀ n, T2Space (X n)] in
/-- Bonding carries the next coordinate image of a subset to its preceding image. -/
theorem bonding_image_projection (A : Set (Limit f)) (n : ℕ) :
    f n '' (projection f (n + 1) '' A) = projection f n '' A := by
  rw [image_image]
  congr 1
  funext x
  exact bonding_projection f n x

/-- The two-subcontinuum bonding criterion implies indecomposability of the limit. -/
theorem indecomposableSpace [∀ n, Nonempty (X n)]
    (hf : ∀ n, Function.Surjective (f n))
    (hstep : ∀ n (A B : Set (X (n + 1))), IsCompact A → IsPreconnected A →
      IsCompact B → IsPreconnected B → A ∪ B = univ →
      f n '' A = univ ∨ f n '' B = univ) : IndecomposableSpace (Limit f) := by
  classical
  intro A B hAc hA hBc hB hcover
  have hfull (n : ℕ) : projection f n '' A = univ ∨ projection f n '' B = univ := by
    have hcov : projection f (n + 1) '' A ∪ projection f (n + 1) '' B = univ := by
      rw [← image_union, hcover, image_univ]
      exact (surjective_projection f hf (n + 1)).range_eq
    have h := hstep n _ _ (hAc.image (projection f (n + 1)).continuous)
      (hA.image _ (projection f (n + 1)).continuous.continuousOn)
      (hBc.image (projection f (n + 1)).continuous)
      (hB.image _ (projection f (n + 1)).continuous.continuousOn) hcov
    simpa only [bonding_image_projection] using h
  by_cases hcofinal : ∀ n, ∃ m, n ≤ m ∧ projection f m '' A = univ
  · exact Or.inl (eq_univ_of_cofinally_full_projections f hAc hcofinal)
  · push Not at hcofinal
    obtain ⟨N, hN⟩ := hcofinal
    right
    apply eq_univ_of_cofinally_full_projections f hBc
    intro n
    exact ⟨max N n, le_max_right _ _, (hfull _).resolve_left (hN _ (le_max_left _ _))⟩

end SequentialInverseLimit
end TopologyByExample
