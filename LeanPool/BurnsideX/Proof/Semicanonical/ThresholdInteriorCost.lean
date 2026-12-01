/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport

/-! # Equal unchanged interior sums at any counting threshold of at least sixteen -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The contribution of all counted maximal occurrences strictly inside an
unchanged common prefix is preserved. Project away the ambient right context;
the projection is injective and its two finite images coincide. -/
theorem prefix_interior_occurrence_sum_eq_at_least (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℚ) (hthreshold : 16 ≤ threshold)
    (A B : FreeGroup (Fin m)) (P T₁ T₂ : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂) :
    (∑ p ∈ ((finite_maximal_rank_occurrences_at_least n r (by omega) hr A threshold
        hthreshold).toFinset.filter
        (fun p => p.1.1.length + p.1.2.1.length < P.length)),
      (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) =
    ∑ p ∈ ((finite_maximal_rank_occurrences_at_least n r (by omega) hr B threshold
        hthreshold).toFinset.filter
        (fun p => p.1.1.length + p.1.2.1.length < P.length)),
      (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ) := by
  classical
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold
        hthreshold).toFinset.filter
      (fun p => p.1.1.length + p.1.2.1.length < P.length)
  let project : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → (List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m) :=
    fun p => ((p.1.1, p.1.2.1), p.2)
  let weight : ((List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m)) → ℚ :=
    fun p => (p.1.2.length : ℚ) / (p.2.toWord.length : ℚ)
  have hinj (C : FreeGroup (Fin m)) : Set.InjOn project (↑(family C)) := by
    intro x hx y hy heq
    rcases x with ⟨⟨L₁, u₁, R₁⟩, a⟩
    rcases y with ⟨⟨L₂, u₂, R₂⟩, b⟩
    have hxmax := ((finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold
        hthreshold).mem_toFinset.mp (Finset.mem_filter.mp hx).1).1
    have hymax := ((finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold
        hthreshold).mem_toFinset.mp (Finset.mem_filter.mp hy).1).1
    change ((L₁, u₁), a) = ((L₂, u₂), b) at heq
    obtain ⟨hLu, hab⟩ := Prod.mk.inj heq
    obtain ⟨hL, hu⟩ := Prod.mk.inj hLu
    subst L₂
    subst u₂
    subst b
    have hw₁ := ((isMaximalRankOccurrence_iff n r C L₁ u₁ R₁).mp hxmax).2.1
    have hw₂ := ((isMaximalRankOccurrence_iff n r C L₁ u₁ R₂).mp hymax).2.1
    have hR : R₁ = R₂ := List.append_cancel_left (as := L₁ ++ u₁) (hw₁.symm.trans hw₂)
    subst R₂
    rfl
  have himage (U V : FreeGroup (Fin m)) (S₁ S₂ : List (Fin m × Bool))
      (hU : U.toWord = P ++ S₁) (hV : V.toWord = P ++ S₂) :
      (family U).image project ⊆ (family V).image project := by
    intro y hy
    obtain ⟨x, hx, hproject⟩ := Finset.mem_image.mp hy
    rcases x with ⟨⟨L, u, R⟩, a⟩
    obtain ⟨hxdata, hinside⟩ := Finset.mem_filter.mp hx
    obtain ⟨hmax, ha, K, hperiod, hmeasure⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr U threshold
          hthreshold).mem_toFinset.mp hxdata
    obtain ⟨S, _, _, _, hnew⟩ := exists_maximalRankOccurrence_in_common_prefix
      m n hm hn hbound r hprev U V P S₁ S₂ L u R hU hV hmax hinside
    refine Finset.mem_image.mpr ⟨((L, u, S ++ S₂), a), ?_, hproject⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hinside⟩
    exact (finite_maximal_rank_occurrences_at_least n r (by omega) hr V threshold
        hthreshold).mem_toFinset.mpr ⟨hnew, ha, K, hperiod, hmeasure⟩
  have himages : (family A).image project = (family B).image project :=
    Finset.Subset.antisymm (himage A B T₁ T₂ hwordA hwordB) (himage B A T₂ T₁ hwordB hwordA)
  change (∑ p ∈ family A, weight (project p)) = ∑ p ∈ family B, weight (project p)
  rw [← Finset.sum_image (hinj A), ← Finset.sum_image (hinj B), himages]

/-- The contribution strictly inside an unchanged common suffix is also
preserved. Here the projection forgets the ambient left context. -/
theorem suffix_interior_occurrence_sum_eq_at_least (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℚ) (hthreshold : 16 ≤ threshold)
    (A B : FreeGroup (Fin m)) (T₁ T₂ Q : List (Fin m × Bool))
    (hwordA : A.toWord = T₁ ++ Q) (hwordB : B.toWord = T₂ ++ Q) :
    (∑ p ∈ ((finite_maximal_rank_occurrences_at_least n r (by omega) hr A threshold
        hthreshold).toFinset.filter
        (fun p => p.1.2.1.length + p.1.2.2.length < Q.length)),
      (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) =
    ∑ p ∈ ((finite_maximal_rank_occurrences_at_least n r (by omega) hr B threshold
        hthreshold).toFinset.filter
        (fun p => p.1.2.1.length + p.1.2.2.length < Q.length)),
      (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ) := by
  classical
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold
        hthreshold).toFinset.filter
      (fun p => p.1.2.1.length + p.1.2.2.length < Q.length)
  let project : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → (List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m) :=
    fun p => ((p.1.2.1, p.1.2.2), p.2)
  let weight : ((List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m)) → ℚ :=
    fun p => (p.1.1.length : ℚ) / (p.2.toWord.length : ℚ)
  have hinj (C : FreeGroup (Fin m)) : Set.InjOn project (↑(family C)) := by
    intro x hx y hy heq
    rcases x with ⟨⟨L₁, u₁, R₁⟩, a⟩
    rcases y with ⟨⟨L₂, u₂, R₂⟩, b⟩
    have hxmax := ((finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold
        hthreshold).mem_toFinset.mp (Finset.mem_filter.mp hx).1).1
    have hymax := ((finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold
        hthreshold).mem_toFinset.mp (Finset.mem_filter.mp hy).1).1
    change ((u₁, R₁), a) = ((u₂, R₂), b) at heq
    obtain ⟨huR, hab⟩ := Prod.mk.inj heq
    obtain ⟨hu, hR⟩ := Prod.mk.inj huR
    subst u₂
    subst R₂
    subst b
    have hw₁ := ((isMaximalRankOccurrence_iff n r C L₁ u₁ R₁).mp hxmax).2.1
    have hw₂ := ((isMaximalRankOccurrence_iff n r C L₂ u₁ R₁).mp hymax).2.1
    have hL : L₁ = L₂ := List.append_cancel_right (bs := u₁ ++ R₁)
      (by simpa only [List.append_assoc] using hw₁.symm.trans hw₂)
    subst L₂
    rfl
  have himage (U V : FreeGroup (Fin m)) (S₁ S₂ : List (Fin m × Bool))
      (hU : U.toWord = S₁ ++ Q) (hV : V.toWord = S₂ ++ Q) :
      (family U).image project ⊆ (family V).image project := by
    intro y hy
    obtain ⟨x, hx, hproject⟩ := Finset.mem_image.mp hy
    rcases x with ⟨⟨L, u, R⟩, a⟩
    obtain ⟨hxdata, hinside⟩ := Finset.mem_filter.mp hx
    obtain ⟨hmax, ha, K, hperiod, hmeasure⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr U threshold
          hthreshold).mem_toFinset.mp hxdata
    obtain ⟨S, _, _, _, hnew⟩ := exists_maximalRankOccurrence_in_common_suffix
      m n hm hn hbound r hprev U V S₁ S₂ Q L u R hU hV hmax hinside
    refine Finset.mem_image.mpr ⟨((S₂ ++ S, u, R), a), ?_, hproject⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hinside⟩
    exact (finite_maximal_rank_occurrences_at_least n r (by omega) hr V threshold
        hthreshold).mem_toFinset.mpr ⟨hnew, ha, K, hperiod, hmeasure⟩
  have himages : (family A).image project = (family B).image project :=
    Finset.Subset.antisymm (himage A B T₁ T₂ hwordA hwordB) (himage B A T₂ T₁ hwordB hwordA)
  change (∑ p ∈ family A, weight (project p)) = ∑ p ∈ family B, weight (project p)
  rw [← Finset.sum_image (hinj A), ← Finset.sum_image (hinj B), himages]

end BurnsideX.Proof
