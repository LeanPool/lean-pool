/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Basic
public import LeanPool.RelationalDependencies.Basic

/-!
# How far a table is from satisfying a dependency

When `X → Y` fails on a finite table, the defect is the least number of rows to remove so that
it holds on the others. `exists_holdsOn_card_eq` and `card_le_maxKept` prove that the best choice
keeps, for each value of `X`, the rows with its most frequent value of `Y`.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

variable {R K V : Type*} [Fintype R] [DecidableEq K] [DecidableEq V]

/-- The dependency `X → Y` restricted to a set of rows. -/
def HoldsOn (S : Finset R) (X : R → K) (Y : R → V) : Prop :=
  ∀ r ∈ S, ∀ s ∈ S, X r = X s → Y r = Y s

/-- The rows with given values of `X` and `Y`. -/
def block (X : R → K) (Y : R → V) (k : K) (v : V) : Finset R :=
  Finset.univ.filter fun r ↦ X r = k ∧ Y r = v

/-- The number of rows kept: for each key, those with its most frequent value. -/
def maxKept (X : R → K) (Y : R → V) : ℕ :=
  ∑ k ∈ Finset.univ.image X, (Finset.univ.image Y).sup fun v ↦ (block X Y k v).card

/-- The defect of `X → Y`: the number of rows to remove. -/
def defect (X : R → K) (Y : R → V) : ℕ :=
  Fintype.card R - maxKept X Y

/-- No set of rows on which the dependency holds is larger than `maxKept`. -/
theorem card_le_maxKept {X : R → K} {Y : R → V} {S : Finset R} (hS : HoldsOn S X Y) :
    S.card ≤ maxKept X Y := by
  rw [Finset.card_eq_sum_card_fiberwise (f := X) (t := Finset.univ.image X)
    fun r _ ↦ Finset.mem_coe.2 (Finset.mem_image_of_mem X (Finset.mem_univ r))]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases (S.filter fun r ↦ X r = k).eq_empty_or_nonempty with h | ⟨r, hr⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨hrS, hrk⟩ := Finset.mem_filter.1 hr
    refine (Finset.card_le_card fun s hs ↦ ?_).trans
      (Finset.le_sup (f := fun v ↦ (block X Y k v).card)
        (Finset.mem_image_of_mem Y (Finset.mem_univ r)))
    obtain ⟨hsS, hsk⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ s, hsk, hS s hsS r hrS (hsk.trans hrk.symm)⟩

/-- Some set of rows on which the dependency holds has `maxKept` rows. -/
theorem exists_holdsOn_card_eq (X : R → K) (Y : R → V) :
    ∃ S : Finset R, HoldsOn S X Y ∧ S.card = maxKept X Y := by
  rcases isEmpty_or_nonempty R with hR | ⟨⟨r₀⟩⟩
  · exact ⟨∅, fun r ↦ isEmptyElim r, by simp [maxKept]⟩
  have : Nonempty V := ⟨Y r₀⟩
  have hbest : ∀ k ∈ Finset.univ.image X, ∃ v,
      (Finset.univ.image Y).sup (fun v ↦ (block X Y k v).card) = (block X Y k v).card := by
    intro k hk
    obtain ⟨r, -, -⟩ := Finset.mem_image.1 hk
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ.image Y)
      ⟨Y r, Finset.mem_image_of_mem Y (Finset.mem_univ r)⟩ fun v ↦ (block X Y k v).card
    exact ⟨v, hv⟩
  choose! best hbest using hbest
  refine ⟨Finset.univ.filter fun r ↦ Y r = best (X r), fun r hr s hs h ↦ ?_, ?_⟩
  · rw [(Finset.mem_filter.1 hr).2, (Finset.mem_filter.1 hs).2, h]
  · rw [Finset.card_eq_sum_card_fiberwise (f := X) (t := Finset.univ.image X)
      fun r _ ↦ Finset.mem_coe.2 (Finset.mem_image_of_mem X (Finset.mem_univ r))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hbest k hk]
    congr 1
    ext r
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hk⟩ ↦ ⟨hk, hk ▸ h⟩, fun ⟨hk, h⟩ ↦ ⟨hk ▸ h, hk⟩⟩

theorem maxKept_le_card (X : R → K) (Y : R → V) : maxKept X Y ≤ Fintype.card R := by
  obtain ⟨S, -, hS⟩ := exists_holdsOn_card_eq X Y
  exact hS ▸ Finset.card_le_univ S

/-- **The defect is the least number of rows to remove**: it is attained, and removing a set of
rows that makes the dependency hold removes at least that many. -/
theorem defect_isLeast [DecidableEq R] (X : R → K) (Y : R → V) :
    IsLeast {n | ∃ D : Finset R, HoldsOn Dᶜ X Y ∧ D.card = n} (defect X Y) := by
  constructor
  · obtain ⟨S, hS, hcard⟩ := exists_holdsOn_card_eq X Y
    exact ⟨Sᶜ, by rwa [compl_compl], by rw [Finset.card_compl, hcard, defect]⟩
  · rintro n ⟨D, hD, rfl⟩
    have h := card_le_maxKept hD
    rw [Finset.card_compl] at h
    rw [defect]
    omega

/-- The defect is zero exactly when the dependency holds. -/
theorem defect_eq_zero_iff (X : R → K) (Y : R → V) : defect X Y = 0 ↔ Holds X Y := by
  constructor
  · intro h r s
    obtain ⟨S, hS, hcard⟩ := exists_holdsOn_card_eq X Y
    have huniv : S = Finset.univ := by
      refine Finset.eq_univ_of_card S ?_
      have := maxKept_le_card X Y
      rw [defect] at h
      omega
    subst huniv
    exact hS r (Finset.mem_univ r) s (Finset.mem_univ s)
  · intro h
    have hle := card_le_maxKept (S := Finset.univ) fun r _ s _ ↦ h r s
    rw [Finset.card_univ] at hle
    exact Nat.sub_eq_zero_of_le hle

end LeanPool.RelationalDependencies
