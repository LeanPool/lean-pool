/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Type Score
-/

@[expose] public section

namespace TypeScore
open Finset
variable {V J : Type*}
/-- The disjoint union of the two endpoint label types and the job label type. -/
abbrev Label (V J : Type*) := V ⊕ (V ⊕ J)

/-- The integer role coefficient that forces the three label types in a feasible triple. -/
def role : Label V J → ℤ
  | .inl _ => -3
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem role_le (x : Label V J) : role x ≤ 2 := by
  rcases x with x | (x | x) <;> norm_num [role]

theorem role_total [Fintype V] [Fintype J] (h : Fintype.card V = Fintype.card J) :
    ∑ x : Label V J, role x = 0 := by
  simp [Label, Fintype.sum_sum_type, role, h]
  omega

theorem balanced [DecidableEq V] [DecidableEq J] {S : Finset (Label V J)} (hc : S.card = 3)
    (h : ∑ x ∈ S, role x = 0) :
    ∃ (u v : V) (j : J), S = {Sum.inl u, Sum.inr (Sum.inl v), Sum.inr (Sum.inr j)} := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
  simp [Finset.sum_insert, hxy, hxz, hyz] at h
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rcases z with z | (z | z) <;>
    norm_num [role] at h
  · exact ⟨x, y, z, rfl⟩
  · exact ⟨x, z, y, by
      ext a
      simp [or_comm]⟩
  · exact ⟨y, x, z, by
      ext a
      simp [or_left_comm]⟩
  · exact ⟨z, x, y, by
      ext a
      simp [or_left_comm, or_comm]⟩
  · exact ⟨y, z, x, by
      ext a
      simp [or_comm, or_assoc]⟩
  · exact ⟨z, y, x, by
      ext a
      simp [or_comm, or_assoc]⟩

/-- Ten times the integer type score dominates the bounded perturbation in any triple. -/
theorem triple_role_nonpos {s : Label V J → ℚ}
    (hsmall : ∀ x, 10 * (role x : ℚ) - 1 ≤ s x)
    {T : Finset (Label V J)} (hc : T.card = 3) (h : ∑ x ∈ T, s x ≤ 0) :
    ∑ x ∈ T, role x ≤ 0 := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hc
  have hx : x ∉ ({y, z} : Finset (Label V J)) := by simp [hxy, hxz]
  rw [Finset.sum_insert hx, Finset.sum_pair hyz] at h ⊢
  by_contra! hn
  have hone : 1 ≤ role x + (role y + role z) := by omega
  have hq : (1:ℚ) ≤ (role x : ℚ) + ((role y : ℚ) + (role z : ℚ)) := by exact_mod_cast hone
  linarith [hsmall x, hsmall y, hsmall z]

/-- Removing the nonzero-type triples costs at most six per missing triple. -/
theorem extract {X : Type*} [Fintype X]
    (t : X → ℤ) (P : Finset (Finset X)) (N d : ℕ)
    (hN : Fintype.card X = 3 * N) (ht : ∑ x, t x = 0) (hbound : ∀ x, t x ≤ 2)
    (hcard : ∀ T ∈ P, T.card = 3) (hdis : (P : Set (Finset X)).PairwiseDisjoint id)
    (hnon : ∀ T ∈ P, ∑ x ∈ T, t x ≤ 0) (hnear : N ≤ P.card + d) :
    ∃ G ⊆ P, (∀ T ∈ G, ∑ x ∈ T, t x = 0) ∧ N ≤ G.card + 7*d := by
  classical
  let G := P.filter fun T => ∑ x ∈ T, t x = 0
  let B := P \ G
  let U := P.biUnion id
  let L := univ \ U
  have hg : G ⊆ P := filter_subset _ _
  have hg0 (T) (hT : T ∈ G) : ∑ x ∈ T, t x = 0 := (mem_filter.mp hT).2
  have hb1 (T) (hT : T ∈ B) : ∑ x ∈ T, t x ≤ -1 := by
    obtain ⟨hP, hG⟩ := mem_sdiff.mp hT
    have hne : ∑ x ∈ T, t x ≠ 0 := fun h => hG (mem_filter.mpr ⟨hP, h⟩)
    have := hnon T hP
    omega
  have hu : U.card = 3 * P.card := by
    rw [show U = P.biUnion id from rfl, card_biUnion hdis]
    simp [sum_congr rfl (fun T hT => hcard T hT), Nat.mul_comm]
  have hU : U ⊆ univ := subset_univ _
  have hlcard : L.card + 3 * P.card = 3 * N := by
    simpa only [L, card_univ, hu, hN] using card_sdiff_add_card_eq_card hU
  have hbc : B.card + G.card = P.card := card_sdiff_add_card_eq_card hg
  have hsG : ∑ T ∈ G, ∑ x ∈ T, t x = 0 := sum_eq_zero hg0
  have hsB : ∑ T ∈ B, ∑ x ∈ T, t x ≤ -(B.card : ℤ) := by
    calc
      _ ≤ ∑ _ ∈ B, (-1:ℤ) := sum_le_sum hb1
      _ = _ := by simp
  have hlt : ∑ x ∈ L, t x ≤ 2 * (L.card : ℤ) := by
    calc
      _ ≤ ∑ _ ∈ L, (2:ℤ) := sum_le_sum (fun x _ => hbound x)
      _ = _ := by simp [mul_comm]
  have hsplit : (∑ x ∈ L, t x) + (∑ T ∈ B, ∑ x ∈ T, t x) = 0 := by
    have hbp := sum_sdiff hg (f := fun T => ∑ x ∈ T, t x)
    have hsu := sum_biUnion hdis (f := t)
    have hsl := sum_sdiff hU (f := t)
    change (∑ T ∈ B, ∑ x ∈ T, t x) + (∑ T ∈ G, ∑ x ∈ T, t x) = _ at hbp
    change (∑ x ∈ U, t x) = ∑ T ∈ P, ∑ x ∈ T, t x at hsu
    change (∑ x ∈ L, t x) + (∑ x ∈ U, t x) = _ at hsl
    linarith
  refine ⟨G,hg,hg0,?_⟩
  omega

end TypeScore
