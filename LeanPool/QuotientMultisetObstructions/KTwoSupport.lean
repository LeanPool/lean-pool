/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoSylow

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! Sharp minimum support of product-one obstructions. -/
namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] [Finite G] {s : Multiset G}

/-- A product-one multiset that is not quotient-realizable. -/
def Obstruction (s : Multiset G) : Prop :=
  s.card = Nat.card G ∧ ProductOne s ∧ ¬ Realizable s

/-- Support cardinality of a multiset. -/
noncomputable def supportSize (s : Multiset G) : ℕ := {x | x ∈ s}.ncard

/-- Minimum support size for obstructions. -/
def Minimum (G : Type*) [Group G] (k : ℕ) : Prop :=
  (∃ s : Multiset G, Obstruction s ∧ supportSize s = k) ∧
    ∀ s : Multiset G, Obstruction s → k ≤ supportSize s

theorem support_lower (h : Obstruction s) : 2 ≤ supportSize s := by
  obtain ⟨hs,_,hr⟩ := h
  by_contra! hlt
  obtain ⟨g,hg⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < s.card by rw [hs]; exact Nat.card_pos)
  have he : ∀ x ∈ s, x = g :=
    fun x hx => (Set.ncard_le_one_iff).mp (show {x | x ∈ s}.ncard ≤ 1 from Nat.le_of_lt_succ hlt)
      hx hg
  apply hr
  rw [Multiset.eq_replicate_of_mem he,hs]
  have h0 := (realized_iff_dvd (g := g) (h := g) (Nat.zero_le (Nat.card G))).mpr (dvd_zero _)
  simpa [A] using h0

theorem support_two_iff :
    Minimum G 2 ↔ Criterion G := by
  classical
  constructor
  · rintro ⟨⟨s,⟨hs,⟨w,hw,hprod⟩,hr⟩,hc⟩,_⟩
    obtain ⟨g,h,hne,hset⟩ := Set.ncard_eq_two.mp hc
    have hlen : w.length = Nat.card G := by rw [← Multiset.coe_card,hw,hs]
    have ha : Alphabet g h w := by
      intro x hx
      have hx' : x ∈ {x | x ∈ s} := by rw [← hw]; exact Multiset.mem_coe.mpr hx
      rw [hset] at hx'
      exact hx'
    have hcount : w.count h ≤ Nat.card G := hlen ▸ List.count_le_length
    apply necessary (g := g) (h := h)
    refine ⟨w,hlen,ha,hprod,fun hd => hr ?_⟩
    rw [← hw,alphabet_multiset w ha hne,hlen]
    exact (realized_iff_dvd hcount).mpr hd
  · intro h
    obtain ⟨g,h,m,hm,hp,hd⟩ := (problem5_6 (G := G)).mpr h
    have ho : Obstruction (A g h m) := by
      refine ⟨?_,hp,mt realized_dvd hd⟩
      rw [A,Multiset.card_add,Multiset.card_replicate,Multiset.card_replicate,
        Nat.sub_add_cancel hm]
    refine ⟨⟨_,ho,le_antisymm ?_ (support_lower ho)⟩,fun _ => support_lower⟩
    have sub : {x | x ∈ A g h m} ⊆ ({g,h} : Set G) := by
      intro x hx
      rw [Set.mem_ofPred,A,Multiset.mem_add] at hx
      exact hx.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate
    apply (Set.ncard_le_ncard sub).trans
    simpa using Set.ncard_insert_le g ({h} : Set G)

theorem support_upper (hn : ∃ g x : G, g * x ≠ x * g) :
    ∃ s : Multiset G, Obstruction s ∧ supportSize s ≤ 3 := by
  let := Fintype.ofFinite G
  obtain ⟨g,x,hne⟩ := hn
  have h2 : 1 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨g * x,x * g,hne⟩
  let n := Nat.card G - 2
  have hn' : 2 + n = Nat.card G := Nat.add_sub_of_le h2
  refine ⟨g * x ::ₘ x⁻¹*g ::ₘ Multiset.replicate n g, ⟨?_, ?_, two_exceptions hne⟩,?_⟩
  · simp only [Multiset.card_cons, Multiset.card_replicate]
    omega
  · refine ⟨g * x :: x⁻¹*g :: List.replicate n g, ?_, ?_⟩
    · rw [← Multiset.coe_replicate]
      rfl
    · rw [List.prod_cons, List.prod_cons, List.prod_replicate, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel_right, ← pow_two, ← pow_add, hn', pow_card_eq_one']
  · have sub : {a | a ∈ (g * x ::ₘ x⁻¹*g ::ₘ Multiset.replicate n g)} ⊆
        ({g * x,x⁻¹*g,g} : Set G) := by
      intro a ha
      rw [Set.mem_ofPred,Multiset.mem_cons,Multiset.mem_cons] at ha
      exact ha.imp_right (Or.imp_right Multiset.eq_of_mem_replicate)
    apply (Set.ncard_le_ncard sub).trans
    apply (Set.ncard_insert_le _ _).trans
    apply Nat.add_le_add_right
    simpa using Set.ncard_insert_le (x⁻¹*g) ({g} : Set G)

theorem support_three_iff (hn : ∃ g x : G, g * x ≠ x * g) :
    Minimum G 3 ↔ ¬ Criterion G := by
  constructor
  · rintro ⟨_,hall⟩ hc
    obtain ⟨⟨s,hs,h2⟩,_⟩ := support_two_iff.mpr hc
    have := hall s hs
    omega
  · intro hc
    have hall (s : Multiset G) (hs : Obstruction s) : 3 ≤ supportSize s := by
      by_contra! h
      have h2 := support_lower hs
      exact hc (support_two_iff.mp ⟨⟨s,hs,by omega⟩,fun _ => support_lower⟩)
    obtain ⟨s,hs,hle⟩ := support_upper hn
    exact ⟨⟨s,hs,le_antisymm hle (hall _ hs)⟩,hall⟩

theorem support_squarefree (hn : ∃ g x : G, g * x ≠ x * g)
    (h : ∀ a : G, Squarefree (orderOf a)) :
    (Minimum G 2 ↔ ¬ Group.IsNilpotent G) ∧ (Minimum G 3 ↔ Group.IsNilpotent G) := by
  classical
  have he : Criterion G ↔ ¬ Group.IsNilpotent G := by
    constructor
    · intro hc hi
      exact no_squarefree h hc
    · intro hi
      by_contra hc
      apply hi
      apply nilpotent_of_coprime_commute
      intro x y hxy
      by_contra hn
      exact hc (exists_witness_iff.mp (coprime_witness x y hn hxy))
  rw [support_two_iff,support_three_iff hn,he,not_not]
  simp

theorem support_prime_exponent (hn : ∃ g x : G, g * x ≠ x * g)
    {p : ℕ} (hp : p.Prime) (he : ∀ x : G, x^p = 1) : Minimum G 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := fun g => ⟨1,by rw [pow_one,he]⟩
  refine (support_squarefree hn ?_).2.mpr hpg.isNilpotent
  intro x
  rcases hp.eq_one_or_self_of_dvd (orderOf x) (orderOf_dvd_iff_pow_eq_one.mpr (he x)) with h | h
  · rw [h]
    exact squarefree_one
  · rw [h]
    exact (Nat.prime_iff.mp hp).squarefree

end QuotientWords
