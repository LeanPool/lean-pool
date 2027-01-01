/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoCriterion
public import LeanPool.QuotientMultisetObstructions.KQuotient

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! Problem 5.6 in the multiset notation of the source. -/
namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] {g h : G}

/-- Exactly m copies of h and the complementary number of copies of g. -/
noncomputable def A (g h : G) (m : ℕ) : Multiset G :=
  Multiset.replicate (Nat.card G - m) g + Multiset.replicate m h

section
variable [DecidableEq G]

omit [Group G] in
theorem alphabet_multiset (w : List G) (ha : Alphabet g h w) (hne : g ≠ h) :
    (w : Multiset G) = Multiset.replicate (w.length - w.count h) g +
      Multiset.replicate (w.count h) h := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have he := ih fun z hz => ha z (List.mem_cons_of_mem x hz)
    rw [← Multiset.cons_coe,he,List.length_cons]
    rcases ha x List.mem_cons_self with hx | hx
    · have hl : w.count h ≤ w.length := List.count_le_length
      rw [hx,List.count_cons_of_ne hne,show w.length + 1 - w.count h =
        w.length - w.count h + 1 by omega, Multiset.replicate_succ, Multiset.cons_add]
    · rw [hx,List.count_cons_self,Nat.add_sub_add_right,
        Multiset.replicate_succ,Multiset.add_cons]

theorem witness_iff_multiset : Witness g h ↔
    ∃ m ≤ Nat.card G, ProductOne (A g h m) ∧ ¬ orderOf (g⁻¹*h) ∣ m := by
  constructor
  · rintro ⟨w,hlen,ha,hp,hd⟩
    have hne : g ≠ h := by
      rintro rfl
      exact hd (by simp)
    refine ⟨w.count h, hlen ▸ List.count_le_length, ⟨w,?_,hp⟩, hd⟩
    unfold A
    rw [← hlen]
    exact alphabet_multiset w ha hne
  · rintro ⟨m,hm,⟨w,he,hp⟩,hd⟩
    have hne : g ≠ h := by
      rintro rfl
      exact hd (by simp)
    unfold A at he
    refine ⟨w,?_,?_,hp,?_⟩
    · rw [← Multiset.coe_card,he,Multiset.card_add,Multiset.card_replicate,
        Multiset.card_replicate,Nat.sub_add_cancel hm]
    · intro x hx
      rw [← Multiset.mem_coe,he,Multiset.mem_add] at hx
      exact hx.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate
    · rw [← Multiset.coe_count,he,Multiset.count_add,Multiset.count_replicate_self,
        Multiset.count_replicate,ite_eq_right hne,zero_add]
      exact hd

end

/-- Problem 5.6, with no nonabelian hypothesis needed for the equivalence. -/
theorem problem5_6 [Finite G] :
    (∃ (g h : G) (m : ℕ), m ≤ Nat.card G ∧ ProductOne (A g h m) ∧
       ¬ orderOf (g⁻¹*h) ∣ m) ↔
    ∃ (g d : G) (t : ℕ), d^t ∈ ⁅Subgroup.closure ({g,d} : Set G),
      Subgroup.closure ({g,d} : Set G)⁆ ∧ d^t ≠ 1 := by
  classical
  change _ ↔ Criterion G
  rw [← exists_witness_iff]
  exact ⟨fun ⟨g,h,hw⟩ => ⟨g,h,witness_iff_multiset.mpr hw⟩,
    fun ⟨g,h,hw⟩ => ⟨g,h,witness_iff_multiset.mp hw⟩⟩

end QuotientWords
