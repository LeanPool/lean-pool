/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoSupport

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! The fixed-pair converse in nilpotent groups and a local criterion. -/
namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] [Finite G] {g d : G}

theorem nilpotent_fixed_pair [Group.IsNilpotent G] (g d : G) :
    (∃ m ≤ Nat.card G, ProductOne (A g (g * d) m) ∧ ¬ Realizable (A g (g * d) m)) ↔
    (zpowers d ⊓ ⁅generated g d,generated g d⁆ ≠ ⊥) := by
  classical
  constructor
  · rintro ⟨m,hm,hp,hr⟩
    obtain ⟨w,hlen,ha,hprod,hbad⟩ := witness_iff_multiset.mpr
      ⟨m,hm,hp,mt (realized_iff_dvd hm).mpr hr⟩
    rw [inv_mul_cancel_left] at hbad
    have hne : g ≠ g * d := by
      intro h
      have hd : d = 1 := mul_left_cancel (h.symm.trans (mul_one g).symm)
      exact hbad (by simp [hd])
    let H := generated g d
    let a : H := ⟨g,Subgroup.subset_closure (Set.mem_insert _ _)⟩
    let b : H := ⟨d,Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
    obtain ⟨z,hz,he⟩ := abel_list a b rfl rfl hne w ha
    have hz1 : z = 1 := Subtype.ext (hz.trans hprod)
    have ha1 : a ^ w.length = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow,hlen,pow_card_eq_one',Subgroup.coe_one]
    rw [hz1,map_one,← map_pow,ha1,map_one,one_mul] at he
    have hmem : d^w.count (g * d) ∈ ⁅H,H⁆ := by
      rw [← map_subtype_commutator,mem_map]
      refine ⟨b ^ w.count (g * d),?_,rfl⟩
      rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
      exact he.symm
    intro hbot
    exact hbad (orderOf_dvd_iff_pow_eq_one.mpr
      ((eq_bot_iff_forall _).mp hbot _ ⟨pow_mem (mem_zpowers d) _,hmem⟩))
  · intro h
    rw [ne_eq,eq_bot_iff_forall] at h
    push Not at h
    obtain ⟨x,⟨hx,hx'⟩,hn⟩ := h
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hx)
    have hp : zpowers d ≠ ⊤ := by
      intro ht
      have hh : generated g d ≤ zpowers d := ht.symm ▸ le_top
      have hc : ⁅generated g d,generated g d⁆ ≤ (⊥ : Subgroup G) := by
        apply commutator_le.mpr
        intro a ha b hb
        exact mem_bot.mpr (cyclic_comm (hh ha) (hh hb))
      exact hn (mem_bot.mp (hc hx'))
    obtain ⟨N,hN,hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hp
    have : N.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom N hN
    obtain ⟨k,hk,hp',hd⟩ := witness_iff_multiset.mp
      (normal_witness (hle (mem_zpowers d)) hN.ne_top hx' hn)
    exact ⟨k,hk,hp',mt realized_dvd hd⟩

theorem local_classification :
    Minimum G 2 ↔ ¬ Group.IsNilpotent G ∨
      ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Minimum P 2 := by
  classical
  by_cases hi : Group.IsNilpotent G
  · simp only [support_two_iff, hi, not_true, false_or]
    exact sylow_criterion
  · refine iff_of_true (support_two_iff.mpr ?_) (Or.inl hi)
    by_contra hc
    apply hi
    apply nilpotent_of_coprime_commute
    intro x y hxy
    by_contra hn
    exact hc (exists_witness_iff.mp (coprime_witness x y hn hxy))

end QuotientWords
