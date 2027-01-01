/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoWords
public import LeanPool.QuotientMultisetObstructions.KTwoStructure
public import Mathlib.GroupTheory.Abelianization.Defs

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] {g h d : G}

/-- The two-generator commutator criterion. -/
def Criterion (G : Type*) [Group G] : Prop :=
  ∃ (g d : G) (m : ℕ), d ^ m ∈ ⁅generated g d, generated g d⁆ ∧ d ^ m ≠ 1

section
variable [DecidableEq G]

theorem abel_list {H : Subgroup G} (a b : H)
    (hg : (a : G) = g) (hh : ((a * b : H) : G) = h) (hne : g ≠ h)
    (w : List G) (ha : Alphabet g h w) :
    ∃ z : H, (z : G) = w.prod ∧ Group.Abelianization.of z =
      Group.Abelianization.of a ^ w.length * Group.Abelianization.of b ^ w.count h := by
  induction w with
  | nil => exact ⟨1,rfl,by simp⟩
  | cons x w ih =>
    obtain ⟨z,hz,hz'⟩ := ih fun y hy => ha y (List.mem_cons_of_mem x hy)
    rcases ha x List.mem_cons_self with hx | hx
    · refine ⟨a*z,by rw [coe_mul,hg,hz,hx,List.prod_cons],?_⟩
      rw [hx, map_mul, hz', List.length_cons, List.count_cons_of_ne hne,pow_succ',mul_assoc]
    · refine ⟨(a * b)*z,by rw [coe_mul,hh,hz,hx,List.prod_cons],?_⟩
      rw [hx,map_mul,map_mul,hz',List.length_cons,List.count_cons_self,pow_succ',pow_succ']
      ac_rfl

theorem necessary (hw : Witness g h) : Criterion G := by
  obtain ⟨w,hlen,ha,hprod,hbad⟩ := hw
  have hne : g ≠ h := by
    rintro rfl
    exact hbad (by simp)
  let d := g⁻¹*h
  let H := generated g d
  let a : H := ⟨g,Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let b : H := ⟨d,Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have hh : ((a * b : H) : G) = h := mul_inv_cancel_left _ _
  obtain ⟨z,hz,he⟩ := abel_list a b rfl hh hne w ha
  have hz1 : z = 1 := Subtype.ext (hz.trans hprod)
  have ha1 : a ^ w.length = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow,hlen,pow_card_eq_one',Subgroup.coe_one]
  rw [hz1,map_one,← map_pow,ha1,map_one,one_mul] at he
  refine ⟨g,d,w.count h,?_,mt orderOf_dvd_iff_pow_eq_one.mpr hbad⟩
  change d ^ _ ∈ ⁅H,H⁆
  rw [← map_subtype_commutator,mem_map]
  refine ⟨b ^ w.count h,?_,rfl⟩
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  exact he.symm

variable [Finite G]

theorem blocks (he : h ^ orderOf g = 1) (hb : ¬ orderOf (g⁻¹*h) ∣ orderOf g) :
    Witness g h := by
  have hne : g ≠ h := by
    rintro rfl
    exact hb (by simp)
  have hlen := Nat.sub_add_cancel (orderOf_le_card (x := g))
  refine ⟨List.replicate (Nat.card G - orderOf g) g ++ List.replicate (orderOf g) h,
      by simpa only [List.length_append,List.length_replicate] using hlen, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.mem_replicate.mp hx).2
    · exact Or.inr (List.mem_replicate.mp hx).2
  · rw [List.prod_append,List.prod_replicate,List.prod_replicate,he,← pow_orderOf_eq_one g,
      ← pow_add,hlen,pow_card_eq_one',pow_orderOf_eq_one]
  · simpa [List.count_append,List.count_replicate,hne] using hb

theorem coprime_witness (x y : G) (hn : ¬ Commute x y)
    (hc : Nat.Coprime (orderOf x) (orderOf y)) : ∃ g h : G, Witness g h := by
  have H (a b : G) : (b⁻¹*a*b) ^ orderOf a = 1 := by
    simpa using (conj_pow (a := b⁻¹) (b := a) (i := orderOf a))
  by_cases h : orderOf (x⁻¹*(y⁻¹*x * y)) ∣ orderOf x
  · refine ⟨y,x⁻¹*y*x,blocks (H y x) ?_⟩
    intro hy
    have hinv : y⁻¹*(x⁻¹*y*x) = (x⁻¹*(y⁻¹*x * y))⁻¹ := by group
    rw [hinv,orderOf_inv] at hy
    have he := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h hy)
    apply hn
    rw [inv_mul_eq_one,mul_assoc] at he
    exact (eq_inv_mul_iff_mul_eq.mp he).symm
  · exact ⟨x,y⁻¹*x * y,blocks (H x y) h⟩

theorem exists_witness_iff : (∃ g h : G, Witness g h) ↔ Criterion G := by
  refine ⟨fun ⟨_,_,hw⟩ => necessary hw, ?_⟩
  rintro ⟨g,d,m,hx,hn⟩
  rcases two_dichotomy (G := G) with ⟨x,y,hxy,hc⟩ | h
  · exact coprime_witness x y hxy hc
  have hp : zpowers d ≠ ⊤ := by
    intro ht
    have hh : generated g d ≤ zpowers d := ht.symm ▸ le_top
    have hc : ⁅generated g d,generated g d⁆ ≤ (⊥ : Subgroup G) := by
      apply commutator_le.mpr
      intro a ha b hb
      exact mem_bot.mpr (cyclic_comm (hh ha) (hh hb))
    exact hn (mem_bot.mp (hc hx))
  obtain ⟨N,hN,hd,hp'⟩ := h _ hp
  exact ⟨g,g * d,normal_witness (hd (mem_zpowers d)) hp' hx hn⟩

end
end QuotientWords
