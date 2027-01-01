/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoCosets
public import Mathlib.Data.Nat.Squarefree

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! Sylow reduction and squarefree element orders. -/
namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] {g d : G} {m : ℕ}

theorem project {K : Type*} [Group K] (f : G →* K)
    (hx : d ^ m ∈ ⁅generated g d, generated g d⁆) (hne : f (d ^ m) ≠ 1) :
    Criterion K := by
  have hle : (generated g d).map f ≤ generated (f g) (f d) := by
    rw [map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    intro a ha
    rcases (show a = g ∨ a = d from ha) with ha | ha
    · rw [ha]
      exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [ha]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have H := mem_map_of_mem f hx
  rw [map_commutator,map_pow] at H
  rw [map_pow] at hne
  exact ⟨f g,f d,m,commutator_mono hle hle H,hne⟩

theorem subgroup_inherit (P : Subgroup G) (h : Criterion P) : Criterion G := by
  obtain ⟨g,d,m,hx,hn⟩ := h
  apply project P.subtype hx
  rw [← map_one P.subtype]
  exact fun he => hn (P.subtype_injective he)

variable [Finite G]

theorem sylow_criterion [Group.IsNilpotent G] :
    Criterion G ↔ ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Criterion P := by
  constructor
  · rintro ⟨g,d,m,hx,hn⟩
    obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 5 rfl rfl |>.mp
      (inferInstance : Group.IsNilpotent G)
    by_contra hh
    apply hn
    apply e.symm.injective
    rw [map_one]
    funext p P
    by_contra he
    have hp := (Nat.mem_primeFactors.mp p.property).1
    let f : G →* P := (Pi.evalMonoidHom _ P).comp
      ((Pi.evalMonoidHom _ p).comp e.symm.toMonoidHom)
    exact hh ⟨p,hp,P,project f hx he⟩
  · rintro ⟨p,_,P,h⟩
    exact subgroup_inherit (P : Subgroup G) h

/-- A generator cannot vanish in the abelianization of a noncyclic
nilpotent two-generator subgroup. -/
theorem derived_generator [Group.IsNilpotent G]
    (hd : d ∈ ⁅generated g d, generated g d⁆) : d = 1 := by
  let H := generated g d
  let a : H := ⟨g,Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let b : H := ⟨d,Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have gen (K : Subgroup H) (ha : a ∈ K) (hb : b ∈ K) : K = ⊤ := by
    rw [← map_subtype_inj,Subgroup.map_top,range_subtype]
    refine le_antisymm (map_subtype_le _) ((Subgroup.closure_le _).mpr ?_)
    intro x hx
    rcases (show x = g ∨ x = d from hx) with e | e
    · exact mem_map.mpr ⟨a,ha,e.symm⟩
    · exact mem_map.mpr ⟨b,hb,e.symm⟩
  have hb : b ∈ _root_.commutator H := by
    change d ∈ ⁅H,H⁆ at hd
    rw [← map_subtype_commutator] at hd
    obtain ⟨x,hx,he⟩ := mem_map.mp hd
    rwa [← show x = b from Subtype.ext he]
  rcases eq_top_or_exists_le_coatom (zpowers a) with ht | ⟨K,hK,hle⟩
  · have hc : _root_.commutator H ≤ (⊥ : Subgroup H) := by
      apply commutator_le.mpr
      intro u _ v _
      exact mem_bot.mpr (cyclic_comm (c := a) (by rw [ht]; exact mem_top _)
        (by rw [ht];exact mem_top _))
    exact congrArg Subtype.val (mem_bot.mp (hc hb))
  · have : K.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom K hK
    have hk : K ⊔ zpowers b = ⊤ :=
      gen _ ((show K ≤ K ⊔ zpowers b from le_sup_left) (hle (mem_zpowers a)))
        ((show zpowers b ≤ K ⊔ zpowers b from le_sup_right) (mem_zpowers b))
    have hc := Normal.commutator_le_of_self_sup_commutative_eq_top hk
    exact (hK.ne_top (gen K (hle (mem_zpowers a)) (hc hb))).elim

theorem prime_order_intersection [Group.IsNilpotent G] (hp : (orderOf d).Prime)
    (hx : d ^ m ∈ ⁅generated g d, generated g d⁆) : d ^ m = 1 := by
  by_contra hn
  have hco := hp.coprime_iff_not_dvd.mpr (mt orderOf_dvd_iff_pow_eq_one.mp hn)
  have hmem : d ∈ zpowers (d ^ m) := mem_zpowers_pow_iff.mpr hco.symm
  have he := derived_generator (zpowers_le.mpr hx hmem)
  exact hn (by rw [he,one_pow])

theorem no_squarefree [Group.IsNilpotent G] (hs : ∀ a : G, Squarefree (orderOf a)) :
    ¬ Criterion G := by
  intro h
  obtain ⟨p,hp,P,g,d,m,hx,hn⟩ := sylow_criterion.mp h
  have : Fact p.Prime := ⟨hp⟩
  have hsd : Squarefree (orderOf d) := by rw [Subgroup.orderOf_mk]; exact hs _
  obtain ⟨k,hk⟩ := (IsPGroup.iff_orderOf.mp P.isPGroup) d
  have hkp : k < 2 := by
    by_contra! hk'
    apply Nat.squarefree_iff_prime_squarefree.mp hsd p hp
    rw [hk,← pow_two]
    exact pow_dvd_pow p hk'
  have he : orderOf d ≠ 1 := by
    intro h1
    exact hn (by rw [orderOf_eq_one_iff.mp h1,one_pow])
  have hk1 : k = 1 := by
    have hk0 : k ≠ 0 := fun h0 => he (by rw [hk,h0,pow_zero])
    omega
  have hd : (orderOf d).Prime := by rwa [hk,hk1,pow_one]
  exact hn (prime_order_intersection hd hx)

end QuotientWords
