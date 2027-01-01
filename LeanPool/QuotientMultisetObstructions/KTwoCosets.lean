/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoExact

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! Direct verification of the multiplicity obstruction in Theorem 3.1. -/
namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] [Finite G] {g h d : G} {m : ℕ}

/-- A nonempty set preserved by left translation contains a right coset,
and the complement of that coset is preserved as well. -/
theorem peel (s : Finset G) [DecidableEq G] (hne : s.Nonempty)
    (hs : ∀ a ∈ s, d * a ∈ s) :
    ∃ t : Finset G, t ⊆ s ∧ t.Nonempty ∧ t.card = orderOf d ∧
      (∀ a ∈ t, d * a ∈ t) ∧ (∀ a ∈ s \ t, d * a ∈ s \ t) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨a,ha⟩ := hne
  let p : zpowers d ↪ G := ⟨fun b => b.val * a,
    fun _ _ he => Subtype.ext (mul_right_cancel he)⟩
  let t := Finset.univ.map p
  have mem (b : G) (hb : b ∈ zpowers d) : b*a ∈ t :=
    Finset.mem_map.mpr ⟨⟨b,hb⟩,Finset.mem_univ _,rfl⟩
  have stab (b : G) (hb : b ∈ zpowers d) (x : G) (hx : x ∈ t) : b*x ∈ t := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hx
    change b * (c.val * a) ∈ t
    rw [← mul_assoc]
    exact mem _ (mul_mem hb c.property)
  refine ⟨t,?_,⟨_,mem 1 (one_mem _)⟩,?_,stab d (mem_zpowers d),?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hx
    change b.val * a ∈ s
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr b.property)
    rw [← hk]
    clear hk
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [pow_succ',mul_assoc]; exact hs _ ih
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_zpowers]
  · intro x hx
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hs x hxs,fun he => hxt ?_⟩
    simpa using stab d⁻¹ (inv_mem (mem_zpowers d)) _ he

theorem orbit_dvd (s : Finset G) (hs : ∀ a ∈ s, d * a ∈ s) : orderOf d ∣ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨t,ht,hte,hc,_,hu⟩ := peel s hne hs
    rw [← Finset.card_sdiff_add_card_eq_card ht,hc]
    exact dvd_add (ih _ (Finset.sdiff_ssubset ht hte) hu) dvd_rfl

theorem realized_dvd (hr : Realizable (A g h m)) : orderOf (g⁻¹*h) ∣ m := by
  classical
  by_cases hne : g = h
  · simp [hne]
  let := Fintype.ofFinite G
  obtain ⟨f,hf⟩ := permutation_of_realizable hr
  let q := fun a => f a * a⁻¹
  let s := Finset.univ.filter (fun a => h = q a)
  have hc : s.card = m := by
    have he := congrArg (Multiset.count h) hf
    rw [Multiset.count_map,A,Multiset.count_add,Multiset.count_replicate,
      Multiset.count_replicate_self,ite_eq_right hne,zero_add] at he
    exact he
  have H (x : G) : q x = g ∨ q x = h := by
    have hmem := Multiset.mem_map_of_mem (fun a => f a * a⁻¹)
      (show x ∈ Finset.univ.val from Finset.mem_univ x)
    rw [hf,A,Multiset.mem_add] at hmem
    exact hmem.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate
  rw [← hc]
  apply orbit_dvd
  intro x hx
  let y := g⁻¹*h*x
  have hqx : h = q x := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases H y with hy | hy
  · have he : f y = f x := by
      rw [mul_inv_eq_iff_eq_mul.mp hy,mul_inv_eq_iff_eq_mul.mp hqx.symm]
      dsimp [y]
      group
    rw [f.injective he] at hy
    exact (hne (hy.symm.trans hqx.symm)).elim
  · exact hy.symm

theorem select_cosets (s : Finset G) (hs : ∀ a ∈ s, d * a ∈ s) (k : ℕ)
    (hk : orderOf d * k ≤ s.card) :
    ∃ t : Finset G, t ⊆ s ∧ t.card = orderOf d * k ∧ ∀ a ∈ t, d * a ∈ t := by
  classical
  induction k generalizing s with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    have hp := orderOf_pos d
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t,ht,_,hc,htd,hrest⟩ := peel s hne hs
    have hlen := Finset.card_sdiff_add_card_eq_card ht
    obtain ⟨u,hu,hcu,hud⟩ := ih _ hrest (by omega)
    have hd : Disjoint u t := Disjoint.mono_left hu Finset.sdiff_disjoint
    refine ⟨u ∪ t, Finset.union_subset (hu.trans Finset.sdiff_subset) ht,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hd,hcu,hc,Nat.mul_succ]
    · intro x hx
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (hud x) (htd x))

theorem realized_iff_dvd (hm : m ≤ Nat.card G) :
    Realizable (A g h m) ↔ orderOf (g⁻¹*h) ∣ m := by
  classical
  refine ⟨realized_dvd,?_⟩
  rintro ⟨k,rfl⟩
  let := Fintype.ofFinite G
  have hu : (Finset.univ : Finset G).card = Nat.card G := by
    rw [Finset.card_univ,Nat.card_eq_fintype_card]
  obtain ⟨t,ht,hc,hd⟩ := select_cosets (Finset.univ : Finset G) (d := g⁻¹*h)
    (fun _ _ => Finset.mem_univ _) k (by rwa [hu])
  let f := fun a => if a ∈ t then h*a else g*a
  have sep (a b : G) (ha : a ∈ t) (hb : b ∉ t) (he : h*a = g*b) : False := by
    have h' : g⁻¹*h*a = b := by rw [mul_assoc,he,inv_mul_cancel_left]
    exact hb (h' ▸ hd a ha)
  have hi : Function.Injective f := by
    intro a b he
    dsimp [f] at he
    split_ifs at he with ha hb hb
    · exact mul_left_cancel he
    · exact (sep a b ha hb he).elim
    · exact (sep b a hb ha he.symm).elim
    · exact mul_left_cancel he
  let c := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := G)).symm).symm
  let p := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨c.trans p,c,?_⟩
  let q := fun x => f x * x⁻¹
  change Multiset.map (q ∘ c) Finset.univ.val = _
  rw [← Multiset.map_map,Multiset.map_univ_val_equiv]
  let s := Finset.univ \ t
  have he : s.val + t.val = Finset.univ.val :=
    congrArg Finset.val ((Finset.disjUnion_eq_union s t Finset.sdiff_disjoint).trans
      (Finset.sdiff_union_of_subset ht))
  have hs : s.card = Nat.card G - orderOf (g⁻¹*h) * k := by
    have hlen : s.card + t.card = Finset.univ.card := Finset.card_sdiff_add_card_eq_card ht
    omega
  have eqs : Multiset.map q s.val = Multiset.map (Function.const G g) s.val := by
    apply Multiset.map_congr rfl
    intro x hx
    have hxt : x ∉ t := (Finset.mem_sdiff.mp hx).2
    simp [q,f,hxt]
  have eqt : Multiset.map q t.val = Multiset.map (Function.const G h) t.val := by
    apply Multiset.map_congr rfl
    intro x hx
    have hxt : x ∈ t := hx
    simp [q,f,hxt]
  rw [← he,Multiset.map_add,eqs,eqt,Multiset.map_const,Multiset.map_const,
    Finset.card_val,Finset.card_val,hs,hc]
  rfl

/-- An intrinsic criterion for a two-value product-one obstruction. -/
theorem two_value_classification :
    (∃ (g h : G) (m : ℕ), m ≤ Nat.card G ∧ ProductOne (A g h m) ∧
      ¬ Realizable (A g h m)) ↔
    ∃ g d : G, zpowers d ⊓ ⁅generated g d,generated g d⁆ ≠ ⊥ := by
  have h : (∃ (g h : G) (m : ℕ), m ≤ Nat.card G ∧ ProductOne (A g h m) ∧
      ¬ Realizable (A g h m)) ↔ Criterion G := by
    rw [show Criterion G ↔ _ from problem5_6.symm]
    constructor
    · rintro ⟨g,h,m,hm,hp,hr⟩
      exact ⟨g,h,m,hm,hp,mt (realized_iff_dvd hm).mpr hr⟩
    · rintro ⟨g,h,m,hm,hp,hd⟩
      exact ⟨g,h,m,hm,hp,mt (realized_iff_dvd hm).mp hd⟩
  rw [h]
  constructor
  · rintro ⟨g,d,m,hx,hn⟩
    refine ⟨g,d,fun he => hn ?_⟩
    exact (eq_bot_iff_forall _).mp he _ ⟨pow_mem (mem_zpowers d) m,hx⟩
  · rintro ⟨g,d,h⟩
    rw [ne_eq,eq_bot_iff_forall] at h
    push Not at h
    obtain ⟨x,⟨hx,hx'⟩,hn⟩ := h
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hx)
    exact ⟨g,d,m,hx',hn⟩

end QuotientWords
