/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.StationaryGraphTopology
public import Mathlib.Data.Nat.Pairing

/-!
# The tail of a stationary graph

Every countable open cover contains whole tubes on a final segment. Clopen
partitions therefore induce clopen partitions of the unit interval.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
namespace TopologyByExample.StationaryGraph
variable {ι : Type*} [LinearOrder ι] {F : Frame ι}

/-- Every real colour occurs past any prescribed index. -/
theorem exists_above_height (t : unitInterval) (b : ι) :
    ∃ x : Graph F, b < idx F x ∧ height F x = t := by
  classical
  choose f hf using F.below
  obtain ⟨_,_,h⟩ := F.press t f (fun _ ↦ 0) (fun x _ ↦ hf x)
  obtain ⟨x,hb,ht,_,_⟩ := h b
  exact ⟨⟨x⟩,hb,ht⟩

/-- A whole tail of one interval-neighbourhood is contained in a single cover member. -/
theorem exists_tail_tube (t : unitInterval) (U : ℕ → Set (Graph F))
    (ho : ∀ n, IsOpen (U n)) (hc : ∀ x, ∃ n, x ∈ U n) :
    ∃ (b : ι) (n : ℕ) (V : Set unitInterval), IsOpen V ∧ t ∈ V ∧
      ∀ y, b < idx F y → height F y ∈ V → y ∈ U n := by
  classical
  let ball (r : unitInterval) (k : ℕ) := Metric.ball r (1 / ((k : ℝ) + 1))
  have data (x : F.levels) : ∃ l < x.val, ∃ n k : ℕ,
      box F l x.val (ball (F.color x) k) ⊆ U n := by
    obtain ⟨n,hn⟩ := hc ⟨x⟩
    obtain ⟨l,hl,V,hV,hxV,hs⟩ := ho n ⟨x⟩ hn
    obtain ⟨k,_,hh⟩ := Metric.nhds_basis_ball_inv_nat_succ.mem_iff.mp (hV.mem_nhds hxV)
    exact ⟨l,hl,n,k,fun y hy ↦ hs ⟨hy.1,hy.2.1,hh hy.2.2⟩⟩
  choose l hl n k hh using data
  obtain ⟨b,i,hi⟩ := F.press t l (fun x ↦ Nat.pair (n x) (k x)) (fun x _ ↦ hl x)
  obtain ⟨a,_,_,_,ha⟩ := hi b
  refine ⟨b,n a,ball t (k a),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),?_⟩
  intro y hby hy
  obtain ⟨x,hyx,hxt,hxb,hxi⟩ := hi (idx F y)
  obtain ⟨hn,hk⟩ := Nat.pair_eq_pair.mp (hxi.trans ha.symm)
  rw [← hn]
  exact hh x ⟨hxb ▸ hby,hyx.le,by simpa only [hxt,hk] using hy⟩

/-- The colours having a neighbourhood with a final tube inside a given set. -/
def zone (U : Set (Graph F)) : Set unitInterval := {t | ∃ (b : ι) (V : Set unitInterval),
  IsOpen V ∧ t ∈ V ∧ ∀ y, b < idx F y → height F y ∈ V → y ∈ U}

theorem isOpen_zone (U : Set (Graph F)) : IsOpen (zone U) := by
  apply isOpen_iff_forall_mem_open.2
  rintro t ⟨b,V,ho,ht,h⟩
  exact ⟨V,fun _ hv ↦ ⟨b,V,ho,hv,h⟩,ho,ht⟩

theorem zone_disjoint {U V : Set (Graph F)} (hd : Disjoint U V) : Disjoint (zone U) (zone V) := by
  apply disjoint_left.2
  rintro t ⟨b,W,_,ht,h⟩ ⟨c,W',_,ht',h'⟩
  obtain ⟨x,hx,he⟩ := exists_above_height (F := F) t (max b c)
  exact disjoint_left.1 hd (h x ((le_max_left _ _).trans_lt hx) (he ▸ ht))
    (h' x ((le_max_right _ _).trans_lt hx) (he ▸ ht'))

theorem zone_pair {U V : Set (Graph F)} (hU : IsOpen U) (hV : IsOpen V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V) (t : unitInterval) : t ∈ zone U ∨ t ∈ zone V := by
  classical
  let A (n : ℕ) := if n = 0 then U else V
  have ho n : IsOpen (A n) := by by_cases hn : n = 0 <;> simp [A,hn,hU,hV]
  obtain ⟨b,n,W,hW,ht,h⟩ := exists_tail_tube t A ho (fun x ↦ (hc x).elim
    (fun h ↦ ⟨0,by simpa [A] using h⟩) (fun h ↦ ⟨1,by simpa [A] using h⟩))
  by_cases hn : n = 0
  · exact Or.inl ⟨b,W,hW,ht,by simpa [A,hn] using h⟩
  · exact Or.inr ⟨b,W,hW,ht,by simpa [A,hn] using h⟩

/-- A compact set of colours in the zone has a single common tail bound. -/
theorem compact_zone [Nonempty ι] {K : Set unitInterval} (hK : IsCompact K)
    {U : Set (Graph F)} (hs : K ⊆ zone U) :
    ∃ b : ι, ∀ x, b < idx F x → height F x ∈ K → x ∈ U := by
  classical
  choose b W ho hm hh using fun t : K ↦ hs t.property
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover W ho (fun t ht ↦ mem_iUnion.2 ⟨⟨t,ht⟩,hm ⟨t,ht⟩⟩)
  obtain ⟨c,hc⟩ := (s.finite_toSet.image b).bddAbove
  refine ⟨c,?_⟩
  intro x hx hk
  obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp (hs hk)
  exact hh t x ((hc (mem_image_of_mem b ht)).trans_lt hx) he

/-- A clopen subset containing the entire zero fibre must meet the entire-one-fibre test:
it cannot miss every point of colour one. -/
theorem not_endpoint_separator {U : Set (Graph F)} (hU : IsClopen U)
    (hz : ∀ x, height F x = 0 → x ∈ U) (ho : ∀ x, height F x = 1 → x ∉ U) : False := by
  classical
  have hc (t : unitInterval) := zone_pair hU.2 hU.1.isOpen_compl
    (fun x ↦ Classical.em (x ∈ U)) t
  have hd : Disjoint (zone U) (zone Uᶜ) := zone_disjoint disjoint_compl_right
  have he : (zone U)ᶜ = zone Uᶜ := by
    ext t
    exact ⟨fun h ↦ (hc t).resolve_left h, fun h h' ↦ disjoint_left.1 hd h' h⟩
  have hcl : IsClopen (zone U) :=
    ⟨isOpen_compl_iff.mp (he ▸ isOpen_zone Uᶜ),isOpen_zone U⟩
  have h0 : (0 : unitInterval) ∈ zone U := by
    rcases hc 0 with h | ⟨b,V,_,ht,hh⟩
    · exact h
    · obtain ⟨x,hx,htx⟩ := exists_above_height (F := F) 0 b
      exact False.elim (hh x hx (htx ▸ ht) (hz x htx))
  have h1 : (1 : unitInterval) ∈ zone U := hcl.eq_univ ⟨0,h0⟩ ▸ mem_univ _
  obtain ⟨b,V,_,ht,hh⟩ := h1
  obtain ⟨x,hx,htx⟩ := exists_above_height (F := F) 1 b
  exact ho x htx (hh x hx (htx ▸ ht))

instance [Nonempty ι] [WellFoundedLT ι] : NormalSpace (Graph F) where
  normal A B hA hB hd := by
    classical
    let CA := (zone Aᶜ)ᶜ
    let CB := (zone Bᶜ)ᶜ
    have hc (t : unitInterval) := zone_pair hA.isOpen_compl hB.isOpen_compl
      (fun x ↦ (Classical.em (x ∈ A)).elim (fun h ↦ Or.inr (disjoint_left.1 hd h)) Or.inl) t
    have hdis : Disjoint CA CB :=
      disjoint_left.2 fun _ h h' ↦ (hc _).elim h h'
    obtain ⟨O,P,hO,hP,hAO,hBP,hOP⟩ := normal_separation
      (isOpen_zone Aᶜ).isClosed_compl (isOpen_zone Bᶜ).isClosed_compl hdis
    obtain ⟨a,ha⟩ := compact_zone hO.isClosed_compl.isCompact (compl_subset_comm.mp hAO)
    obtain ⟨b,hb⟩ := compact_zone hP.isClosed_compl.isCompact (compl_subset_comm.mp hBP)
    let c := max a b
    let I := {x : Graph F | idx F x ≤ c}
    have hI : IsClopen I := isClopen_initial _
    obtain ⟨K,hK,hKb,hKa⟩ := bounded_pair c hB.isOpen_compl hA.isOpen_compl
      (fun x _ ↦ (Classical.em (x ∈ A)).elim (fun h ↦ Or.inl (disjoint_left.1 hd h)) Or.inr)
    let Q := (I ∩ K) ∪ (Iᶜ ∩ height F ⁻¹' O)
    let R := (I ∩ Kᶜ) ∪ (Iᶜ ∩ height F ⁻¹' P)
    refine ⟨Q,R,
      (hI.2.inter hK.2).union (hI.1.isOpen_compl.inter (hO.preimage continuous_height)),
      (hI.2.inter hK.1.isOpen_compl).union
        (hI.1.isOpen_compl.inter (hP.preimage continuous_height)),?_,?_,?_⟩
    · intro x hx
      by_cases h : x ∈ I
      · exact Or.inl ⟨h,by by_contra e; exact hKa x h e hx⟩
      · exact Or.inr ⟨h,by by_contra e; exact ha x ((le_max_left a b).trans_lt
          (lt_of_not_ge h)) e hx⟩
    · intro x hx
      by_cases h : x ∈ I
      · exact Or.inl ⟨h,fun hh ↦ hKb hh hx⟩
      · exact Or.inr ⟨h,by by_contra e; exact hb x ((le_max_right a b).trans_lt
          (lt_of_not_ge h)) e hx⟩
    · apply disjoint_left.2
      rintro x (⟨h,h'⟩ | ⟨h,h'⟩) (⟨k,k'⟩ | ⟨k,k'⟩)
      · exact k' h'
      · exact k h
      · exact h k
      · exact disjoint_left.1 hOP h' k'

/-- Finitely many of the given cover members cover a tail of the graph. -/
theorem finite_tail [Nonempty ι] (U : ℕ → Set (Graph F)) (ho : ∀ n, IsOpen (U n))
    (hc : ∀ x, ∃ n, x ∈ U n) :
    ∃ (b : ι) (s : Finset ℕ), ∀ x, b < idx F x → ∃ n ∈ s, x ∈ U n := by
  classical
  choose b n V hV ht hp using fun t ↦ exists_tail_tube t U ho hc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun t _ ↦ mem_iUnion.2 ⟨t,ht t⟩)
  obtain ⟨c,hc⟩ := (s.finite_toSet.image b).bddAbove
  refine ⟨c,s.image n,fun x hx ↦ ?_⟩
  obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp (hs (mem_univ (height F x)))
  exact ⟨n t,Finset.mem_image_of_mem n ht,hp t x ((hc (mem_image_of_mem b ht)).trans_lt hx) he⟩

instance [Nonempty ι] [WellFoundedLT ι] : CountablyMetacompactSpace (Graph F) where
  pointFinite_refinement UC hUC hUo hcover := by
    classical
    obtain ⟨p,_,_⟩ := exists_above_height (F := F) 0 (Classical.arbitrary ι)
    obtain ⟨_,hA,_⟩ := mem_sUnion.mp (hcover ▸ mem_univ p)
    obtain ⟨U,rfl⟩ := hUC.exists_eq_range ⟨_,hA⟩
    have ho (n : ℕ) := hUo _ (mem_range_self n)
    have hc (x : Graph F) : ∃ n, x ∈ U n := by
      obtain ⟨_,⟨n,rfl⟩,hx⟩ := mem_sUnion.mp (hcover ▸ mem_univ x)
      exact ⟨n,hx⟩
    obtain ⟨b,s,hs⟩ := finite_tail U ho hc
    obtain ⟨c,hm,hopen⟩ := bounded_refinement b U ho (fun x _ ↦ hc x)
    let V n := if n ∈ s then U n else {x : Graph F | idx F x ≤ b ∧ c x = n}
    refine ⟨range V,?_,?_,?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      by_cases h : n ∈ s
      · simpa only [V,ite_eq_left h] using ho n
      · simpa only [V,ite_eq_right h] using hopen n
    · rw [sUnion_range, iUnion_eq_univ_iff]
      intro x
      by_cases h : idx F x ≤ b
      · refine ⟨c x,?_⟩
        by_cases e : c x ∈ s
        · simpa only [V,ite_eq_left e] using hm x h
        · exact by simp [V,e,h]
      · obtain ⟨n,hn,hx⟩ := hs x (lt_of_not_ge h)
        exact ⟨n,by simpa only [V,ite_eq_left hn] using hx⟩
    · intro x
      apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
      apply (((insert (c x) s : Finset ℕ).finite_toSet).image V).subset
      rintro _ ⟨⟨_,⟨n,rfl⟩⟩,hx,rfl⟩
      refine ⟨n,?_,rfl⟩
      by_cases hn : n ∈ s
      · exact Finset.mem_insert_of_mem hn
      · change x ∈ V n at hx
        have hcn : idx F x ≤ b ∧ c x = n := by simpa only [V,ite_eq_right hn,mem_ofPred_eq] using hx
        exact Finset.mem_insert.mpr (Or.inl hcn.2.symm)
    · rintro _ ⟨n,rfl⟩
      refine ⟨U n,mem_range_self n,?_⟩
      by_cases h : n ∈ s
      · simp [V,h]
      · rintro x hx
        obtain ⟨hb,he⟩ : idx F x ≤ b ∧ c x = n := by
          simpa only [V,ite_eq_right h,mem_ofPred_eq] using hx
        exact he ▸ hm x hb

end TopologyByExample.StationaryGraph
