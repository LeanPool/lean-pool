/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NovakNormalReduction
public import Mathlib.Topology.UrysohnsLemma

/-!
# Novak's space is not normal

We show, without any set-theoretic hypothesis beyond ZFC, that Novak's space `Carrier` is not
normal. The argument uses only three properties of the selected points: every countably infinite
subset of `βℕ` has a selected point in its closure, no selected point is principal, and the
selected set is disjoint from its image under the adjacent-integer involution.

Write `π m` for the first coordinate of the unpairing of `m`, so that the fibres of `π` partition
`ℕ` into infinitely many infinite sets.

* For each `n` choose a selected point `c n` containing the fibre over `n`.
* Some selected point `p` lies in the closure of the involution's image of `{c n}` without
  belonging to it; its image `q` lies in the closure `K` of `{c n}` and outside the space.
* Every point `y` of `K` is determined by its image under `π`: a set `E` belongs to `y` exactly
  when `y` contains the preimage of `{n | E ∈ c n}`. So `K` meets the closed set `F` of
  ultrafilters with the same image under `π` as `q` only in `q`.
* Every basic neighbourhood of `q` contains infinitely many points of `F`, obtained as images of
  the ultrafilter `map π q` under sections of `π`; hence it contains a selected point of `F`.
* A Urysohn function separating the traces of `K` and `F` on the space would extend over `βℕ`
  and take both values `0` and `1` at `q`.

## Main statements

* `TopologyByExample.NovakSpace.injOn_map_closure_range`: points of the closure of the range of
  `c` are determined by their images under `π`.
* `TopologyByExample.NovakSpace.exists_selected_map_eq`: given a prescribed image `u` under `π`,
  a selected point with image `u` in every basic neighbourhood `{y | E ∈ y}` such that
  `{n | E ∈ c n} ∈ u`.
* `TopologyByExample.NovakSpace.not_normalSpace`: Novak's space is not normal.

This file was written by Claude (Anthropic's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter
namespace TopologyByExample.NovakSpace
open NovakAccumulation NovakInvolution

/-- The first coordinate of the unpairing of a natural number. Its fibres partition `ℕ` into
infinitely many infinite sets. -/
def fibreIndex (m : ℕ) : ℕ := (Nat.unpair m).1

/-- The pair `(n, k)` lies in the fibre over `n`. -/
theorem fibreIndex_pair (n k : ℕ) : fibreIndex (Nat.pair n k) = n := by
  simp [fibreIndex]

/-- Each fibre of `fibreIndex` is infinite. -/
theorem infinite_fibreIndex_fibre (n : ℕ) : (fibreIndex ⁻¹' {n}).Infinite := by
  refine (infinite_range_of_injective (f := Nat.pair n)
    fun k j h ↦ (Nat.pair_eq_pair.mp h).2).mono ?_
  rintro _ ⟨k, rfl⟩
  exact fibreIndex_pair n k

/-- If each `c n` contains the fibre of `π` over `n`, then a point `y` of the closure of the range
of `c` contains a set `E` exactly when it contains the preimage of `{n | E ∈ c n}`. -/
theorem mem_iff_of_mem_closure_range {α β : Type*} {π : α → β} {c : β → Ultrafilter α}
    (hc : ∀ n, π ⁻¹' {n} ∈ c n) {y : Ultrafilter α} (hy : y ∈ closure (range c))
    (E : Set α) : E ∈ y ↔ π ⁻¹' {n | E ∈ c n} ∈ y := by
  let W : Set α := {m | m ∈ E ↔ E ∈ c (π m)}
  have hW : W ∈ y := by
    refine closure_minimal ?_ (ultrafilter_isClosed_basic W) hy
    rintro _ ⟨n, rfl⟩
    by_cases hn : E ∈ c n
    · refine mem_of_superset (inter_mem hn (hc n)) ?_
      rintro m ⟨hmE, hm⟩
      change m ∈ E ↔ E ∈ c (π m)
      rw [show π m = n from hm]
      exact iff_of_true hmE hn
    · refine mem_of_superset (inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr hn) (hc n)) ?_
      rintro m ⟨hmE, hm⟩
      change m ∈ E ↔ E ∈ c (π m)
      rw [show π m = n from hm]
      exact iff_of_false hmE hn
  exact Filter.congr_sets hW

/-- If each `c n` contains the fibre of `π` over `n`, then the image under `π` is injective on the
closure of the range of `c`. -/
theorem injOn_map_closure_range {α β : Type*} {π : α → β} {c : β → Ultrafilter α}
    (hc : ∀ n, π ⁻¹' {n} ∈ c n) : InjOn (Ultrafilter.map π) (closure (range c)) := by
  intro y hy z hz h
  refine Ultrafilter.ext fun E ↦ ?_
  rw [mem_iff_of_mem_closure_range hc hy, mem_iff_of_mem_closure_range hc hz,
    ← Ultrafilter.mem_map, ← Ultrafilter.mem_map, h]

/-- The ultrafilters with a given image under a map form a closed set. -/
theorem isClosed_setOf_map_eq {α β : Type*} (π : α → β) (u : Ultrafilter β) :
    IsClosed {y : Ultrafilter α | Ultrafilter.map π y = u} :=
  isClosed_singleton.preimage (NovakInvolution.continuous_map π)

open Classical in
/-- A point of the fibre of `fibreIndex` over `n` indexed by `k`, chosen inside `E` whenever `E`
meets that fibre in an infinite set; different indices give different points. -/
private def fibrePoint (E : Set ℕ) (k n : ℕ) : ℕ :=
  if h : (E ∩ fibreIndex ⁻¹' {n}).Infinite then (h.natEmbedding _ k).val else Nat.pair n k

/-- The point `fibrePoint E k n` lies in the fibre over `n`. -/
private theorem fibreIndex_fibrePoint (E : Set ℕ) (k n : ℕ) :
    fibreIndex (fibrePoint E k n) = n := by
  unfold fibrePoint
  split_ifs with h
  · exact (h.natEmbedding _ k).property.2
  · exact fibreIndex_pair n k

/-- The point `fibrePoint E k n` lies in `E` when `E` meets the fibre over `n` infinitely. -/
private theorem fibrePoint_mem {E : Set ℕ} {n : ℕ} (h : (E ∩ fibreIndex ⁻¹' {n}).Infinite) (k : ℕ) :
    fibrePoint E k n ∈ E := by
  unfold fibrePoint
  split_ifs
  exact (h.natEmbedding _ k).property.1

/-- Different indices `k` give disjoint sets of fibre points. -/
private theorem eq_of_fibrePoint_eq {E : Set ℕ} {k j n m : ℕ}
    (h : fibrePoint E k n = fibrePoint E j m) : k = j := by
  have hnm : n = m := by
    rw [← fibreIndex_fibrePoint E k n, h, fibreIndex_fibrePoint]
  subst hnm
  unfold fibrePoint at h
  split_ifs at h with hi
  · exact (hi.natEmbedding _).injective (Subtype.ext h)
  · exact (Nat.pair_eq_pair.mp h).2

/-- Each fibre of `fibreIndex` is contained in a selected point. -/
theorem exists_selected_fibre (n : ℕ) : ∃ p ∈ selected, fibreIndex ⁻¹' {n} ∈ p := by
  obtain ⟨p, hp, hpc, -⟩ := meets_accumulation ⟨pure '' (fibreIndex ⁻¹' {n}),
    (to_countable _).image _, (infinite_fibreIndex_fibre n).image Ultrafilter.pure_injective.injOn⟩
  refine ⟨p, hp, closure_minimal ?_ (ultrafilter_isClosed_basic _) hpc⟩
  rintro _ ⟨m, hm, rfl⟩
  exact hm

/-- Suppose each `c n` is selected and contains the fibre over `n`. If `E` belongs to `c n` for
`u`-almost every `n`, then some selected point contains `E` and has image `u` under
`fibreIndex`. -/
theorem exists_selected_map_eq {c : ℕ → Ultrafilter ℕ} (hcs : ∀ n, c n ∈ selected)
    (hc : ∀ n, fibreIndex ⁻¹' {n} ∈ c n) {u : Ultrafilter ℕ} {E : Set ℕ}
    (hE : {n | E ∈ c n} ∈ u) :
    ∃ y ∈ selected, Ultrafilter.map fibreIndex y = u ∧ E ∈ y := by
  let w : ℕ → Ultrafilter ℕ := fun k ↦ Ultrafilter.map (fibrePoint E k) u
  have hmap (k : ℕ) : Ultrafilter.map fibreIndex (w k) = u := by
    have he : fibreIndex ∘ fibrePoint E k = id := funext (fibreIndex_fibrePoint E k)
    simp only [w, Ultrafilter.map_map, he, Ultrafilter.map_id]
  have hmem (k : ℕ) : E ∈ w k := by
    refine Ultrafilter.mem_map.mpr (mem_of_superset hE fun n hn ↦ fibrePoint_mem ?_ k)
    exact fun hfin ↦ selected_notMem_finite (hcs n) hfin (inter_mem hn (hc n))
  have hrange (k : ℕ) : range (fibrePoint E k) ∈ w k := by
    exact Filter.range_mem_map
  have hinj : Function.Injective w := by
    intro k j hkj
    have hk := hrange k
    rw [hkj] at hk
    obtain ⟨_, ⟨n, rfl⟩, ⟨m, hm⟩⟩ := Ultrafilter.nonempty_of_mem (inter_mem hk (hrange j))
    exact eq_of_fibrePoint_eq hm.symm
  obtain ⟨y, hy, hyc, -⟩ :=
    meets_accumulation ⟨range w, countable_range w, infinite_range_of_injective hinj⟩
  have hsub : range w ⊆ {y | Ultrafilter.map fibreIndex y = u} ∩ {y | E ∈ y} := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hmap k, hmem k⟩
  have hyK := closure_minimal hsub
    ((isClosed_setOf_map_eq _ _).inter (ultrafilter_isClosed_basic E)) hyc
  exact ⟨y, hy, hyK.1, hyK.2⟩

/-- Novak's space is not normal. -/
theorem not_normalSpace : ¬ NormalSpace Carrier := by
  intro hn
  choose c hcs hc using exists_selected_fibre
  have hcinj : Function.Injective c := by
    intro n m h
    have hm := hc m
    rw [← h] at hm
    obtain ⟨x, hxn, hxm⟩ := Ultrafilter.nonempty_of_mem (inter_mem (hc n) hm)
    exact hxn.symm.trans hxm
  let C : Set (Ultrafilter ℕ) := range c
  have hCi : C.Infinite := infinite_range_of_injective hcinj
  obtain ⟨p, hp, hpc, -⟩ := meets_accumulation ⟨extension '' C, (countable_range c).image _,
    hCi.image extension_involutive.injective.injOn⟩
  have hqC : extension p ∈ closure C := by
    change p ∈ closure (homeomorph '' C) at hpc
    rwa [← homeomorph.image_closure, homeomorph.image_eq_preimage_symm] at hpc
  have hqX : extension p ∉ underlying := by
    rintro (hq | hq)
    · exact disjoint_left.mp selected_disjoint_principals hp
        ((extension_mem_principals_iff p).mp hq)
    · exact disjoint_left.mp selected_disjoint_image hq ⟨p, hp, rfl⟩
  let F : Set (Ultrafilter ℕ) :=
    {y | Ultrafilter.map fibreIndex y = Ultrafilter.map fibreIndex (extension p)}
  have hqF : extension p ∈ closure (selected ∩ F) := by
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    obtain ⟨_, ⟨E, rfl⟩, hE, hEU⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hU
    have hN : {n | E ∈ c n} ∈ Ultrafilter.map fibreIndex (extension p) :=
      Ultrafilter.mem_map.mpr ((mem_iff_of_mem_closure_range hc hqC E).mp hE)
    obtain ⟨y, hy, hyF, hyE⟩ := exists_selected_map_eq hcs hc hN
    exact ⟨y, hEU hyE, hy, hyF⟩
  let A : Set Carrier := Subtype.val ⁻¹' closure C
  let B : Set Carrier := Subtype.val ⁻¹' F
  have hA : IsClosed A := isClosed_closure.preimage continuous_subtype_val
  have hB : IsClosed B := (isClosed_setOf_map_eq _ _).preimage continuous_subtype_val
  have hAB : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦
    hqX (injOn_map_closure_range hc hxA hqC hxB ▸ x.property)
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let h : C(Carrier, unitInterval) := ⟨fun x ↦ ⟨f x, hf01 x⟩, f.continuous.subtype_mk _⟩
  obtain ⟨g, hg⟩ := exists_extension_compact h
  have h0 : extension p ∈ g ⁻¹' {0} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage g.continuous) hqC
    rintro _ ⟨n, rfl⟩
    let x : Carrier := ⟨c n, Or.inr (hcs n)⟩
    change g x.val = 0
    rw [hg x]
    exact Subtype.ext (hf0 (subset_closure (mem_range_self n) : x.val ∈ closure C))
  have h1 : extension p ∈ g ⁻¹' {1} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage g.continuous) hqF
    rintro y ⟨hy, hyF⟩
    let x : Carrier := ⟨y, Or.inr hy⟩
    change g x.val = 1
    rw [hg x]
    exact Subtype.ext (hf1 (show x.val ∈ F from hyF))
  have h01 : (0 : unitInterval) = 1 := (mem_singleton_iff.mp h0).symm.trans h1
  exact zero_ne_one h01

end TopologyByExample.NovakSpace
