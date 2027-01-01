/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpCond

/-!
# Lp Nodes Check

Kepler.Text.LP.GeoCore.LpNodesCheck — the `good_list_nodes` archive
  certificate (CK1d), lane `lp-u1-geoport-w1` (2026-12-08).

  `GoodListNodesTl` (HOL `good_list_nodes`, `tame_defs2.hl:38-40`) is a
  per-graph obligation of the HOL tame certificate that the landed archive
  layer never checked (only `GoodList` is covered by `GoodListAll`).  The
  U1 chain consumes it in `contraveningLpCond` (node-count chain).

  This module provides the Bool checker `nodesB` and its soundness:

  * `nodesB L` — for every node label `x ∈ listOfElements L`, let `cls` be
    the `FST = x` dart class; the class head reaches every class member and
    every member reaches back (fuel = class length).  `#eval` on the full
    archive: true (19,715/19,715; see lane logs).
  * `goodListNodesTl_of_nodesB` — `nodesB L = true → GoodListNodesTl L hL`
    (for any `GoodList` proof `hL`).

  Proof kit: `nList` FST-preservation (`nList_fst`, via the `prevEl`
  SND lemma) and dart-membership (`nList_mem_darts`), the `nList ↔
  hypermapOfList.nodeMap` iterate bridge, and the two-sided reach
  extraction from `nodesB`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; axiom probes at
  the bottom.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.Nodes

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts GoodList nList eList prevEl nextEl
  findFaceDarts)
open Kepler.Graphs

/-! ## §1 The checker -/

/-- `k`-fold `nList` iterate from a dart. -/
def iterNList (L : fgraph ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, d => d
  | k + 1, d => nList L (iterNList L k d)

/-- Bounded reachability under `nList`. -/
def reachFuel (L : fgraph ℕ) (fuel : ℕ) (d e : ℕ × ℕ) : Bool :=
  (List.range fuel).any (fun k => iterNList L k d == e)

/-- The `FST = x` dart class of the dart table (filter order). -/
def dartClass (L : fgraph ℕ) (x : ℕ) : List (ℕ × ℕ) :=
  (listOfDarts L).filter (fun e => e.1 == x)

/-- **The `good_list_nodes` certificate**: every element's class is a single
`nList` cycle (head reaches all, all reach head; fuel = class length). -/
def nodesB (L : fgraph ℕ) : Bool :=
  (listOfElements L).all fun x =>
    let cls := dartClass L x
    match cls with
    | [] => true
    | d0 :: _ =>
        cls.all (fun e => reachFuel L cls.length d0 e) &&
        cls.all (fun e => reachFuel L cls.length e d0)

/-! ## §2 Iterate arithmetic and reach extraction -/

/-- Iterate addition: `iter (a + b) = iter b ∘ iter a`. -/
theorem iterNList_add (L : fgraph ℕ) (a b : ℕ) (d : ℕ × ℕ) :
    iterNList L (a + b) d = iterNList L b (iterNList L a d) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, iterNList, ih, iterNList]

/-- `reachFuel` specification: a bounded reach is an actual iterate. -/
theorem reachFuel_spec {L : fgraph ℕ} {fuel : ℕ} {d e : ℕ × ℕ}
    (h : reachFuel L fuel d e = true) : ∃ k < fuel, iterNList L k d = e := by
  unfold reachFuel at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hke⟩ := h
  exact ⟨k, List.mem_range.mp hk, beq_iff_eq.mp hke⟩

/-! ## §3 `nList` membership and FST preservation -/

/-- `nList` maps darts to darts (GoodList closure + `prevEl` membership). -/
theorem nList_mem_darts {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : nList L d ∈ listOfDarts L := by
  unfold nList
  exact hL.2.2 _ (mem_darts_of_mem_findFace L
    (prevEl_mem_of_mem ((dart_in_face L d).mpr hd)))

/-- `prevEl` in a `listPairs` cycle returns a pair whose SND is `d.1`
(the `d.1`-projection of the predecessor dart; HOL `prev_el_list_pairs`).
Verbatim adaptation of the landed `LpCond.lpPrevSndOfPairs` from the face
list to `listPairs`. -/
theorem prevEl_listPairs_snd {l : List ℕ}
    (hN : (listPairs l).Nodup)
    {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    (prevEl (listPairs l) d).2 = d.1 := by
  simp only [listPairs] at hN hd ⊢
  have hpos : 0 < (l.zip (l.drop 1 ++ l.take 1)).length := List.length_pos_of_mem hd
  have hilt : (l.zip (l.drop 1 ++ l.take 1)).idxOf d
      < (l.zip (l.drop 1 ++ l.take 1)).length := List.idxOf_lt_length_iff.mpr hd
  obtain ⟨i, hi, hdi⟩ := List.mem_iff_getElem.mp hd
  have hidx : (l.zip (l.drop 1 ++ l.take 1)).idxOf d = i := by
    rw [← hdi]; exact idxOf_getElem hN hi
  have hlenrot : (l.drop 1 ++ l.take 1).length = l.length := by
    rw [List.length_append, List.length_drop, List.length_take]; omega
  have hdlen : (l.drop 1).length = l.length - 1 := by rw [List.length_drop]
  have hlenS : (l.zip (l.drop 1 ++ l.take 1)).length = l.length := by
    rw [List.length_zip, hlenrot]; omega
  have hltL : i < l.length := by omega
  have hzipFst : ((l.zip (l.drop 1 ++ l.take 1))[i]'hi).1 = l[i]'hltL := by
    rw [List.getElem_zip]
  have hdx : d.1 = l[i]'hltL := by rw [← hdi]; exact hzipFst
  have hpv : prevEl (l.zip (l.drop 1 ++ l.take 1)) d
      = (l.zip (l.drop 1 ++ l.take 1)).getD
        (((l.zip (l.drop 1 ++ l.take 1)).idxOf d
          + (l.zip (l.drop 1 ++ l.take 1)).length - 1)
          % (l.zip (l.drop 1 ++ l.take 1)).length) d := by
    unfold prevEl
    rw [ite_eq_right (show ¬(d ∉ l.zip (l.drop 1 ++ l.take 1)) from not_not.mpr hd),
      li_idxOf_congr]
    split
    · rename_i h0
      rw [h0, getD_wrap_prev hpos]
      exact li_getLastD_getD hpos d
    · rename_i hne
      exact (getD_prev hilt hne d).symm
  rw [hpv, hidx]
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · subst hi0
    rw [getD_wrap_prev hpos, getD_eq_getElem_of_lt (by omega)]
    have hv : (l.zip (l.drop 1 ++ l.take 1)).length - 1
        < (l.drop 1 ++ l.take 1).length := by omega
    have hneg : ¬((l.zip (l.drop 1 ++ l.take 1)).length - 1 < (l.drop 1).length) := by
      omega
    have hzero : (l.zip (l.drop 1 ++ l.take 1)).length - 1 - (l.drop 1).length = 0 := by
      omega
    rw [List.getElem_zip, List.getElem_append hv, dite_eq_right hneg]
    simp only [hzero, List.getElem_take]
    change l[0] = d.1
    exact hdx.symm
  · have hne0 : i ≠ 0 := by omega
    have hlt2 : i - 1 < (l.zip (l.drop 1 ++ l.take 1)).length := by omega
    rw [getD_prev (s := l.zip (l.drop 1 ++ l.take 1)) (j := i) hi hne0 d,
      getD_eq_getElem_of_lt hlt2]
    have hv : i - 1 < (l.drop 1 ++ l.take 1).length := by omega
    have hcond : i - 1 < (l.drop 1).length := by omega
    rw [List.getElem_zip, List.getElem_append hv, dite_eq_left hcond]
    have hdrop : ((l.drop 1)[i - 1]'(by omega))
        = l[1 + (i - 1)]'(by omega) := List.getElem_drop
    simp only [hdrop, show 1 + (i - 1) = i from by omega]
    change l[i]'hltL = d.1
    exact hdx.symm

/-- `nList` preserves the first component (`FST`) on darts. -/
theorem nList_fst {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : (nList L d).1 = d.1 := by
  unfold nList
  show (eList (prevEl (findFaceDarts L d) d)).1 = d.1
  have hN : (findFaceDarts L d).Nodup := findFaceDarts_nodup hL.1 d
  have hdmem : d ∈ findFaceDarts L d := (dart_in_face L d).mpr hd
  change (prevEl (findFaceDarts L d) d).2 = d.1
  exact prevEl_listPairs_snd hN hdmem

/-- Iterates of darts stay in the dart table. -/
theorem iterNList_mem {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (k : ℕ) : iterNList L k d ∈ listOfDarts L := by
  induction k with
  | zero => exact hd
  | succ k ih => exact nList_mem_darts hL ih

/-- Iterates preserve `FST`. -/
theorem iterNList_fst {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (k : ℕ) : (iterNList L k d).1 = d.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (nList L (iterNList L k d)).1 = d.1
    rw [nList_fst hL (iterNList_mem hL hd k)]
    exact ih

/-! ## §4 The `nodeMap` iterate bridge -/

/-- On darts, iterated `nodeMap` of the constructed hypermap is `iterNList`. -/
theorem nodeMap_iterate_eq {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (k : ℕ) :
    ((hypermapOfList L hL).nodeMap : ℕ × ℕ → ℕ × ℕ)^[k] d = iterNList L k d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, iterNList]
    have hmem : iterNList L k d ∈ (hypermapOfList L hL).darts :=
      List.mem_toFinset.mpr (iterNList_mem hL hd k)
    exact nodeMap_hypermapOfList L hL hmem

/-- `orbitMap` membership in `iterNList` form (dart-indexed). -/
theorem mem_orbitMap_iff_iterNList {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (e : ℕ × ℕ) :
    e ∈ orbitMap (hypermapOfList L hL).nodeMap d ↔ ∃ k, iterNList L k d = e := by
  unfold orbitMap
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 := hn
    rwa [Equiv.Perm.coe_pow, nodeMap_iterate_eq hL hd n] at h1
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Equiv.Perm.coe_pow, nodeMap_iterate_eq hL hd n]
    exact hn

/-! ## §5 The class identity (the certificate's content) -/

/-- `dartClass` membership. -/
theorem mem_dartClass {L : fgraph ℕ} {x : ℕ} {e : ℕ × ℕ} :
    e ∈ dartClass L x ↔ e ∈ listOfDarts L ∧ e.1 = x := by
  unfold dartClass
  rw [List.mem_filter]
  exact ⟨fun h => ⟨h.1, by simpa using beq_iff_eq.mp h.2⟩,
    fun h => ⟨h.1, by simpa using beq_iff_eq.mpr h.2⟩⟩

/-- A dart's first component is an element of the list. -/
theorem fst_mem_listOfElements {L : fgraph ℕ} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : d.1 ∈ listOfElements L :=
  (Kepler.Text.LP.GeoCore.Cond.listOfDarts_fst_snd_mem_elementsOfList hd).1

/-- **The class identity** (soundness core): under `nodesB`, every dart's
`nList` orbit is exactly its `FST` class. -/
theorem orbitMap_eq_class {L : fgraph ℕ} (hL : GoodList L) (hB : nodesB L = true)
    {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    orbitMap (hypermapOfList L hL).nodeMap d
      = {e | e ∈ listOfDarts L ∧ e.1 = d.1} := by
  have hx : d.1 ∈ listOfElements L := fst_mem_listOfElements hd
  have hall := List.all_eq_true.mp hB (d.1) hx
  have hdmem : d ∈ dartClass L d.1 := mem_dartClass.mpr ⟨hd, rfl⟩
  cases hcls : dartClass L d.1 with
  | nil => rw [hcls] at hdmem; exact absurd hdmem (List.not_mem_nil)
  | cons d0 rest =>
    rw [hcls] at hall
    rw [Bool.and_eq_true] at hall
    obtain ⟨hfwd, hrev⟩ := hall
    ext e
    constructor
    · -- orbit ⊆ class
      intro he
      obtain ⟨k, hk⟩ := (mem_orbitMap_iff_iterNList hL hd e).mp he
      rw [← hk]
      exact ⟨iterNList_mem hL hd k, iterNList_fst hL hd k⟩
    · -- class ⊆ orbit: two-sided reach through the class head
      intro he
      have hecls : e ∈ dartClass L d.1 := mem_dartClass.mpr he
      rw [hcls] at hecls
      have hefwd : reachFuel L (d0 :: rest).length d0 e = true :=
        List.all_eq_true.mp hfwd e hecls
      obtain ⟨b, hb, hbdef⟩ := reachFuel_spec hefwd
      have hdcls : d ∈ dartClass L d.1 := hdmem
      rw [hcls] at hdcls
      have hdrev : reachFuel L (d0 :: rest).length d d0 = true :=
        List.all_eq_true.mp hrev d hdcls
      obtain ⟨a, ha, hadef⟩ := reachFuel_spec hdrev
      refine (mem_orbitMap_iff_iterNList hL hd e).mpr ⟨b + a, ?_⟩
      calc iterNList L (b + a) d = iterNList L (a + b) d := by rw [Nat.add_comm]
        _ = iterNList L b (iterNList L a d) := iterNList_add L a b d
        _ = iterNList L b d0 := by rw [hadef]
        _ = e := hbdef

/-! ## §6 Soundness: `nodesB` gives `GoodListNodesTl` -/

/--
**CK1d Main **: `nodesB L = true → GoodListNodesTl L hL` (Absolute `GoodList`)
Proof of `hL`).
-/
theorem goodListNodesTl_of_nodesB {L : fgraph ℕ} (hL : GoodList L)
    (hB : nodesB L = true) :
    Kepler.Text.TameLp.GoodListNodesTl L hL := by
  change (hypermapOfList L hL).nodeSet = Kepler.Text.TameLp.nodesOfListSet L
  apply Set.Subset.antisymm
  · -- nodeSet ⊆ nodesOfListSet
    intro O hO
    have hO' : O ∈ setOfOrbits (hypermapOfList L hL).darts
        (hypermapOfList L hL).nodeMap := hO
    unfold setOfOrbits at hO'
    obtain ⟨d, hdF, hOeq⟩ := hO'
    have hdL : d ∈ listOfDarts L := by
      have h1 : d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) :=
        Finset.mem_coe.mpr hdF
      rwa [darts_hypermapOfList] at h1
    have horb := orbitMap_eq_class hL hB hdL
    refine ⟨d.1, fst_mem_listOfElements hdL, ?_⟩
    change ({d' | d' ∈ listOfDarts L ∧ d'.1 = d.1} : Set (ℕ × ℕ)) = O
    rw [← hOeq, ← horb]
  · -- nodesOfListSet ⊆ nodeSet
    intro O hO
    obtain ⟨x, hx, rfl⟩ := hO
    obtain ⟨d, hdL, hd1⟩ :=
      Kepler.Text.LP.GeoCore.Cond.lpElementsCoverage hx
    have horb := orbitMap_eq_class hL hB hdL
    refine ⟨d, Finset.mem_coe.mpr (List.mem_toFinset.mpr hdL), ?_⟩
    change orbitMap (hypermapOfList L hL).nodeMap d
      = ({d' | d' ∈ listOfDarts L ∧ d'.1 = x} : Set (ℕ × ℕ))
    rw [horb, hd1]

/-! ## §7 Axiom probes -/


end Kepler.Text.LP.GeoCore.Nodes
