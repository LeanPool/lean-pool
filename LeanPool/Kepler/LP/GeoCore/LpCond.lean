/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpCond, LpIsoBridge
module

public import LeanPool.Kepler.Graphs.GoodList.GoodListDefs
public import LeanPool.Kepler.LP.LPRecipeG5Bridge
public import LeanPool.Kepler.Text.Capstone
public import LeanPool.Kepler.Text.Local.Scs.MainEstimate
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly

/-! ### Section: `LpCond` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.Cond

open Kepler.Geom
open Kepler.Text.Fan
open Kepler.Text.TameLp
open Classical

-- 15 new entries (lpElementsCoverage /)
-- lpBijOnNodeOfIso et al., see comments in the LpCondLayer paragraph: hbijNode(=HOL)
-- *Fan_list_nodes_iso_BIJ,list_hypermap_iso-compiled.hl:777-787)
-- No hypothetical host lpCondAssembly_nf /iso_of_lpCondAssembly_nf
-- LpCondLayer tail, original hypothetical homeware is retained (downstream should be consumed _nf
-- version).

/-! ## Part 1: Pointwise Surrounded Implies All-Dart Surrounded -/

/--
Flyspeck references: `surroundedNode`, `FullySurrounded`.
Flyspeck references: `V`, `dartOfFan_fst_mem`, `⋃₀ E ⊆ V`.
belongs) and is given to `azimDart < π` by the nature of this point.
(HOL `CONTRAVENING_IMP_FULLY_SURROUNDED`'S CORE STEP.)
-/
theorem fullySurrounded_of_surroundedNode {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hsurr : ∀ v ∈ V, surroundedNode V E v) :
    FullySurrounded V E := fun d hd =>
  hsurr d.1 (dartOfFan_fst_mem hfan hd) d hd rfl

/-! ## Part 2: Direct Port of `contravening_lp_fan` -/

/--
HOL `contravening_lp_fan`(`lp_ineqs_proofs-compiled.hl:385-400`):
Inverse configuration gives a LP fan. Five combinations: FAN (`CONTRAVENING_FAN`, by ContraFan)
CKQOWSA chain / fully_surrunded (`CONTRAVENING_IMP_FULLY_SURROUNDED`)/
2.52 Distance (`IN_ESTD` fallback)/ballAnnuus / Packing.
-/
theorem contraveningLpFan (V : Set V3) (hc : Contravening V) : LpFan V (ESTD V) := by
  have hne : V ≠ ∅ := by
    have hcard : V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := hc.2.2.2.2.1
    rintro rfl
    simp at hcard
  have hfan : FAN 0 V (ESTD V) := ContraFan.contraveningFanTl V hc.1 hc.2.1 hne
  refine ⟨hfan, fullySurrounded_of_surroundedNode hfan hc.2.2.2.2.2.1, ?_, hc.2.1, hc.1⟩
  intro v w hv hw hvw hnotE
  by_contra hcon
  push Not at hcon
  have hmem : {v, w} ∈ ESTD V :=
    ContraFan.mem_ESTD.mpr ⟨v, w, rfl, hv, hw, hvw,
      by linarith [ContraFan.two_h0, hcon]⟩
  exact hnotE hmem

/-! ## Part 3: `lp_cond_lemma` Assembly Layer (LP W6-B, Part 2)

The HOL original (`lp_ineqs_proofs-compiled.hl:186-327`) assembles
`∃ g h, lp_cond (L, g, h) (V, E)` from `lp_fan`, `good_list`, `good_list_nodes`, and
`hyp_iso f (hypermap_of_fan, hypermap_of_list)`. Its upstream deep lemmas
`fan_list_nodes_iso_BIJ` (node bijection) and `hyp_iso_eq_fan_list_iso` (node-pair
decomposition of the dart isomorphism) rely on the `σ`-orbit covering argument; here those
two steps are factored out as named hypotheses (`hbijNode` / `hdecomp`), while the rest is
closed in place (`res_inv` inverse construction, `BIJ_pair` transport, isomorphism inversion,
junk-0 semantics, and membership iff). Once the deep lemmas are plugged in, this yields the
full port of `lp_cond_lemma`. -/

open Kepler.Assembly (listPairs listOfDarts GoodList)
open Kepler.Graphs (fgraph)

section LpCondLayer

variable {V : Set V3} {E : Set (Set V3)}

/--
Flyspeck references: `FullySurrounded`.
`setOfEdge ≠ ∅`; HOL `fully_surrounded_is_non_isolated_fan` core step:
Flyspeck references: `DART_EXISTS_TL`.
-/
theorem lpFan_setOfEdge_ne (hlpfan : LpFan V E) {v : V3} (hv : v ∈ V) :
    setOfEdge v V E ≠ ∅ := by
  intro hempty
  obtain ⟨w, hw⟩ := DART_EXISTS_TL hlpfan.1 v hv
  rcases (Set.mem_union _ _ _).mp hw with hiso | h1
  · -- Isolated dart(v,w)=(v,v): AzimDart = 2 gills and FurlySurrunded
    --  High-level conflicts
    have hvw : v = w := hiso.1
    subst hvw
    have hlt : azimDart V E (v, v) < Real.pi := hlpfan.2.1 (v, v) hw
    have h2pi : azimDart V E (v, v) = 2 * Real.pi := by simp [azimDart]
    have hpp : (0 : Real) < Real.pi := Real.pi_pos
    linarith
  · have hw_soe : w ∈ setOfEdge v V E :=
      (properties_of_setOfEdge_fan 0 V E v w hlpfan.1).mp h1
    rw [hempty] at hw_soe
    exact hw_soe

/--
LpFan below `dartOfFan = dart1OfFan` (no isolated points; HOL)
The LpFan shape for `fully_surrounded_dart_of_fan_eq` - HOL
`fully_surrounded` presupposes that the isolated branch here is excluded by `lpFan_setOfEdge_ne`).
-/
theorem lpFan_dartOfFan_eq (hlpfan : LpFan V E) : dartOfFan V E = dart1OfFan V E := by
  rw [dartOfFan, Set.union_eq_right]
  rintro d ⟨-, hv, hsoe⟩
  exact absurd hsoe (lpFan_setOfEdge_ne hlpfan hv)

/--
Both darts of `dart1OfFan` are `V`
(HOL `PAIR_IN_DART_OF_FAN`'s dart1 converted by `FAN_in_setOfEdge`).
-/
theorem dart1OfFan_fst_snd_mem (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V :=
  let h := FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd
  ⟨h.1, h.2.1⟩

/--
dart projector on side of list: both darts in `listOfDarts L`
`elementsOfList L` (HOL `components_hypermap_of_list`'s dart co-op)
`FST` / `SND` Part; `list_pairs = zip (drop 1 ++ take 1)` Expand + flatten/
eraseDups belong to)
-/
theorem listOfDarts_fst_snd_mem_elementsOfList {L : fgraph ℕ} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : d.1 ∈ elementsOfList L ∧ d.2 ∈ elementsOfList L := by
  have memEl : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → l ∈ L → x ∈ elementsOfList L :=
    fun {_ l} hx hl => List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨l, hl, hx⟩)
  obtain ⟨lp, hlp, hdl⟩ := List.mem_flatten.mp hd
  obtain ⟨l0, hl0, hEq⟩ := List.mem_map.mp hlp
  rw [← hEq] at hdl
  have hz : (d.1, d.2) ∈ l0.zip (l0.drop 1 ++ l0.take 1) := hdl
  obtain ⟨h1, h2⟩ := List.of_mem_zip hz
  refine ⟨memEl h1 hl0, memEl ?_ hl0⟩
  rcases List.mem_append.mp h2 with ha | hb
  · exact List.mem_of_mem_drop ha
  · exact List.mem_of_mem_take hb

/--
Double-shot reverse tectonics (Lean converted from HOL `res_inv`/ `bij_res_inv` packages):
Flyspeck references: `BijOn h' V S`, `h x = if x ∈ S then h'  inverse image else 0`.
Flyspeck references: `h ∘ h' = id`.
This is the HOL `lp_cond_lemma` script: 216-247 witss.
-/
theorem exists_nodeInverse {L : fgraph ℕ} {h' : V3 → ℕ}
    (hbij : Set.BijOn h' V (elementsOfList L)) :
    ∃ h : ℕ → V3,
      (∀ x ∈ elementsOfList L, h x ∈ V ∧ h' (h x) = x) ∧
      (∀ v ∈ V, h (h' v) = v) ∧
      Set.BijOn h (elementsOfList L) V ∧
      (∀ x, x ∉ elementsOfList L → h x = 0) := by
  have hex : ∀ x : ℕ, x ∈ elementsOfList L → ∃ v : V3, v ∈ V ∧ h' v = x :=
    fun x hx => hbij.surjOn hx
  choose! h hmem heq using hex
  refine ⟨fun x => if hx : x ∈ elementsOfList L then h x else 0, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hH : (fun x => if hx : x ∈ elementsOfList L then h x else 0) x = h x :=
      dite_eq_left hx
    rw [hH]
    exact ⟨hmem x hx, heq x hx⟩
  · intro v hv
    have hm : h' v ∈ elementsOfList L := hbij.mapsTo hv
    have hH : (fun x => if hx : x ∈ elementsOfList L then h x else 0) (h' v) =
        h (h' v) := dite_eq_left hm
    rw [hH]
    exact hbij.injOn (hmem (h' v) hm) hv (heq (h' v) hm)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hH : (fun x => if hx : x ∈ elementsOfList L then h x else 0) x = h x :=
        dite_eq_left hx
      rw [hH]
      exact hmem x hx
    · intro x hx y hy hEq
      have e1 : h x = h y := by
        have q1 : (fun x => if hx : x ∈ elementsOfList L then h x else 0) x = h x :=
          dite_eq_left hx
        have q2 : (fun x => if hx : x ∈ elementsOfList L then h x else 0) y = h y :=
          dite_eq_left hy
        rw [q1, q2] at hEq
        exact hEq
      have e2 : h' (h x) = h' (h y) := congrArg h' e1
      rw [heq x hx, heq y hy] at e2
      exact e2
    · intro y hy
      have hm : h' y ∈ elementsOfList L := hbij.mapsTo hy
      have hH : (fun x => if hx : x ∈ elementsOfList L then h x else 0) (h' y) =
          h (h' y) := dite_eq_left hm
      exact ⟨h' y, hm, hH.trans (hbij.injOn (hmem (h' y) hm) hy (heq (h' y) hm))⟩
  · intro x hx
    exact dite_eq_right hx

/-! ### Node Cardinality Chain (HOL `fan_list_nodes_iso_BIJ`,
`list_hypermap_iso-compiled.hl:777-787`)

HOL proof structure (`finite_surj_eq_bij`): surjectivity (`fan_list_nodes_iso_surj` :719),
finiteness on both sides (`fan_imp_finite_set` :42 / `FINITE_SET_OF_LIST`), and the
cardinality chain `CARD V = number_of_nodes(hypermap_of_fan) = number_of_nodes(hypermap_of_list)
= sizel(list_of_elements) = CARD(elements_of_list)` (`fan_number_of_nodes` :59 via
`NODE_SET_AS_IMAGE`; `iso_number_of_nodes`; `good_list_nodes_condition`;
`card_set_of_list_uniq` + `uniq_list_of_elements`).

Lean structural correspondence: both surjectivity branches consume only
`FST (f d) = h' (FST d)` from `hyp_iso_eq_fan_list_iso` (the `hdecomp` hypothesis, with
no direct `σ`-orbit content); the fan cardinality uses `nFanPair` preserving `FST` together
with injectivity of `nFanPair_iterate` (`Fan.lean:1045`, mirroring `NODE_SET_AS_IMAGE`); the
isomorphism step transports images via `nodeMap` commutation (mirroring `iso_number_of_nodes`);
and the list cardinality uses `hnodes` (the `nodeSet` equality form of HOL `good_list_nodes`)
plus covering injectivity. -/

/--
Flyspeck references: `elementsOfList L`.
dart's first mass. Witness takes the circle zip, second table, `l₀.drop 1 ++ l₀.take 1`, item i
(`List.getElem_zip` Step Forward), no singleton/end element branch.
-/
theorem lpElementsCoverage {L : fgraph ℕ} {x : ℕ} (hx : x ∈ elementsOfList L) :
    ∃ d ∈ listOfDarts L, d.1 = x := by
  obtain ⟨l0, hl0, hx0⟩ := List.mem_flatten.mp (List.mem_eraseDups.mp hx)
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx0
  have hn : 0 < l0.length := by omega
  have hlenA : (l0.drop 1 ++ l0.take 1).length = l0.length := by
    rw [List.length_append, List.length_drop, List.length_take]
    omega
  have hiA : i < (l0.drop 1 ++ l0.take 1).length := by omega
  have hiZ : i < (l0.zip (l0.drop 1 ++ l0.take 1)).length := by
    rw [List.length_zip, hlenA]
    omega
  have hz : (l0.zip (l0.drop 1 ++ l0.take 1))[i]'hiZ =
      (x, (l0.drop 1 ++ l0.take 1)[i]'hiA) := by
    rw [List.getElem_zip, hxi]
  have hmemz : (x, (l0.drop 1 ++ l0.take 1)[i]'hiA) ∈
      l0.zip (l0.drop 1 ++ l0.take 1) := by
    rw [← hz]
    exact List.getElem_mem hiZ
  refine ⟨(x, (l0.drop 1 ++ l0.take 1)[i]'hiA), ?_, rfl⟩
  exact List.mem_flatten.mpr ⟨l0.zip (l0.drop 1 ++ l0.take 1),
    List.mem_map.mpr ⟨l0, hl0, rfl⟩, hmemz⟩

/--
`hypermapOfList` 's dart collection coe <unk>`listOfDarts` member (`darts_hypermapOfList`)
The extension.
-/
private theorem lpMemDartsList {L : fgraph ℕ} {hL : GoodList L} {d : ℕ × ℕ}
    (hd : d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ))) : d ∈ listOfDarts L := by
  rwa [darts_hypermapOfList] at hd

/--
Flyspeck references: `listOfDarts`, `hypermapOfList`.
-/
private theorem lpCoeMemDartsList {L : fgraph ℕ} {hL : GoodList L} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := by
  rw [darts_hypermapOfList]
  exact hd

/--
Orbital painting of the node member (`Hypermap.node` = Iff bridge as defined by `orbitMap nodeMap`;
`(p ^ n)` <unk>`p^[n]` BY `Equiv.Perm.coe_pow`).
-/
private theorem lpMemNodeIff {α : Type*} [DecidableEq α] (H : Hypermap α) {x y : α} :
    y ∈ H.node x ↔ ∃ n : ℕ, (H.nodeMap : α ≃ α)^[n] x = y := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← Equiv.Perm.coe_pow]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Equiv.Perm.coe_pow]
    exact hn

/--
Flyspeck references: `dart1OfFan`.
(HOL `fst_n_list_ext_power` side mirror; `nodeMapTl_apply`+)
`nFanPair_iterate`).
-/
private theorem lpNodeMapIterate {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    (hypermapOfFanTl V E hfan).nodeMap^[n] d ∈ dart1OfFan V E ∧
      ((hypermapOfFanTl V E hfan).nodeMap^[n] d).1 = d.1 := by
  induction n with
  | zero => exact ⟨hd, rfl⟩
  | succ n ih =>
    obtain ⟨hmem, hfst⟩ := ih
    have hstep : (hypermapOfFanTl V E hfan).nodeMap^[n + 1] d =
        nFanPair 0 V E ((hypermapOfFanTl V E hfan).nodeMap^[n] d) := by
      rw [Function.iterate_succ_apply', nodeMapTl_apply hmem]
    refine ⟨?_, ?_⟩
    · rw [hstep]
      exact nFanPair_mem_dart1 hfan hmem
    · rw [hstep]
      simp [nFanPair, hfst]

/--
iso's nodeMap anecdotal exchange (`hisoComm` anecdotalization; HOL `iso_components` mirror).
-/
private theorem lpNodeIterComm {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {f : V3 × V3 → ℕ × ℕ}
    (hfan : FAN 0 V E)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hfan).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hfan).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hfan).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hfan).faceMap d))
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    (hypermapOfList L hL).nodeMap^[n] (f d) =
      f ((hypermapOfFanTl V E hfan).nodeMap^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem : (hypermapOfFanTl V E hfan).nodeMap^[n] d ∈ dart1OfFan V E :=
      (lpNodeMapIterate hfan hd n).1
    simp only [Function.iterate_succ_apply']
    rw [ih, (hisoComm _ (mem_dartsTl hmem)).2.1]

/--
Orbital transport: `f` delivers fan node orbit to list node orbit
(HOL `iso_components`'S NOde to get mirror image).
-/
private theorem lpOrbitTransport {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {f : V3 × V3 → ℕ × ℕ}
    (hfan : FAN 0 V E)
    (_hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hfan).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hfan).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hfan).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hfan).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hfan).faceMap d))
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    f '' ((hypermapOfFanTl V E hfan).node d) =
      (hypermapOfList L hL).node (f d) := by
  ext y
  constructor
  · rintro ⟨z, hz, hfz⟩
    obtain ⟨n, hn⟩ := (lpMemNodeIff _).mp hz
    have hy' : (hypermapOfList L hL).nodeMap^[n] (f d) = y := by
      rw [lpNodeIterComm hfan hisoComm hd n, ← hfz, hn]
    exact (lpMemNodeIff _).mpr ⟨n, hy'⟩
  · intro hy
    obtain ⟨n, hn⟩ := (lpMemNodeIff _).mp hy
    have hmemO : (hypermapOfFanTl V E hfan).nodeMap^[n] d ∈
        (hypermapOfFanTl V E hfan).node d := (lpMemNodeIff _).mpr ⟨n, rfl⟩
    refine ⟨_, hmemO, ?_⟩
    rw [← lpNodeIterComm hfan hisoComm hd n]
    exact hn

/--
fan side base: `V.ncard ≤ nodeSet(hypermapOfFanTl).ncard`
(HOL `fan_number_of_nodes` / `NODE_SET_AS_IMAGE` mirror; Injecting `v ↦ node(v, w_v)`
Flyspeck references: `lpNodeMapIterate`.
-/
private theorem lpFanNodeCardLe {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E) :
    V.ncard ≤ (hypermapOfFanTl V E hlpfan.1).nodeSet.ncard := by
  have hex : ∀ v : V3, ∃ w : V3, v ∈ V → {v, w} ∈ E := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr (lpFan_setOfEdge_ne hlpfan hv)
      exact ⟨w, fun _ => hw.1⟩
    · exact ⟨v, fun hv' => absurd hv' hv⟩
  choose w hw using hex
  have hd1 : ∀ v ∈ V, (v, w v) ∈ dart1OfFan V E := fun v hv => by
    simp only [dart1OfFan, Set.mem_ofPred_eq]
    exact hw v hv
  have hg : ∀ v ∈ V, (hypermapOfFanTl V E hlpfan.1).node (v, w v) ∈
      (hypermapOfFanTl V E hlpfan.1).nodeSet := by
    intro v hv
    exact Set.mem_ofPred.mpr ⟨(v, w v), mem_dartsTl (hd1 v hv), rfl⟩
  refine Set.ncard_le_ncard_of_injOn
    (fun v : V3 => (hypermapOfFanTl V E hlpfan.1).node (v, w v)) hg ?_ ?_
  · intro a ha b hb hEq
    have hEq' : (hypermapOfFanTl V E hlpfan.1).node (a, w a) =
        (hypermapOfFanTl V E hlpfan.1).node (b, w b) := hEq
    have hmem' : (b, w b) ∈ (hypermapOfFanTl V E hlpfan.1).node (a, w a) := by
      rw [hEq']
      exact Hypermap.mem_node_self _ _
    obtain ⟨n, hn⟩ := (lpMemNodeIff _).mp hmem'
    have hit := lpNodeMapIterate hlpfan.1 (hd1 a ha) n
    rw [hn] at hit
    have hba : b = a := by simpa using hit.2
    exact hba.symm
  · exact Kepler.Text.setOfOrbits_finite (hypermapOfFanTl V E hlpfan.1).darts
      (hypermapOfFanTl V E hlpfan.1).nodeMap

/--
iso side base: `nodeSet(fan).ncard ≤ nodeSet(list).ncard`
(HOL `iso_number_of_nodes` Mirror; `f '' O` Transport + `hisoDart.injOn`).
-/
private theorem lpIsoNodeCardLe {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E)
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    (hypermapOfFanTl V E hlpfan.1).nodeSet.ncard ≤
      (hypermapOfList L hL).nodeSet.ncard := by
  have hfan : FAN 0 V E := hlpfan.1
  have hmaps : ∀ O ∈ (hypermapOfFanTl V E hfan).nodeSet,
      f '' O ∈ (hypermapOfList L hL).nodeSet := by
    intro O hO
    obtain ⟨d, hd, rfl⟩ := Set.mem_ofPred.mp hO
    show f '' (hypermapOfFanTl V E hfan).node d ∈ (hypermapOfList L hL).nodeSet
    rw [lpOrbitTransport hfan hisoDart hisoComm (dartsTl_mem hd)]
    exact Set.mem_ofPred.mpr ⟨f d,
      Finset.mem_coe.mpr (hisoDart.mapsTo (Finset.mem_coe.mpr hd)), rfl⟩
  refine Set.ncard_le_ncard_of_injOn (fun O : Set (V3 × V3) => f '' O) hmaps ?_ ?_
  · intro O hO O' hO' hEq
    obtain ⟨d, hd, rfl⟩ := Set.mem_ofPred.mp hO
    obtain ⟨e, he, rfl⟩ := Set.mem_ofPred.mp hO'
    have hEq' : f '' (hypermapOfFanTl V E hfan).node d =
        f '' (hypermapOfFanTl V E hfan).node e := hEq
    have hfd : f d ∈ f '' (hypermapOfFanTl V E hfan).node e := by
      rw [← hEq']
      exact ⟨d, Hypermap.mem_node_self _ _, rfl⟩
    obtain ⟨z, hz, hfz⟩ := hfd
    obtain ⟨n, hn⟩ := (lpMemNodeIff _).mp hz
    have hz2 : z ∈ dart1OfFan V E := by
      rw [← hn]
      exact (lpNodeMapIterate hfan (dartsTl_mem he) n).1
    have hzCoe : z ∈ (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := by
      rw [dartsTl_coe]
      exact hz2
    have hdCoe : d ∈ (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) :=
      Finset.mem_coe.mpr hd
    have hz_eq : z = d := hisoDart.injOn hzCoe hdCoe hfz
    have hd_in : d ∈ (hypermapOfFanTl V E hfan).node e := by
      rw [← hz_eq]
      exact hz
    exact (Hypermap.node_eq_of_mem _ hd_in).symm
  · exact Kepler.Text.setOfOrbits_finite (hypermapOfList L hL).darts
      (hypermapOfList L hL).nodeMap

/--
list side base: `nodeSet(hypermapOfList).ncard = elementsOfList.ncard`
(HOL `good_list_nodes_condition` + `card_set_of_list_uniq`/
The image of `uniq_list_of_elements`; nodeSet = nodesofListSet by `hnodes`
Node(x) monoradio properties for x are carried by the overlay.
-/
private theorem lpNodeListCardEq {L : fgraph ℕ} {hL : GoodList L}
    (hnodes : GoodListNodesTl L hL) :
    (hypermapOfList L hL).nodeSet.ncard = (elementsOfList L).ncard := by
  have hF : nodesOfListSet L =
      (fun x : ℕ => {d : ℕ × ℕ | d ∈ listOfDarts L ∧ d.1 = x}) '' elementsOfList L :=
    rfl
  have hfin : (elementsOfList L).Finite :=
    Set.Finite.subset (Finset.finite_toSet (listOfElements L).toFinset)
      (fun x hx => List.mem_toFinset.mpr hx)
  have hInj : Set.InjOn (fun x : ℕ => {d : ℕ × ℕ | d ∈ listOfDarts L ∧ d.1 = x})
      (elementsOfList L) := by
    intro x hx y hy hEq
    obtain ⟨d, hd, hd1⟩ := lpElementsCoverage hx
    have hmemx : d ∈ (fun x : ℕ => {d : ℕ × ℕ | d ∈ listOfDarts L ∧ d.1 = x}) x :=
      ⟨hd, hd1⟩
    rw [hEq] at hmemx
    exact hd1.symm.trans hmemx.2
  rw [hnodes, hF, Set.InjOn.ncard_image hInj]

/--
MapsTo: `h'` Send V into `elementsOfList` (HOL `fan_list_nodes_iso_surj`)
First set;`FST(f(v,w)) = h' v` carried by `hdecomp`)
-/
private theorem lpNodeMapsTo {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E)
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2)) {v : V3} (hv : v ∈ V) :
    h' v ∈ elementsOfList L := by
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr (lpFan_setOfEdge_ne hlpfan hv)
  have hd : (v, w) ∈ dart1OfFan V E := Set.mem_ofPred.mpr hw.1
  have hfd : f (v, w) ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) :=
    hisoDart.mapsTo (Finset.mem_coe.mpr (mem_dartsTl hd))
  have hproj := listOfDarts_fst_snd_mem_elementsOfList (lpMemDartsList hfd)
  have hfst : (f (v, w)).1 = h' v := by rw [hdecomp (v, w) hd]
  rw [← hfst]
  exact hproj.1

/--
SurjOn: Each element is a similar to `v ∈ V` (HOL `fan_list_nodes_iso_surj`)
Second: Overwrite + `hisoDart.surjOn` reverse dart + `hdecomp`).
-/
private theorem lpNodeSurjOn {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E)
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2)) :
    Set.SurjOn h' V (elementsOfList L) := by
  intro x hx
  obtain ⟨d, hd, hd1⟩ := lpElementsCoverage hx
  obtain ⟨e, hemem, hfe⟩ := hisoDart.surjOn (lpCoeMemDartsList hd)
  have he1 : e ∈ dart1OfFan V E := dartsTl_mem hemem
  have hfst : (f e).1 = h' e.1 := by rw [hdecomp e he1]
  have hfex : (f e).1 = x := by rw [hfe, hd1]
  exact ⟨e.1, (dart1OfFan_fst_snd_mem hlpfan.1 he1).1, hfst.symm.trans hfex⟩

/--
`fan_list_nodes_iso_BIJ` (list_hypermap_iso-compiled.hl:777-787) configuration:
`hbijNode : Set.BijOn h' V (elementsOfList L)`'s real. Base numeric chain
`V ≤ nodeSet(fan) ≤ nodeSet(list) = elementsOfList` (Pentice 5-7)+surjOn+
The dove cage (`Set.ncard_sdiff_singleton_lt_of_mem`) is given injOn.
-/
theorem lpBijOnNodeOfIso {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E) (hnodes : GoodListNodesTl L hL)
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2))
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    Set.BijOn h' V (elementsOfList L) := by
  have hmaps : Set.MapsTo h' V (elementsOfList L) := fun v hv =>
    lpNodeMapsTo hlpfan hisoDart hdecomp hv
  have hsurj : Set.SurjOn h' V (elementsOfList L) := lpNodeSurjOn hlpfan hisoDart hdecomp
  have hfinV : V.Finite := hlpfan.1.2.2.1.1
  have hfinL : (elementsOfList L).Finite :=
    Set.Finite.subset (Finset.finite_toSet (listOfElements L).toFinset)
      (fun x hx => List.mem_toFinset.mpr hx)
  have hchain : V.ncard ≤ (elementsOfList L).ncard :=
    le_trans (le_trans (lpFanNodeCardLe hlpfan) (lpIsoNodeCardLe hlpfan hisoDart hisoComm))
      (lpNodeListCardEq hnodes).le
  refine ⟨hmaps, ?_, hsurj⟩
  intro a ha b hb hab
  by_contra hne
  have hsub : elementsOfList L ⊆ h' '' (V \ {a}) := by
    intro z hz
    obtain ⟨v, hv, hvz⟩ := hsurj hz
    by_cases hva : v = a
    · subst hva
      exact ⟨b, ⟨hb, Ne.symm hne⟩, hab.symm.trans hvz⟩
    · exact ⟨v, ⟨hv, hva⟩, hvz⟩
  have hfinVd : (V \ {a}).Finite := Set.Finite.subset hfinV Set.sdiff_subset
  have h1 : (elementsOfList L).ncard ≤ (h' '' (V \ {a})).ncard :=
    Set.ncard_le_ncard hsub (hfinVd.image _)
  have h2 : (h' '' (V \ {a})).ncard ≤ (V \ {a}).ncard := Set.ncard_image_le hfinVd
  have h3 : (V \ {a}).ncard < V.ncard := Set.ncard_sdiff_singleton_lt_of_mem ha hfinV
  exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le h3 hchain) h1) h2)

/--
Hol `lp_cond_lemma` (`lp_ineqs_proofs-compiled.hl:186-327`) assembly.
Conclusion = `lp_cond (L, g, h) (V, E)` 7-Corped Lean Direct Book Expand (`LpCond` definition not
included)
Lean, press def freeze red line for visible combination statements; `hyp_iso` both directions with
`Set.BijOn`+
Three Maps for Straight Books; Last Three Collapse Endnote `X. h x = if x IN Elements_of_list L
Then res_inv... etse vec 0` nature). Two famous hypotheses, HOL Deep, have not yet been
transplanted:
- `hbijNode` = `fan_list_nodes_iso_BIJ`(list_hypermap_iso-compiled.hl:777;
Dependence on `hyp_iso_eq_fan_list_iso` (:676) + Node Count Chain `iso_number_of_nodes`/
  `NODE_SET_AS_IMAGE`);
- `hdecomp` = `hyp_iso_eq_fan_list_iso` 's dart-type conclusion (the same reasoning; its probative
requirements)
`NODE_HYPERMAP_OF_FAN_ALT` + `fst_n_list_ext_power`,
The sigmaFan orbital unit on the Lean side is not ported.
The remaining steps compare article by article with the HOL script: 193-327: `res_inv` Inverted
Construct (`exists_nodeInverse`),
`BIJ_pair` TRANSPORT, SO INSTRUCTION (reconstructed from `hdecomp` + premise Bijon)
`x IN elements_of_list L <=> h x IN V` (junk 0 <unk> V via `V ⊆ ballAnnulus`).
-/
theorem lpCondAssembly {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ} {hL : GoodList L}
    {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E) (hgood : GoodList L) (hnodes : GoodListNodesTl L hL)
    (hbijNode : Set.BijOn h' V (elementsOfList L))
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2))
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    ∃ g : ℕ × ℕ → V3 × V3, ∃ h : ℕ → V3,
      LpFan V E ∧ GoodList L ∧ GoodListNodesTl L hL ∧
      Set.BijOn g ↑(hypermapOfList L hL).darts
        ↑(hypermapOfFanTl V E hlpfan.1).darts ∧
      (∀ d ∈ (hypermapOfList L hL).darts,
          (hypermapOfFanTl V E hlpfan.1).edgeMap (g d) =
            g ((hypermapOfList L hL).edgeMap d) ∧
          (hypermapOfFanTl V E hlpfan.1).nodeMap (g d) =
            g ((hypermapOfList L hL).nodeMap d) ∧
          (hypermapOfFanTl V E hlpfan.1).faceMap (g d) =
            g ((hypermapOfList L hL).faceMap d)) ∧
      Set.BijOn h (elementsOfList L) V ∧
      (∀ d : ℕ × ℕ, g d = (h d.1, h d.2)) ∧
      (∀ x, x ∈ elementsOfList L ↔ h x ∈ V) ∧
      (∀ x ∈ elementsOfList L, h' (h x) = x) ∧
      (∀ v ∈ V, h (h' v) = v) ∧
      (∀ x, x ∉ elementsOfList L → h x = 0) := by
  obtain ⟨h, hmemS, hinvS, hbijH, hzero⟩ := exists_nodeInverse hbijNode
  -- It's not in V (`V ⊆ ballAnnulus`, BallAnnuus is a closed ball to open the ball)
  have h0not : (0 : V3) ∉ ballAnnulus := by
    intro h0
    have hball : (0 : V3) ∈ Metric.ball (0 : V3) 2 := Metric.mem_ball_self (by norm_num)
    exact h0.2 hball
  have h0V : ∀ v ∈ V, v ≠ (0 : V3) := by
    intro v hv hv0
    have hvz : (0 : V3) ∈ V := by rw [← hv0]; exact hv
    exact h0not (hlpfan.2.2.2.1 hvz)
  -- Original Witness paragraphs (HOL : 214-215); g : = pair-lift h, and its dart1 constant equation
  have gfe : ∀ e ∈ dart1OfFan V E, (fun d : ℕ × ℕ => (h d.1, h d.2)) (f e) = e := by
    intro e he
    have hV := dart1OfFan_fst_snd_mem hlpfan.1 he
    have hd := hdecomp e he
    have h1 : (f e).1 = h' e.1 := by rw [hd]
    have h2 : (f e).2 = h' e.2 := by rw [hd]
    show (h (f e).1, h (f e).2) = e
    rw [h1, h2, hinvS e.1 hV.1, hinvS e.2 hV.2]
  -- Coe-darts <unk>listOfDarts belong
  have hdartL_mem : ∀ ⦃d : ℕ × ℕ⦄,
      d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) → d ∈ listOfDarts L := by
    intro d hd
    have h0 : d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := hd
    rwa [darts_hypermapOfList] at h0
  -- On the other hand, the hyp_iso_inv + bij_ext route, which is used to describe the hyp_iso_inv +
  -- bij_ext.
  -- Rebuild here with hdecomp + premise Bijon)
  have hbijG : Set.BijOn (fun d : ℕ × ℕ => (h d.1, h d.2))
      (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ))
      (↑(hypermapOfFanTl V E hlpfan.1).darts : Set (V3 × V3)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨e, hemem, hfe⟩ := hisoDart.surjOn hd
      have he1 : e ∈ dart1OfFan V E := dartsTl_mem hemem
      have hgd : (fun d : ℕ × ℕ => (h d.1, h d.2)) d =
          (fun d : ℕ × ℕ => (h d.1, h d.2)) (f e) := by rw [hfe]
      rw [hgd, gfe e he1]
      exact Finset.mem_coe.mpr (mem_dartsTl he1)
    · intro a ha b hb hEq
      have hPa := listOfDarts_fst_snd_mem_elementsOfList (hdartL_mem ha)
      have hPb := listOfDarts_fst_snd_mem_elementsOfList (hdartL_mem hb)
      have e1 : h a.1 = h b.1 := congrArg Prod.fst hEq
      have e2 : h a.2 = h b.2 := congrArg Prod.snd hEq
      have k1 : a.1 = b.1 := hbijH.injOn hPa.1 hPb.1 e1
      have k2 : a.2 = b.2 := hbijH.injOn hPa.2 hPb.2 e2
      have eta : a = (a.1, a.2) := rfl
      rw [eta, k1, k2]
    · intro e he
      have he1 : e ∈ dart1OfFan V E := dartsTl_mem he
      exact ⟨f e, hisoDart.mapsTo he, gfe e he1⟩
  -- Episode for exchange of directions (HOL :270-276:g is a point-by-point reversal of f, moved by
  -- hyp_iso_inv)
  have hcommG : ∀ d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)),
      (hypermapOfFanTl V E hlpfan.1).edgeMap ((fun d : ℕ × ℕ => (h d.1, h d.2)) d) =
        (fun d : ℕ × ℕ => (h d.1, h d.2)) ((hypermapOfList L hL).edgeMap d) ∧
      (hypermapOfFanTl V E hlpfan.1).nodeMap ((fun d : ℕ × ℕ => (h d.1, h d.2)) d) =
        (fun d : ℕ × ℕ => (h d.1, h d.2)) ((hypermapOfList L hL).nodeMap d) ∧
      (hypermapOfFanTl V E hlpfan.1).faceMap ((fun d : ℕ × ℕ => (h d.1, h d.2)) d) =
        (fun d : ℕ × ℕ => (h d.1, h d.2)) ((hypermapOfList L hL).faceMap d) := by
    intro d hd
    obtain ⟨e, hemem, hfe⟩ := hisoDart.surjOn hd
    have he1 : e ∈ dart1OfFan V E := dartsTl_mem hemem
    have gde : (fun d : ℕ × ℕ => (h d.1, h d.2)) d = e := by
      rw [← hfe]; exact gfe e he1
    refine ⟨?_, ?_, ?_⟩
    · have hfane : (hypermapOfFanTl V E hlpfan.1).edgeMap e ∈
        (hypermapOfFanTl V E hlpfan.1).darts := Hypermap.edgeMap_apply_mem _ hemem
      have hfane1 : (hypermapOfFanTl V E hlpfan.1).edgeMap e ∈ dart1OfFan V E :=
        dartsTl_mem hfane
      have hstep : (hypermapOfList L hL).edgeMap d =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap e) := by
        rw [← hfe]
        exact (hisoComm e hemem).1
      rw [hstep, gfe ((hypermapOfFanTl V E hlpfan.1).edgeMap e) hfane1, gde]
    · have hfane : (hypermapOfFanTl V E hlpfan.1).nodeMap e ∈
        (hypermapOfFanTl V E hlpfan.1).darts := Hypermap.nodeMap_apply_mem _ hemem
      have hfane1 : (hypermapOfFanTl V E hlpfan.1).nodeMap e ∈ dart1OfFan V E :=
        dartsTl_mem hfane
      have hstep : (hypermapOfList L hL).nodeMap d =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap e) := by
        rw [← hfe]
        exact (hisoComm e hemem).2.1
      rw [hstep, gfe ((hypermapOfFanTl V E hlpfan.1).nodeMap e) hfane1, gde]
    · have hfane : (hypermapOfFanTl V E hlpfan.1).faceMap e ∈
        (hypermapOfFanTl V E hlpfan.1).darts := Hypermap.faceMap_apply_mem _ hemem
      have hfane1 : (hypermapOfFanTl V E hlpfan.1).faceMap e ∈ dart1OfFan V E :=
        dartsTl_mem hfane
      have hstep : (hypermapOfList L hL).faceMap d =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap e) := by
        rw [← hfe]
        exact (hisoComm e hemem).2.2
      rw [hstep, gfe ((hypermapOfFanTl V E hlpfan.1).faceMap e) hfane1, gde]
  -- Member iff (HOL :248-252 by bij_res_inv; junk 0 <unk> V by ballAnnuus)
  have hiff : ∀ x : ℕ, x ∈ elementsOfList L ↔ h x ∈ V := by
    intro x
    constructor
    · intro hx
      exact hbijH.mapsTo hx
    · intro hxv
      by_contra hx0
      have hzx : h x = 0 := hzero x hx0
      rw [hzx] at hxv
      exact h0V (0 : V3) hxv rfl
  refine ⟨fun d : ℕ × ℕ => (h d.1, h d.2), h, hlpfan, hgood, hnodes, hbijG, hcommG,
    hbijH, fun _ => rfl, hiff, fun x hx => (hmemS x hx).2, hinvS, hzero⟩

/--
Flyspeck references: `lpCondAssembly`, `Hypermap.Iso`.
`hypermapOfList L hL` to fan ultramap `Kepler.Text.Hypermap.Iso`
Flyspeck references: `lp_cond`.
Hypermap_of_fan) `System wrapping of a joint charge.
-/
theorem iso_of_lpCondAssembly {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E) (hgood : GoodList L) (hnodes : GoodListNodesTl L hL)
    (hbijNode : Set.BijOn h' V (elementsOfList L))
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2))
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    Hypermap.Iso (hypermapOfList L hL) (hypermapOfFanTl V E hlpfan.1) := by
  obtain ⟨g, h, -, -, -, hbij, hcomm, -, -, -, -, -, -⟩ :=
    lpCondAssembly hlpfan hgood hnodes hbijNode hdecomp hisoDart hisoComm
  exact ⟨g, hbij, hcomm⟩

-- `hbijNode` (=HOL `fan_list_nodes_iso_BIJ`)
-- List_hypermap_iso-compiled.hl:777-787) by `lpBijOnNodeOfIso`
-- (b) Truth certificate; the non-supplied mainware at the bottom of the `_nf` suffix is for
-- downstream consumption, and the top-supplied mainware is retained in its original form.

/--
`lpCondAssembly` Unsupplied version (W6-B, III): Visible assumptions in the original version
`hbijNode : Set.BijOn h' V (elementsOfList L)` by `lpBijOnNodeOfIso` (node)
Flyspeck references: `hdecomp`.
(= HOL `hyp_iso_eq_fan_list_iso` 's dart-type conclusion, considering _fan rotation depth, still
open).
The conclusions are identical to `lpCondAssembly` by word (certification = injection of proof
hbijNode and then reversion to original version);
This edition should be consumed downstream.
-/
theorem lpCondAssembly_nf {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ} {hL : GoodList L}
    {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E) (hgood : GoodList L) (hnodes : GoodListNodesTl L hL)
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2))
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    ∃ g : ℕ × ℕ → V3 × V3, ∃ h : ℕ → V3,
      LpFan V E ∧ GoodList L ∧ GoodListNodesTl L hL ∧
      Set.BijOn g ↑(hypermapOfList L hL).darts
        ↑(hypermapOfFanTl V E hlpfan.1).darts ∧
      (∀ d ∈ (hypermapOfList L hL).darts,
          (hypermapOfFanTl V E hlpfan.1).edgeMap (g d) =
            g ((hypermapOfList L hL).edgeMap d) ∧
          (hypermapOfFanTl V E hlpfan.1).nodeMap (g d) =
            g ((hypermapOfList L hL).nodeMap d) ∧
          (hypermapOfFanTl V E hlpfan.1).faceMap (g d) =
            g ((hypermapOfList L hL).faceMap d)) ∧
      Set.BijOn h (elementsOfList L) V ∧
      (∀ d : ℕ × ℕ, g d = (h d.1, h d.2)) ∧
      (∀ x, x ∈ elementsOfList L ↔ h x ∈ V) ∧
      (∀ x ∈ elementsOfList L, h' (h x) = x) ∧
      (∀ v ∈ V, h (h' v) = v) ∧
      (∀ x, x ∉ elementsOfList L → h x = 0) :=
  lpCondAssembly hlpfan hgood hnodes
    (lpBijOnNodeOfIso hlpfan hnodes hdecomp hisoDart hisoComm) hdecomp hisoDart hisoComm

/--
`lpCondAssembly_nf` `Hypermap.Iso` Packaging (`iso_of_lpCondAssembly`)
No hypothetical version; with the injection of the actual hbijNode and then the original version.
-/
theorem iso_of_lpCondAssembly_nf {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {h' : V3 → ℕ} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E) (hgood : GoodList L) (hnodes : GoodListNodesTl L hL)
    (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2))
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    Hypermap.Iso (hypermapOfList L hL) (hypermapOfFanTl V E hlpfan.1) :=
  iso_of_lpCondAssembly hlpfan hgood hnodes
    (lpBijOnNodeOfIso hlpfan hnodes hdecomp hisoDart hisoComm) hdecomp hisoDart hisoComm


/-! ## Part 4: `hdecomp` Deep Lemma (LP W6-B, Part 4)

Complete port of HOL `hyp_iso_eq_fan_list_iso` (`list_hypermap_iso.vhl:647`). The core step
is single-cyclicity of `σ_v` (the azimuth-order descent core of `NODE_HYPERMAP_OF_FAN_ALT`,
`hypermap_and_fan.hl:1545`), refactored here without `CYCLIC_SET_EDGE_FAN`/`PSUBSET`/`CARD`
via a two-case contradiction from azimuth ordering and minimal first return (see
`lpSigmaOrbitCovers`). Dependency chain:
`lpMonoAzimSigma` (`MONO_AZIM_SIGMA_FAN`) → `lpSigmaFirstReturn` → `lpSigmaCycleDistinct` →
`lpSigmaOrbitCovers` → `lpFanNodeEqSetOfEdge` (`NODE_HYPERMAP_OF_FAN_ALT`) →
`lpExistsHdecomp` (`hdecomp`) → `contraveningLpCond` (`contravening_lp_cond`,
`lp_ineqs_proofs.vhl:348`).

List side: `lpPrevSndOfPairs` / `lpNListFst` (core of `n_list_ext_fst`: cyclic `prevEl`
preserves the second component) → `lpNodeMapListFst` (`fst_n_list_ext_power`,
`list_hypermap.vhl:742`). -/

open Kepler.Assembly (findFaceDarts nList prevEl)
/-- A1: HOL MONO_AZIM_SIGMA_FAN(topology.hl:29). -/
theorem lpMonoAzimSigma {v u w x : V3} (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (hne : sigmaFan x V E v w ≠ u) :
    azim x v u w ≤ azim x v u (sigmaFan x V E v w) := by
  have huS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hwS : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  rcases eq_or_ne u w with huw | huw
  · -- u = w: Target 0 azim x v w
    rw [huw, azim_self]
    exact azim_nonneg x v w (sigmaFan x V E v w)
  by_cases hsw : setOfEdge v V E = {w}
  · exfalso
    have huw2 : u = w := by
      have hmem : u ∈ ({w} : Set V3) := hsw ▸ huS
      simpa using hmem
    exact huw huw2
  obtain ⟨hσS, hσne, hmin⟩ := SIGMA_FAN hsw hfan hwS
  have hσE : {v, sigmaFan x V E v w} ∈ E :=
    (properties_of_setOfEdge_fan x V E v _ hfan).mpr hσS
  by_contra hcon
  have hgt : azim x v u (sigmaFan x V E v w) < azim x v u w := not_le.mp hcon
  -- sum2:azim u w = azim u σ + azim σ w
  have hsum : azim x v u w =
      azim x v u (sigmaFan x V E v w) + azim x v (sigmaFan x V E v w) w :=
    sum2_azim_fan hfan hu hσE hw hgt.le
  -- azim wrrp 0 (otherwise = w)
  have hne0 : azim x v w (sigmaFan x V E v w) ≠ 0 := by
    intro h0
    exact hσne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := w) (w := sigmaFan x
      V E v w) hfan hw hσE h0).symm
  -- Filling angles (platforms by mono_sigma_fan: if if left in type, then rewrite ite_eq_right)
  have hC1 : azim x v (sigmaFan x V E v w) w
      = if azim x v w (sigmaFan x V E v w) = 0 then 0
        else 2 * Real.pi - azim x v w (sigmaFan x V E v w) :=
    azim_compl (z := x) (w := v) (w1 := w) (w2 := sigmaFan x V E v w)
      (fan_not_collinear hfan hw) (fan_not_collinear hfan hσE)
  rw [ite_eq_right hne0] at hC1
  have hwu0 : azim x v u w ≠ 0 := by
    intro h0
    exact huw (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := u) (w := w) hfan hu
      hw h0)
  have hC2 : azim x v w u
      = if azim x v u w = 0 then 0 else 2 * Real.pi - azim x v u w :=
    azim_compl (z := x) (w := v) (w1 := u) (w2 := w)
      (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)
  rw [ite_eq_right hwu0] at hC2
  -- Very small: azim w w w u
  have hminw : azim x v w (sigmaFan x V E v w) ≤ azim x v w u := hmin u huS huw
  -- The arithmetical contradiction.
  have hnn : 0 ≤ azim x v u (sigmaFan x V E v w) :=
    azim_nonneg x v u (sigmaFan x V E v w)
  have hkey : azim x v u w = azim x v u (sigmaFan x V E v w) + azim x v u w := by
    rw [hsum, hC1]
    linarith [hminw, hC2]
  have hzero : azim x v u (sigmaFan x V E v w) = 0 := by linarith
  exact hne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := u) (w := sigmaFan x V
    E v w) hfan hu hσE hzero).symm


/--
A2: The iterative is singled out on the neighbourhood (the idiom of Mono_sigma_fan).
-/
theorem lpSigmaIterInject {x : V3} (hfan : FAN x V E) {v : V3} {a b : V3}
    (ha : a ∈ setOfEdge v V E) (hb : b ∈ setOfEdge v V E) :
    ∀ i : ℕ, (sigmaFan x V E v)^[i] a = (sigmaFan x V E v)^[i] b → a = b := by
  intro i
  induction i with
  | zero => exact fun heq => heq
  | succ i ih =>
    intro heq
    refine ih ?_
    have haE : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha
    have hbE : {v, b} ∈ E := (properties_of_setOfEdge_fan x V E v b hfan).mpr hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    exact mono_sigma_fan hfan (Kepler.Text.image_power_map_points hfan haE i)
      (Kepler.Text.image_power_map_points hfan hbE i) heq

/--
A3: Consider - the first available and desirable (dove cage + iteration + Nat.find).
-/
theorem lpSigmaFirstReturn {x : V3} (hfan : FAN x V E) (hV : V.Finite) {v u : V3}
    (hu : {v, u} ∈ E) :
    ∃ k : ℕ, 1 ≤ k ∧ (sigmaFan x V E v)^[k] u = u ∧
      ∀ t : ℕ, 0 < t → t < k → (sigmaFan x V E v)^[t] u ≠ u := by
  have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hV
  have hnotinj : ¬ Function.Injective (fun n : ℕ => (sigmaFan x V E v)^[n] u) := by
    intro hinj
    have h1 : (Set.range fun n : ℕ => (sigmaFan x V E v)^[n] u).Infinite :=
      Set.infinite_range_of_injective hinj
    have h2 : (Set.range fun n : ℕ => (sigmaFan x V E v)^[n] u).Finite :=
      hfin.subset (fun y hy => by
        obtain ⟨n, hn2⟩ := hy
        exact hn2 ▸ Kepler.Text.image_power_map_points hfan hu n)
    exact h2.not_infinite h1
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hnotinj
  -- Offset: i < j = u
  have hshift : ∃ k : ℕ, 1 ≤ k ∧ (sigmaFan x V E v)^[k] u = u := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      have hidx : i + (j - i) = j := by omega
      have hstep : (sigmaFan x V E v)^[i] ((sigmaFan x V E v)^[j - i] u)
          = (sigmaFan x V E v)^[i] u := by
        rw [← Function.iterate_add_apply, hidx, heq]
      have huS : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hu
      have hm1 : (sigmaFan x V E v)^[j - i] u ∈ setOfEdge v V E :=
        Kepler.Text.image_power_map_points hfan hu (j - i)
      exact lpSigmaIterInject hfan hm1 huS i hstep
    · refine ⟨i - j, by omega, ?_⟩
      have hjd : j + (i - j) = i := by omega
      have hstep : (sigmaFan x V E v)^[j] ((sigmaFan x V E v)^[i - j] u)
          = (sigmaFan x V E v)^[j] u := by
        rw [← Function.iterate_add_apply, hjd, ← heq]
      have huS : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hu
      have hm1 : (sigmaFan x V E v)^[i - j] u ∈ setOfEdge v V E :=
        Kepler.Text.image_power_map_points hfan hu (i - j)
      exact lpSigmaIterInject hfan hm1 huS j hstep
  obtain ⟨k0, hk01, hk0⟩ := hshift
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (sigmaFan x V E v)^[n] u = u := ⟨k0, hk01, hk0⟩
  refine ⟨Nat.find hex, Nat.find_spec hex |>.1, Nat.find_spec hex |>.2, ?_⟩
  intro t ht0 htk hcon
  exact Nat.find_min hex htk ⟨ht0, hcon⟩


/--
A5 Prefix: Different orbital points (first direct inference of minimality).
-/
theorem lpSigmaCycleDistinct {x : V3} (hfan : FAN x V E) {v u : V3}
    (hu : {v, u} ∈ E) {k : ℕ}
    (hmin : ∀ t : ℕ, 0 < t → t < k → (sigmaFan x V E v)^[t] u ≠ u)
    (t1 t2 : ℕ) (h12 : t1 < t2) (h2k : t2 < k) :
    (sigmaFan x V E v)^[t1] u ≠ (sigmaFan x V E v)^[t2] u := by
  intro heq
  have huS : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hshift : (sigmaFan x V E v)^[t1] ((sigmaFan x V E v)^[t2 - t1] u)
      = (sigmaFan x V E v)^[t1] u := by
    rw [← Function.iterate_add_apply]
    have : t1 + (t2 - t1) = t2 := by omega
    rw [this, heq]
  have huS2 : (sigmaFan x V E v)^[t2 - t1] u ∈ setOfEdge v V E :=
    Kepler.Text.image_power_map_points hfan hu (t2 - t1)
  exact hmin (t2 - t1) (by omega) (by omega)
    (lpSigmaIterInject hfan huS2 huS t1 hshift)

/--
A5: Consider-Orbit covering the whole neighbourhood (single cycle; HOL key_lemma_cyclic_fan +)
The merger of ORBITS_EQ_SET_EDGE_FAN, two conflicting cases).
-/
theorem lpSigmaOrbitCovers {x : V3} (hfan : FAN x V E) (hV : V.Finite) {v w : V3}
    (hw : {v, w} ∈ E) :
    ∀ a ∈ setOfEdge v V E, ∃ n : ℕ, (sigmaFan x V E v)^[n] w = a := by
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  by_cases hSing : setOfEdge v V E = {w}
  · intro a ha
    have : a = w := by
      have : a ∈ ({w} : Set V3) := hSing ▸ ha
      simpa using this
    exact ⟨0, this.symm⟩
  intro a ha
  by_contra haO
  -- Mark: zirconium(t) = azim x v w (consider[t] w), a zirconium = anzim x v w a
  have haE : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha
  have haw : a ≠ w := fun he => haO ⟨0, he.symm⟩
  obtain ⟨k, hk1, hkw, hmin⟩ := lpSigmaFirstReturn hfan hV hw
  -- k = 1 w = w in conflict with S<unk>w}
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hk1' : k = 1 := by omega
    have hσw : (sigmaFan x V E v)^[1] w = w := by
      rw [← hk1']; exact hkw
    exact (SIGMA_FAN hSing hfan hwS).2.1 (by simpa using hσw)
  have hdist : ∀ (t1 t2 : ℕ), t1 < t2 → t2 < k →
      (sigmaFan x V E v)^[t1] w ≠ (sigmaFan x V E v)^[t2] w :=
    lpSigmaCycleDistinct (x := x) (V := V) (E := E) hfan hw hmin
  -- Side-form conversion (setofEdge member {v,} <unk>E)
  have hEof : ∀ p : V3, p ∈ setOfEdge v V E → {v, p} ∈ E :=
    fun p hp => (properties_of_setOfEdge_fan x V E v p hfan).mpr hp
  -- Zirconium-single: Different angles
  have hinjθ : ∀ p q : V3, p ∈ setOfEdge v V E → q ∈ setOfEdge v V E → p ≠ q →
      azim x v w p ≠ azim x v w q := by
    intro p q hpS hqS hpq heq
    exact hpq (unique_azim_point_fan (x := x) (V := V) (E := E) (v := v)
      (u := w) (w := p) (w1 := q) hfan hw (hEof p hpS) (hEof q hqS) heq)
  -- a Not in orbit: j < k, u_j a
  have hacyc : ∀ j : ℕ, j < k → (sigmaFan x V E v)^[j] w ≠ a := by
    intro j hj heqj
    exact haO ⟨j, heqj⟩
  have hpowS : ∀ j : ℕ, (sigmaFan x V E v)^[j] w ∈ setOfEdge v V E :=
    Kepler.Text.image_power_map_points hfan hw
  -- <unk>(1) < (a): Very small + single-shot
  have h1lt : azim x v w ((sigmaFan x V E v)^[1] w) < azim x v w a := by
    have hmin1 : azim x v w (sigmaFan x V E v w)
        ≤ azim x v w a := (SIGMA_FAN hSing hfan hwS).2.2 a ha haw
    have hpq : sigmaFan x V E v w ≠ a := by
      intro he
      exact hacyc 1 (by omega) he
    have hσwS : sigmaFan x V E v w ∈ setOfEdge v V E :=
      sigma_fan_in_setOfEdge hfan hwS
    have hneq : azim x v w (sigmaFan x V E v w) ≠ azim x v w a :=
      fun he => hinjθ (sigmaFan x V E v w) a hσwS ha hpq he
    have hσ1 : (sigmaFan x V E v)^[1] w = sigmaFan x V E v w := rfl
    rw [hσ1]
    exact lt_of_le_of_ne hmin1 hneq
  --  Main case
  by_cases hA : azim x v w ((sigmaFan x V E v)^[k - 1] w) < azim x v w a
  · -- Case loop: k-1 < a) with u_k_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_e_
    exfalso
    set uk1 := (sigmaFan x V E v)^[k - 1] w with huk1
    have huk1S : uk1 ∈ setOfEdge v V E := hpowS (k - 1)
    have hwuk1 : w ≠ uk1 := hdist 0 (k - 1) (by omega) (by omega)
    have hauk1 : a ≠ uk1 := by
      intro he
      exact hacyc (k - 1) (by omega) he.symm
    -- σ u_{k-1} = w
    have hσk : (sigmaFan x V E v)^[k] w = sigmaFan x V E v uk1 := by
      have hkeq : k = k - 1 + 1 := by omega
      rw [hkeq, Function.iterate_succ_apply', huk1]
    have hσkw : sigmaFan x V E v uk1 = w := by
      have h1 := hkw
      rw [hσk] at h1
      exact h1
    -- u_k_e_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_k_d_k_k_d_d_d_d_d_d_d_d_d_d_
    have hSne : setOfEdge v V E ≠ {uk1} := by
      intro he
      have hac : a ∈ ({uk1} : Set V3) := by rw [← he]; exact ha
      exact hauk1 (by simpa using hac)
    have hminU := (SIGMA_FAN hSne hfan huk1S).2.2 a ha hauk1
    rw [hσkw] at hminU
    -- azim x v uk1 w = 2π − θ(k-1)
    have hθk1 : azim x v w uk1 ≠ 0 := by
      intro h0
      exact hwuk1 (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v)
        (u := w) (w := uk1) hfan hw (hEof uk1 huk1S) h0)
    have hC1 : azim x v uk1 w
        = if azim x v w uk1 = 0 then 0
          else 2 * Real.pi - azim x v w uk1 :=
      azim_compl (z := x) (w := v) (w1 := w) (w2 := uk1)
        (fan_not_collinear hfan hw) (fan_not_collinear hfan (hEof uk1 huk1S))
    rw [ite_eq_right hθk1] at hC1
    -- <unk>(a) = <unk>(k-1) + azim x v uk1 a(sum2, due to (k-1) <unk> (a)
    have hsumA : azim x v w a = azim x v w uk1 + azim x v uk1 a :=
      sum2_azim_fan hfan hw (hEof uk1 huk1S) (hEof a ha) hA.le
    -- The arithmetical contradiction.
    have hlt2 : azim x v w a < 2 * Real.pi := azim_lt_two_pi x v w a
    linarith
  · -- Case gap: <unk> (k-1) and <unk> (j = max{t <unk> [1],k-1] <unk> (t)< (a)} Conflict
    exfalso
    have hBle : azim x v w a ≤ azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      le_of_not_gt hA
    have hauk1 : a ≠ (sigmaFan x V E v)^[k - 1] w := by
      intro he
      exact hacyc (k - 1) (by omega) he.symm
    have hBne : azim x v w a ≠ azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      fun he => hinjθ a ((sigmaFan x V E v)^[k - 1] w) ha
        (hpowS (k - 1)) hauk1 he
    have hB : azim x v w a < azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      lt_of_le_of_ne hBle hBne
    --  Maximum subscripts set
    set T : Finset ℕ :=
      (Finset.Icc 1 (k - 1)).filter
        (fun j => decide (azim x v w ((sigmaFan x V E v)^[j] w) < azim x v w a))
      with hT
    have h1T : 1 ∈ T := by
      rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
      have hσ1 : (sigmaFan x V E v)^[1] w = sigmaFan x V E v w := rfl
      exact decide_eq_true (by rw [hσ1]; exact h1lt)
    have hTne : T.Nonempty := ⟨1, h1T⟩
    set jmax := T.max' hTne with hj
    have hjmem := T.max'_mem hTne
    obtain ⟨hjI, hjlt⟩ := Finset.mem_filter.mp hjmem
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hjI
    have hjltP : azim x v w ((sigmaFan x V E v)^[jmax] w) < azim x v w a :=
      decide_eq_true_iff.mp hjlt
    -- j < k-1 (otherwise contradicts case B)
    have hjk1 : jmax < k - 1 := by
      by_contra hcon
      have hjE : jmax = k - 1 := by omega
      rw [hjE] at hjltP
      exact absurd hjltP (not_lt.mpr hB.le)
    -- maximality: thallium(j+1) No < thorium(a)
    have hjmax : jmax + 1 ∉ T := by
      intro hcon
      have h2 := Finset.le_max' T (jmax + 1) hcon
      omega
    have hj1I : jmax + 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr (by omega)
    have hnotlt : ¬ (azim x v w ((sigmaFan x V E v)^[jmax + 1] w) < azim x v w a) := by
      intro hcon
      exact hjmax (Finset.mem_filter.mpr ⟨hj1I, decide_eq_true hcon⟩)
    have hauj1 : a ≠ (sigmaFan x V E v)^[jmax + 1] w := by
      intro he
      exact hacyc (jmax + 1) (by omega) he.symm
    have hge : azim x v w a ≤ azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      le_of_not_gt hnotlt
    have hgt : azim x v w a ≠ azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      fun he => hinjθ a ((sigmaFan x V E v)^[jmax + 1] w) ha
        (hpowS (jmax + 1)) hauj1 he
    have hlt2 : azim x v w a < azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      lt_of_le_of_ne hge hgt
    -- u_j Very small
    have hujS : (sigmaFan x V E v)^[jmax] w ∈ setOfEdge v V E := hpowS jmax
    have hauj : a ≠ (sigmaFan x V E v)^[jmax] w := by
      intro he
      exact hacyc jmax (by omega) he.symm
    have hSnej : setOfEdge v V E ≠ {(sigmaFan x V E v)^[jmax] w} := by
      intro he
      have hac : a ∈ ({(sigmaFan x V E v)^[jmax] w} : Set V3) := by rw [← he]; exact ha
      exact hauj (by simpa using hac)
    have hminJ := (SIGMA_FAN hSnej hfan hujS).2.2 a ha hauj
    -- σ u_j = u_{j+1}
    have hσJ : sigmaFan x V E v ((sigmaFan x V E v)^[jmax] w)
        = (sigmaFan x V E v)^[jmax + 1] w := by
      rw [Function.iterate_succ_apply']
    rw [hσJ] at hminJ
    -- A1:θ(j) ≤ θ(j+1)
    have huju0 : (sigmaFan x V E v)^[jmax + 1] w ≠ w := by
      intro he
      exact hdist 0 (jmax + 1) (by omega) (by omega) he.symm
    have hmono := lpMonoAzimSigma (x := x) (V := V) (E := E) hfan hw
      (hEof _ hujS)
      (show sigmaFan x V E v ((sigmaFan x V E v)^[jmax] w) ≠ w by
        rw [hσJ]; exact huju0)
    rw [hσJ] at hmono
    -- sum2:θ(j+1) = θ(j) + azim u_j u_{j+1}
    have hsumJ1 : azim x v w ((sigmaFan x V E v)^[jmax + 1] w)
        = azim x v w ((sigmaFan x V E v)^[jmax] w)
          + azim x v ((sigmaFan x V E v)^[jmax] w)
            ((sigmaFan x V E v)^[jmax + 1] w) :=
      sum2_azim_fan hfan hw (hEof _ hujS) (hEof _ (hpowS (jmax + 1))) hmono
    -- sum2:θ(a) = θ(j) + azim u_j a
    have hsumJa : azim x v w a = azim x v w ((sigmaFan x V E v)^[jmax] w)
        + azim x v ((sigmaFan x V E v)^[jmax] w) a :=
      sum2_azim_fan hfan hw (hEof _ hujS) (hEof a ha) hjltP.le
    -- The arithmetical contradiction.
    linarith


/--
B1: fan overmapped node orbit = total second mass with no change in the first mass
(HOL NODE_HYPERMAP_OF_FAN_ALT, Mon circulation overlay).
-/
theorem lpFanNodeEqSetOfEdge (hfan : FAN 0 V E) {v w : V3}
    (hw : (v, w) ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).node (v, w) = {d | d.1 = v ∧ d.2 ∈ setOfEdge v V E} := by
  have hwe : {v, w} ∈ E := hw
  ext y
  constructor
  · rintro ⟨n, hn⟩
    rw [Equiv.Perm.coe_pow] at hn
    rw [nodeMapTl_iterate hw n] at hn
    rw [← hn]
    exact Set.mem_ofPred.mpr ⟨rfl, Kepler.Text.image_power_map_points hfan hwe n⟩
  · rintro ⟨hy1, hu⟩
    obtain ⟨n, hn⟩ := lpSigmaOrbitCovers hfan hfan.2.2.1.1 hwe y.2 hu
    refine ⟨n, ?_⟩
    rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hw n, hn]
    exact Prod.ext hy1.symm rfl

/--
C1 Core: prev El saves the second mass on the cycle pair-table = d.1 (pure zip form).
(HOL prev_el_list_pairs_general /n_list_ext_fst)
-/
private theorem lpPrevSndOfPairs {l : List ℕ}
    (hN : (l.zip (l.drop 1 ++ l.take 1)).Nodup)
    {d : ℕ × ℕ} (hd : d ∈ l.zip (l.drop 1 ++ l.take 1)) :
    (prevEl (l.zip (l.drop 1 ++ l.take 1)) d).2 = d.1 := by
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
  -- GetD shape for prevEl (hy_getD template for next El_prevEl)
  have hpv : prevEl (l.zip (l.drop 1 ++ l.take 1)) d
      = (l.zip (l.drop 1 ++ l.take 1)).getD
        (((l.zip (l.drop 1 ++ l.take 1)).idxOf d
          + (l.zip (l.drop 1 ++ l.take 1)).length - 1)
          % (l.zip (l.drop 1 ++ l.take 1)).length) d := by
    unfold prevEl
    rw [ite_eq_right (show ¬(d ∉ l.zip (l.drop 1 ++ l.take 1)) from not_not.mpr hd), li_idxOf_congr]
    split
    · rename_i h0
      rw [h0, getD_wrap_prev hpos]
      exact li_getLastD_getD hpos d
    · rename_i hne
      exact (getD_prev hilt hne d).symm
  rw [hpv, hidx]
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · -- i = 0: prev El = bottom (l [m-1], l [0])
    subst hi0
    rw [getD_wrap_prev hpos, getD_eq_getElem_of_lt (by omega)]
    have hv : (l.zip (l.drop 1 ++ l.take 1)).length - 1
        < (l.drop 1 ++ l.take 1).length := by omega
    have hneg : ¬((l.zip (l.drop 1 ++ l.take 1)).length - 1 < (l.drop 1).length) := by
      omega
    have hzero : (l.zip (l.drop 1 ++ l.take 1)).length - 1 - (l.drop 1).length = 0 := by
      omega
    rw [List.getElem_zip, List.getElem_append hv, dite_eq_right hneg]
    simp only [hzero, List.getElem_take]
    show l[0] = d.1
    exact hdx.symm
  · -- i <unk> 1: prev El = foreground (l [i-1], l [i])
    have hne0 : i ≠ 0 := by omega
    have hlt2 : i - 1 < (l.zip (l.drop 1 ++ l.take 1)).length := by omega
    rw [getD_prev (s := l.zip (l.drop 1 ++ l.take 1)) (j := i) hi hne0 d,
      getD_eq_getElem_of_lt hlt2]
    have hv : i - 1 < (l.drop 1 ++ l.take 1).length := by omega
    have hcond : i - 1 < (l.drop 1).length := by omega
    rw [List.getElem_zip, List.getElem_append hv, dite_eq_left hcond]
    have hdrop : ((l.drop 1)[i - 1]'(by omega))
        = l[1 + (i - 1)]'(by omega) := List.getElem_drop
    simp only [hdrop, show 1 + (i - 1) = i from by omega]
    show l[i]'hltL = d.1
    exact hdx.symm

/--
C1: list side nodeMap single-step first point (HOL n_list_ext_fst core).
-/
private theorem lpNListFst {L : fgraph ℕ} (hL : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    (nList L d).1 = d.1 := by
  have hz : d ∈ findFaceDarts L d := (dart_in_face L d).mpr hd
  obtain ⟨l, hll, hfind, hdin⟩ := findFaceDarts_ex_of_self hz
  have hN : (l.zip (l.drop 1 ++ l.take 1)).Nodup := by
    have hnod := findFaceDarts_nodup hL.1 d
    rw [hfind] at hnod
    exact hnod
  have hdin' : d ∈ l.zip (l.drop 1 ++ l.take 1) := hdin
  show (prevEl (findFaceDarts L d) d).2 = d.1
  rw [hfind]
  exact lpPrevSndOfPairs hN hdin'

/--
C3:list side nodeMap inverted first mass (HOL fst_n_list_ext_power).
-/
private theorem lpNodeMapListFst {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (n : ℕ) :
    ((hypermapOfList L hL).nodeMap^[n] d).1 = d.1 := by
  have hmem : ∀ k : ℕ, (hypermapOfList L hL).nodeMap^[k] d ∈ listOfDarts L := by
    intro k
    induction k with
    | zero => exact hd
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hcur : (hypermapOfList L hL).nodeMap^[k] d ∈
          (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := by
        rw [darts_hypermapOfList]
        exact ih
      rw [nodeMap_hypermapOfList L hL hcur]
      exact (bijOn_nList hL).mapsTo ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hcur : (hypermapOfList L hL).nodeMap^[n] d ∈
        (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := by
      rw [darts_hypermapOfList]
      exact hmem n
    rw [nodeMap_hypermapOfList L hL hcur, lpNListFst hL (hmem n)]
    exact ih


theorem lpExistsHdecomp {V : Set V3} {E : Set (Set V3)} {L : fgraph ℕ}
    {hL : GoodList L} {f : V3 × V3 → ℕ × ℕ}
    (hlpfan : LpFan V E)
    (hisoDart : Set.BijOn f ↑(hypermapOfFanTl V E hlpfan.1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V E hlpfan.1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V E hlpfan.1).faceMap d)) :
    ∃ h' : V3 → ℕ, ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2) := by
  have hfan : FAN 0 V E := hlpfan.1
  --  Global Witness Function
  have hex : ∀ x : V3, ∃ wx : V3, x ∈ V → wx ∈ setOfEdge x V E := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨wv, hwv⟩ := Set.nonempty_iff_ne_empty.mpr (lpFan_setOfEdge_ne hlpfan hx)
      exact ⟨wv, fun _ => hwv⟩
    · exact ⟨x, fun hv => absurd hv hx⟩
  choose w hw using hex
  refine ⟨fun x => (f (x, w x)).1, ?_⟩
  -- FST Semi: node orbital transport + list side FST maintained
  have hFST : ∀ d ∈ dart1OfFan V E, (f d).1 = (f (d.1, w d.1)).1 := by
    intro d hd
    have hV := dart1OfFan_fst_snd_mem hfan hd
    have hd1 : (d.1, w d.1) ∈ dart1OfFan V E := by
      simp only [dart1OfFan, Set.mem_ofPred_eq]
      exact (properties_of_setOfEdge_fan 0 V E d.1 (w d.1) hfan).mpr (hw d.1 hV.1)
    have hmem : (d.1, w d.1) ∈ {dd : V3 × V3 | dd.1 = d.1 ∧ dd.2 ∈ setOfEdge d.1 V E} :=
      ⟨rfl, hw d.1 hV.1⟩
    have hnode : (d.1, w d.1) ∈ (hypermapOfFanTl V E hfan).node d := by
      rw [lpFanNodeEqSetOfEdge hfan hd]
      exact hmem
    have htrans : f (d.1, w d.1) ∈ (hypermapOfList L hL).node (f d) := by
      have hT := lpOrbitTransport hfan hisoDart hisoComm hd
      rw [← hT]
      exact Set.mem_image_of_mem f hnode
    obtain ⟨n, hn⟩ := (lpMemNodeIff (hypermapOfList L hL)).mp htrans
    have hfd : f d ∈ listOfDarts L := by
      have hm := hisoDart.mapsTo (Finset.mem_coe.mpr (mem_dartsTl hd))
      rw [darts_hypermapOfList] at hm
      exact hm
    calc (f d).1
        = ((hypermapOfList L hL).nodeMap^[n] (f d)).1 :=
          (lpNodeMapListFst hL hfd n).symm
      _ = (f (d.1, w d.1)).1 := by rw [hn]
  -- SND Semi: edge map side exchange
  have hSND : ∀ d ∈ dart1OfFan V E, (f d).2 = (f (d.2, w d.2)).1 := by
    intro d hd
    have hV := dart1OfFan_fst_snd_mem hfan hd
    have hdmem : d ∈ (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) :=
      Finset.mem_coe.mpr (mem_dartsTl hd)
    have hswapf : (hypermapOfFanTl V E hfan).edgeMap d = (d.2, d.1) := by
      rw [edgeMapTl_apply hd]
      rfl
    have hcomm := (hisoComm d hdmem).1
    rw [hswapf] at hcomm
    -- hcomm : edgeMap_G (f d) = f (d.2, d.1)
    have hfdG : f d ∈ (hypermapOfList L hL).darts := by
      have hm := hisoDart.mapsTo hdmem
      exact Finset.mem_coe.mp hm
    have hEl : (hypermapOfList L hL).edgeMap (f d) = ((f d).2, (f d).1) := by
      rw [edgeMap_hypermapOfList L hL hfdG]
      rfl
    rw [hEl] at hcomm
    -- hcomm : ((f d).2, (f d).1) = f (d.2, d.1)
    have hswapin : (d.2, d.1) ∈ dart1OfFan V E := by
      simp only [dart1OfFan, Set.mem_ofPred_eq]
      rw [Set.pair_comm]
      exact hd
    have hFST2 := hFST (d.2, d.1) hswapin
    calc (f d).2 = (f (d.2, d.1)).1 := congrArg Prod.fst hcomm
      _ = (f (d.2, w d.2)).1 := hFST2
  --  Combination
  intro d hd
  have h1 := hFST d hd
  have h2 := hSND d hd
  show f d = ((f (d.1, w d.1)).1, (f (d.2, w d.2)).1)
  rw [← h1, ← h2]

/-! ### Final Assembly: `contravening_lp_cond` (`lp_ineqs_proofs.vhl:348`)

HOL `contravening_lp_cond L f : good_list L /\ good_list_nodes L /\
hyp_iso f (hypermap_of_fan (V, ESTD V), hypermap_of_list L) ==> ∃ g h, lp_cond (L, g, h) (V, ESTD
V)`:
three-step assembly combining `contraveningLpFan` (Part 2), `lpCondAssembly_nf` (Part 3),
and `lpExistsHdecomp` (Part 4, discharging `hdecomp`). The conclusion matches
`lpCondAssembly_nf` verbatim (the 11-way conjunction under `∃ g h`). -/
theorem contraveningLpCond {V : Set V3} (hc : Contravening V) {L : fgraph ℕ}
    {hL : GoodList L} {hnodes : GoodListNodesTl L hL} {f : V3 × V3 → ℕ × ℕ}
    (hisoDart : Set.BijOn f
        ↑(hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).darts
        ↑(hypermapOfList L hL).darts)
    (hisoComm : ∀ d ∈ (hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).faceMap d)) :
    ∃ h' : V3 → ℕ, ∃ g : ℕ × ℕ → V3 × V3, ∃ h : ℕ → V3,
      LpFan V (ESTD V) ∧ GoodList L ∧ GoodListNodesTl L hL ∧
      Set.BijOn g ↑(hypermapOfList L hL).darts
        ↑(hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).darts ∧
      (∀ d ∈ (hypermapOfList L hL).darts,
          (hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).edgeMap (g d) =
            g ((hypermapOfList L hL).edgeMap d) ∧
          (hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).nodeMap (g d) =
            g ((hypermapOfList L hL).nodeMap d) ∧
          (hypermapOfFanTl V (ESTD V) (contraveningLpFan V hc).1).faceMap (g d) =
            g ((hypermapOfList L hL).faceMap d)) ∧
      Set.BijOn h (elementsOfList L) V ∧
      (∀ d : ℕ × ℕ, g d = (h d.1, h d.2)) ∧
      (∀ x, x ∈ elementsOfList L ↔ h x ∈ V) ∧
      (∀ x ∈ elementsOfList L, h' (h x) = x) ∧
      (∀ v ∈ V, h (h' v) = v) ∧
      (∀ x, x ∉ elementsOfList L → h x = 0) := by
  have hlpfan : LpFan V (ESTD V) := contraveningLpFan V hc
  obtain ⟨h', hdecomp⟩ := lpExistsHdecomp hlpfan hisoDart hisoComm
  exact ⟨h', lpCondAssembly_nf hlpfan hL hnodes hdecomp hisoDart hisoComm⟩

end LpCondLayer

/-! ## Axiom probes (main supply pieces; orchestrator re-runs) -/


end Kepler.Text.LP.GeoCore.Cond
end

/-! ### Section: `LpIsoBridge` -/
section
namespace Kepler.Text.LP.GeoCore.Iso

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList HypermapIso IsHypermapOfList)
open Kepler.Graphs

/-! ## §1 Membership helpers for the constructed list hypermap -/

/-- Dart membership in the constructed list hypermap (the dart Finset is
definitionally `(listOfDarts L).toFinset`). -/
theorem mem_darts_hmList {L : fgraph ℕ} {hL : GoodList L} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : d ∈ (hypermapOfList L hL).darts :=
  List.mem_toFinset.mpr hd

/-- `IsHypermapOfList` dart membership → `listOfDarts` membership. -/
theorem mem_listOfDarts_of_isH {L : fgraph ℕ} {H : Hypermap (ℕ × ℕ)}
    (hIs : Kepler.Assembly.IsHypermapOfList L H) {d : ℕ × ℕ}
    (hd : d ∈ H.darts) : d ∈ listOfDarts L := by
  have h1 : d ∈ (↑H.darts : Set (ℕ × ℕ)) := Finset.mem_coe.mpr hd
  rw [hIs.darts_eq] at h1
  exact h1

/-! ## §2 The extraction: `FanHypermapIsoList → contraveningLpCond` premises -/

/--
Flyspeck references: `contraveningLpCond`.
(`hisoDart` / `hisoComm`, `hypermapOfFanTl` / `hypermapOfList` WORLD)
Domain side `hypermapOfFanTl V (ESTD V) hfan` and `hypermapOfFan 0 V (ESTD V) hfan`
homolog (`TameLp.Part01:38-44`, only instance labels); codomain side dart collection
`IsHypermapOfList.darts_eq` / `darts_hypermapOfList` moving, 3 map
`edgeMap/nodeMap/faceMap_hypermapOfList` AND `IsHypermapOfList`'S THOSE TRANSPORTS.
-/
theorem isoCommOfFanIso {V : Set V3} {hfan : FAN 0 V (Kepler.Assembly.ESTD V)}
    {L : fgraph ℕ} {hL : GoodList L}
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L) :
    ∃ f : V3 × V3 → ℕ × ℕ,
      Set.BijOn f ↑(hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).darts
        ↑(hypermapOfList L hL).darts ∧
      ∀ d ∈ (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).faceMap d) := by
  obtain ⟨H, hIs, f, hbij, hcomm⟩ := hiso
  -- CCdomain dart-set load sheet: <unk>H.darts=listOfDarts}=hypermapOfList.darts
  have hdartL : (↑H.darts : Set (ℕ × ℕ)) =
      (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := by
    rw [hIs.darts_eq, darts_hypermapOfList]
  refine ⟨f, ?_, ?_⟩
  · -- Three for Bijon
    refine ⟨?_, ?_, ?_⟩
    · -- MapsTo: like point from hypermapOfList.darts
      intro d hd
      have h1 : f d ∈ (↑H.darts : Set (ℕ × ℕ)) := hbij.mapsTo hd
      rw [hdartL] at h1
      exact h1
    · -- InjOn: Direct continuation (domain)
      intro a ha b hb hEq
      exact hbij.injOn ha hb hEq
    · -- SurjOn: Move the image back from <unk>H.darts
      intro e he
      have he1 : e ∈ (↑H.darts : Set (ℕ × ℕ)) := hdartL.symm ▸ he
      exact hbij.surjOn he1
  · -- Swap: replace H. EdgeMap/nodeMap/faceMap with a three-map of hypermapofList
    intro d hd
    have hfd : f d ∈ H.darts := by
      have h1 : f d ∈ (↑H.darts : Set (ℕ × ℕ)) := hbij.mapsTo hd
      exact Finset.mem_coe.mpr h1
    have hfdL : f d ∈ listOfDarts L := mem_listOfDarts_of_isH hIs hfd
    refine ⟨?_, ?_, ?_⟩
    · rw [edgeMap_hypermapOfList L hL (mem_darts_hmList hfdL), ← hIs.edgeMap_eq (f d) hfd]
      exact (hcomm d hd).1
    · rw [nodeMap_hypermapOfList L hL (mem_darts_hmList hfdL), ← hIs.nodeMap_eq (f d) hfd]
      exact (hcomm d hd).2.1
    · rw [faceMap_hypermapOfList L hL (mem_darts_hmList hfdL), ← hIs.faceMap_eq (f d) hfd]
      exact (hcomm d hd).2.2

/-! ## §3 The geo-core entry point (`lp_cond` witness from the iso) -/

/--
Flyspeck references: `contravening_lp_cond`.
`Contravening V`+`FanHypermapIsoList V hfan L`+archive two floors
(`GoodList` by `Kepler.Assembly.goodListArchiveAll` in full;
`GoodListNodesTl` archive level supply = CK1d data verification on this track, prefixed here)
Flyspeck references: `lp_cond`, `h'`, `g`, `h`.
-/
theorem contraveningLpCondOfFanIso {V : Set V3} (hc : Kepler.Assembly.Contravening V)
    {hfan : FAN 0 V (Kepler.Assembly.ESTD V)} {L : fgraph ℕ} {hL : GoodList L}
    (hnodes : Kepler.Text.TameLp.GoodListNodesTl L hL)
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L) :
    ∃ h' : V3 → ℕ, ∃ g : ℕ × ℕ → V3 × V3, ∃ h : ℕ → V3,
      LpFan V (Kepler.Assembly.ESTD V) ∧ GoodList L ∧
      Kepler.Text.TameLp.GoodListNodesTl L hL ∧
      Set.BijOn g ↑(hypermapOfList L hL).darts
        ↑(hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).darts ∧
      (∀ d ∈ (hypermapOfList L hL).darts,
          (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).edgeMap (g d) =
            g ((hypermapOfList L hL).edgeMap d) ∧
          (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).nodeMap (g d) =
            g ((hypermapOfList L hL).nodeMap d) ∧
          (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).faceMap (g d) =
            g ((hypermapOfList L hL).faceMap d)) ∧
      Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V ∧
      (∀ d : ℕ × ℕ, g d = (h d.1, h d.2)) ∧
      (∀ x, x ∈ Kepler.Text.TameLp.elementsOfList L ↔ h x ∈ V) ∧
      (∀ x ∈ Kepler.Text.TameLp.elementsOfList L, h' (h x) = x) ∧
      (∀ v ∈ V, h (h' v) = v) ∧
      (∀ x, x ∉ Kepler.Text.TameLp.elementsOfList L → h x = 0) := by
  have hpre := isoCommOfFanIso (V := V) (hfan := hfan) (L := L) (hL := hL) hiso
  obtain ⟨f, hbij, hcomm⟩ := hpre
  exact Kepler.Text.LP.GeoCore.Cond.contraveningLpCond (hnodes := hnodes)
    hc hbij hcomm

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.Iso
end
