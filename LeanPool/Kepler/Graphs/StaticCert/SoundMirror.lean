/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerSpec
public import LeanPool.Kepler.Graphs.StaticPeel.JordanPeelTopo
public import LeanPool.Kepler.Graphs.StaticPeel.TameFgraphBridge
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sound Mirror

Stage M3.4: Mirror Reversal & Partial/Archive Isomorphism Soundness
  (`Kepler.Graphs.StaticCert.SoundMirror`).
  Proves that `L.map List.reverse` preserves `GoodList`, `AllUniq`, `GoodListNodesStatic`,
  `StaticIsRestricted`, `tameTightS7_fgraph`, and transports `Embeds` cleanly across
  both oriented (`mir = false`) and mirror (`mir = true`) `checkPeelIso` witnesses,
  as well as `checkArchLeaf` archive witnesses.
  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 List Reversal & `GoodList` / `Hypermap` Dual Lemmas -/

private theorem getElem_eq_of_eqM {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length) (h : i = j)
  :
    l[i]'hi = l[j]'(h ▸ hi) := by subst h; rfl

private theorem nodup_of_toFinset_card {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases hx : x ∈ xs
    · have hmem : x ∈ xs.toFinset := List.mem_toFinset.mpr hx
      rw [Finset.insert_eq_of_mem hmem] at h
      have hle := List.toFinset_card_le xs
      omega
    · have hnot : x ∉ xs.toFinset := by simpa using hx
      rw [Finset.card_insert_of_notMem hnot] at h
      exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩

private theorem isContour_of_forall {α : Type*} [DecidableEq α] {H : Hypermap α} {p : ℕ → α} {k : ℕ}
    (h : ∀ i < k, H.oneStepContour (p i) (p (i + 1))) : H.isContour p k := by
  induction k with
  | zero => trivial
  | succ n ih => exact ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

theorem listPairs_reverse_mem {F : List ℕ} {d : ℕ × ℕ} :
    d ∈ listPairs F.reverse ↔ (d.2, d.1) ∈ listPairs F := by
  by_cases hne : F = []
  · subst hne; simp [listPairs]
  have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
  have hposR : 0 < F.reverse.length := by simpa using hpos
  constructor
  · intro hd
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hd
    have hiR : i < F.reverse.length := by rw [← listPairs_length]; exact hi
    have hiF : i < F.length := by simpa using hiR
    have hge := listPairs_getElem hiR
    rw [heq] at hge
    have hfst : d.1 = F[F.length - 1 - i]'(by omega) := by
      have h1 : d.1 = F.reverse[i]'hiR := congrArg Prod.fst hge
      rw [h1, List.getElem_reverse]
    have hsnd : d.2 = F[F.length - 1 - (i + 1) % F.length]'(by omega) := by
      have h1 : d.2 = F.reverse[(i + 1) % F.reverse.length]'(Nat.mod_lt _ hposR) := congrArg
        Prod.snd hge
      rw [h1, List.getElem_reverse]; congr 1; simp
    let j : ℕ := F.length - 1 - (i + 1) % F.length
    have hj : j < F.length := by omega
    have hj_next : (j + 1) % F.length = F.length - 1 - i := by
      by_cases hi1 : i + 1 < F.length
      · have hm : (i + 1) % F.length = i + 1 := Nat.mod_eq_of_lt hi1
        have hj1 : j + 1 = F.length - 1 - i := by dsimp only [j]; rw [hm]; omega
        rw [hj1, Nat.mod_eq_of_lt (by omega)]
      · have hi_last : i + 1 = F.length := by omega
        have hm : (i + 1) % F.length = 0 := by rw [hi_last, Nat.mod_self]
        have hj1 : j + 1 = F.length := by dsimp only [j]; rw [hm]; omega
        rw [hj1, Nat.mod_self]; omega
    have hpair : (d.2, d.1) = (listPairs F)[j]'(by rw [listPairs_length]; exact hj) := by
      rw [listPairs_getElem hj]
      refine Prod.ext hsnd ?_
      rw [hfst, getElem_eq_of_eqM F _ hj_next]
    rw [hpair]; exact List.getElem_mem _
  · intro hd
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hd
    have hjF : j < F.length := by rw [← listPairs_length]; exact hj
    have hge := listPairs_getElem hjF
    rw [heq] at hge
    have hfst : d.2 = F[j]'hjF := by simpa using (congrArg Prod.fst hge)
    have hsnd : d.1 = F[(j + 1) % F.length]'(Nat.mod_lt _ hpos) := by simpa using (congrArg Prod.snd
      hge)
    let i : ℕ := F.length - 1 - (j + 1) % F.length
    have hi : i < F.reverse.length := by simp; omega
    have hi_next : (i + 1) % F.reverse.length = F.length - 1 - j := by
      rw [List.length_reverse]
      by_cases hj1 : j + 1 < F.length
      · have hm : (j + 1) % F.length = j + 1 := Nat.mod_eq_of_lt hj1
        have hi1 : i + 1 = F.length - 1 - j := by dsimp only [i]; rw [hm]; omega
        rw [hi1, Nat.mod_eq_of_lt (by omega)]
      · have hj_last : j + 1 = F.length := by omega
        have hm : (j + 1) % F.length = 0 := by rw [hj_last, Nat.mod_self]
        have hi1 : i + 1 = F.length := by dsimp only [i]; rw [hm]; omega
        rw [hi1, Nat.mod_self]; omega
    have hpair : d = (listPairs F.reverse)[i]'(by rw [listPairs_length]; exact hi) := by
      rw [listPairs_getElem hi]
      refine Prod.ext ?_ ?_
      · rw [hsnd, List.getElem_reverse]
        have hidx : (j + 1) % F.length = F.length - 1 - i := by
          dsimp only [i]; have := Nat.mod_lt (j + 1) hpos; omega
        exact getElem_eq_of_eqM F (Nat.mod_lt _ hpos) hidx
      · dsimp only; rw [hfst, getElem_eq_of_eqM F.reverse (Nat.mod_lt _ hposR) hi_next,
        List.getElem_reverse]
        have hidx : j = F.length - 1 - (F.length - 1 - j) := by omega
        exact getElem_eq_of_eqM F hjF hidx
    rw [hpair]; exact List.getElem_mem _

theorem listPairs_reverse_nodup {F : List ℕ} (hnd : (listPairs F).Nodup) :
    (listPairs F.reverse).Nodup := by
  have hcard : (listPairs F.reverse).toFinset.card = (listPairs F.reverse).length := by
    have himg : (listPairs F.reverse).toFinset = (listPairs F).toFinset.image (fun d => (d.2, d.1))
      := by
      ext ⟨a, b⟩
      simp only [List.mem_toFinset, Finset.mem_image, listPairs_reverse_mem]
      constructor
      · intro h; exact ⟨(b, a), h, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, heq⟩; cases heq; exact hxy
    rw [himg, Finset.card_image_of_injective _ (fun ⟨a, b⟩ ⟨c, d⟩ h => by cases h; rfl)]
    rw [List.toFinset_card_of_nodup hnd, listPairs_length, listPairs_length, List.length_reverse]
  exact nodup_of_toFinset_card hcard

theorem listOfDarts_reverse_mem {L : fgraph ℕ} (hL : GoodList L) {d : ℕ × ℕ} :
    d ∈ listOfDarts (L.map List.reverse) ↔ d ∈ listOfDarts L := by
  constructor
  · intro hd
    obtain ⟨F', hF', hdF'⟩ := rxMemListDarts.mp hd
    obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hF'
    have hrev : (d.2, d.1) ∈ listPairs F := listPairs_reverse_mem.mp hdF'
    exact hL.2.2 (d.2, d.1) (rxMemListDarts.mpr ⟨F, hFL, hrev⟩)
  · intro hd
    have hrev : (d.2, d.1) ∈ listOfDarts L := hL.2.2 d hd
    obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp hrev
    exact rxMemListDarts.mpr ⟨F.reverse, List.mem_map_of_mem hFL, listPairs_reverse_mem.mpr hdF⟩

theorem goodList_reverse {L : fgraph ℕ} (hL : GoodList L) :
    GoodList (L.map List.reverse) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `(listOfDarts (L.map List.reverse)).Nodup`
    have hlen : (listOfDarts (L.map List.reverse)).length = (listOfDarts L).length := by
      simp only [listOfDarts, List.length_flatten, List.map_map]
      congr 1; ext F; simp [listPairs_length]
    have htf : (listOfDarts (L.map List.reverse)).toFinset = (listOfDarts L).toFinset := by
      ext d; simp [listOfDarts_reverse_mem hL]
    apply nodup_of_toFinset_card
    rw [htf, hlen, List.toFinset_card_of_nodup hL.1]
  · intro F' hF'
    obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hF'
    exact fun h => hL.2.1 F hFL (List.reverse_eq_nil_iff.mp h)
  · intro d hd
    exact (listOfDarts_reverse_mem hL).mpr (hL.2.2 d ((listOfDarts_reverse_mem hL).mp hd))

theorem allUniq_reverse {L : fgraph ℕ} (hUniq : AllUniq L) :
    AllUniq (L.map List.reverse) := by
  intro F' hF'
  obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hF'
  exact List.nodup_reverse.mpr (hUniq F hFL)

theorem HL_rev_darts {L : fgraph ℕ} (hL : GoodList L) :
    (HL (L.map List.reverse) (goodList_reverse hL)).darts = (HL L hL).darts := by
  ext d; simp [mem_darts_HL_iff, listOfDarts_reverse_mem hL]

theorem HL_rev_edgeMap {L : fgraph ℕ} (hL : GoodList L) :
    (HL (L.map List.reverse) (goodList_reverse hL)).edgeMap = (HL L hL).edgeMap := by
  apply Equiv.ext; intro d
  by_cases hd : d ∈ listOfDarts L
  · rw [edgeMap_HL (goodList_reverse hL) ((listOfDarts_reverse_mem hL).mpr hd), edgeMap_HL hL hd]
  · have hd1 : d ∉ (HL L hL).darts := by rwa [mem_darts_HL_iff hL]
    have hd2 : d ∉ (HL (L.map List.reverse) (goodList_reverse hL)).darts := by rwa [HL_rev_darts hL]
    rw [(HL (L.map List.reverse) (goodList_reverse hL)).edgeMap_permutes d hd2,
      (HL L hL).edgeMap_permutes d hd1]

theorem HL_rev_faceMap_apply {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) (d : ℕ × ℕ) :
    (HL (L.map List.reverse) (goodList_reverse hL)).faceMap d =
      (HL L hL).edgeMap ((HL L hL).faceMap.symm ((HL L hL).edgeMap d)) := by
  let hLr := goodList_reverse hL
  by_cases hd : d ∈ listOfDarts L
  · have hdR : d ∈ listOfDarts (L.map List.reverse) := (listOfDarts_reverse_mem hL).mpr hd
    have hedL : (d.2, d.1) ∈ listOfDarts L := hL.2.2 d hd
    obtain ⟨F, hFL, hedF⟩ := rxMemListDarts.mp hedL
    have hdFR : d ∈ listPairs F.reverse := listPairs_reverse_mem.mpr hedF
    have hFnd : F.Nodup := hUniq F hFL
    have hFRnd : F.reverse.Nodup := List.nodup_reverse.mpr hFnd
    have hFne : F ≠ [] := hL.2.1 F hFL
    have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hFne
    -- Locate `(d.2, d.1)` at index `j` in `listPairs F`!
    obtain ⟨j, hj_lp, hj_eq⟩ := List.mem_iff_getElem.mp hedF
    have hj : j < F.length := by rw [← listPairs_length]; exact hj_lp
    have hed_eq : (d.2, d.1) = (F[j]'hj, F[(j + 1) % F.length]'(Nat.mod_lt _ hpos)) :=
      hj_eq.symm.trans (listPairs_getElem hj)
    -- Compute `f⁻¹(e d)` in `L`: it's the previous pair `(F[(j + m - 1) % m], F[j])`!
    let jp : ℕ := (j + F.length - 1) % F.length
    have hjp : jp < F.length := Nat.mod_lt _ hpos
    have hjp_next : (jp + 1) % F.length = j := by
      dsimp only [jp]
      by_cases hj0 : j = 0
      · subst hj0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : F.length - 1 < F.length),
          Nat.sub_add_cancel hpos, Nat.mod_self]
      · have h1 : j + F.length - 1 = (j - 1) + F.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < F.length),
          show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
    have hprev_in : (F[jp]'hjp, F[j]'hj) ∈ listPairs F := by
      have := listPairs_getElem hjp
      rw [getElem_eq_of_eqM F (Nat.mod_lt _ hpos) hjp_next] at this
      rw [← this]; exact List.getElem_mem _
    have hprev_f : (HL L hL).faceMap (F[jp]'hjp, F[j]'hj) = (d.2, d.1) := by
      rw [faceMap_HL_of_mem_face hL hFL hprev_in]
      have hlp_nd : (listPairs F).Nodup := flatten_nodup_mem hL.1 (List.mem_map.mpr ⟨F, hFL, rfl⟩)
      have hidx_jp : (listPairs F).idxOf (F[jp]'hjp, F[j]'hj) = jp := by
        have h1 : (listPairs F)[jp]'(by rw [listPairs_length]; exact hjp) = (F[jp]'hjp, F[j]'hj) :=
          by
          rw [listPairs_getElem hjp, getElem_eq_of_eqM F (Nat.mod_lt _ hpos) hjp_next]
        rw [← h1, List.Nodup.idxOf_getElem hlp_nd]
      unfold nextEl
      rw [hidx_jp, listPairs_length]
      by_cases hlast : jp = F.length - 1
      · rw [ite_eq_left hlast, List.headD_eq_head?, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by rw [listPairs_length]; exact hpos)]
        dsimp only [Option.getD]
        have hj0 : j = 0 := by rw [← hjp_next, hlast, Nat.sub_add_cancel hpos, Nat.mod_self]
        rw [hed_eq, listPairs_getElem hpos]
        exact Prod.ext (getElem_eq_of_eqM F hpos hj0.symm)
          (getElem_eq_of_eqM F (Nat.mod_lt _ hpos) (by rw [hj0]))
      · rw [ite_eq_right hlast, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [listPairs_length]; omega)]
        dsimp only [Option.getD]
        have hjp1 : jp + 1 = j := by rw [← hjp_next, Nat.mod_eq_of_lt (by omega)]
        rw [hed_eq, listPairs_getElem (by omega : jp + 1 < F.length)]
        exact Prod.ext (getElem_eq_of_eqM F (by omega) hjp1)
          (getElem_eq_of_eqM F (Nat.mod_lt _ hpos) (by rw [hjp1]))
    have hfinv : (HL L hL).faceMap.symm ((HL L hL).edgeMap d) = (F[jp]'hjp, F[j]'hj) := by
      rw [edgeMap_HL hL hd]
      exact (HL L hL).faceMap.injective (by simpa using hprev_f.symm)
    have hrhs : (HL L hL).edgeMap ((HL L hL).faceMap.symm ((HL L hL).edgeMap d)) = (F[j]'hj,
      F[jp]'hjp) := by
      rw [hfinv, edgeMap_HL hL (rxMemListDarts.mpr ⟨F, hFL, hprev_in⟩)]
    -- Compute `f_rev d` directly in `F.reverse`:
    rw [hrhs, faceMap_HL_of_mem_face hLr (List.mem_map_of_mem hFL) hdFR]
    let i : ℕ := F.length - 1 - (j + 1) % F.length
    have hi : i < F.reverse.length := by simp; omega
    have hi_next : (i + 1) % F.reverse.length = F.length - 1 - j := by
      rw [List.length_reverse]
      by_cases hj1 : j + 1 < F.length
      · have hm : (j + 1) % F.length = j + 1 := Nat.mod_eq_of_lt hj1
        have hi1 : i + 1 = F.length - 1 - j := by dsimp only [i]; rw [hm]; omega
        rw [hi1, Nat.mod_eq_of_lt (by omega)]
      · have hj_last : j + 1 = F.length := by omega
        have hm : (j + 1) % F.length = 0 := by rw [hj_last, Nat.mod_self]
        have hi1 : i + 1 = F.length := by dsimp only [i]; rw [hm]; omega
        rw [hi1, Nat.mod_self]; omega
    have hi_next2 : ((i + 1) % F.reverse.length + 1) % F.reverse.length = F.length - 1 - jp := by
      rw [hi_next, List.length_reverse]
      by_cases hj0 : j = 0
      · subst hj0
        have hjp_val : jp = F.length - 1 := by
          dsimp only [jp]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.sub_zero, Nat.sub_add_cancel hpos, Nat.mod_self, hjp_val, Nat.sub_self]
      · have hjp_val : jp = j - 1 := by
          dsimp only [jp]
          have h1 : j + F.length - 1 = (j - 1) + F.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hjp_val, Nat.mod_eq_of_lt (by omega)]; omega
    have hd_at_i : (listPairs F.reverse)[i]'(by rw [listPairs_length]; exact hi) = d := by
      rw [listPairs_getElem hi]
      have hfst : d.1 = F[(j + 1) % F.length]'(Nat.mod_lt _ hpos) := by simpa using (congrArg
        Prod.snd hed_eq)
      have hsnd : d.2 = F[j]'hj := by simpa using (congrArg Prod.fst hed_eq)
      refine Prod.ext ?_ ?_
      · rw [hfst, List.getElem_reverse]
        have hidx : F.length - 1 - i = (j + 1) % F.length := by
          dsimp only [i]; have := Nat.mod_lt (j + 1) hpos; omega
        exact getElem_eq_of_eqM F (by omega) hidx
      · dsimp only; rw [hsnd, getElem_eq_of_eqM F.reverse (Nat.mod_lt _ (by simpa using hpos))
        hi_next, List.getElem_reverse]
        have hidx : F.length - 1 - (F.length - 1 - j) = j := by omega
        exact getElem_eq_of_eqM F (by omega) hidx
    have hlpR_nd : (listPairs F.reverse).Nodup :=
      flatten_nodup_mem hLr.1 (List.mem_map.mpr ⟨F.reverse, List.mem_map_of_mem hFL, rfl⟩)
    have hidx_i : (listPairs F.reverse).idxOf d = i := by
      rw [← hd_at_i, List.Nodup.idxOf_getElem hlpR_nd]
    unfold nextEl
    rw [hidx_i, listPairs_length]
    have hposR : 0 < F.reverse.length := by simpa using hpos
    have hres_idx : (if i = F.reverse.length - 1 then (listPairs F.reverse).headD d
        else (listPairs F.reverse).getD (i + 1) d) =
        (listPairs F.reverse)[(i + 1) % F.reverse.length]'(by rw [listPairs_length]; exact
          Nat.mod_lt _ hposR) := by
      by_cases hlast : i = F.reverse.length - 1
      · rw [ite_eq_left hlast, List.headD_eq_head?, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by rw [listPairs_length]; exact hposR)]
        dsimp only [Option.getD]
        have hm0 : (i + 1) % F.reverse.length = 0 := by rw [hlast, Nat.sub_add_cancel hposR,
          Nat.mod_self]
        exact getElem_eq_of_eqM (listPairs F.reverse) (by rw [listPairs_length]; exact hposR)
          hm0.symm
      · rw [ite_eq_right hlast, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [listPairs_length]; omega)]
        dsimp only [Option.getD]
        exact getElem_eq_of_eqM (listPairs F.reverse) (by rw [listPairs_length]; omega)
          (Nat.mod_eq_of_lt (by omega)).symm
    rw [hres_idx, listPairs_getElem (Nat.mod_lt _ hposR)]
    refine Prod.ext ?_ ?_
    · rw [getElem_eq_of_eqM F.reverse (Nat.mod_lt _ hposR) hi_next, List.getElem_reverse]
      have hidx : F.length - 1 - (F.length - 1 - j) = j := by omega
      exact getElem_eq_of_eqM F (by omega) hidx
    · dsimp only; rw [getElem_eq_of_eqM F.reverse (Nat.mod_lt _ hposR) hi_next2,
      List.getElem_reverse]
      have hidx : F.length - 1 - (F.length - 1 - jp) = jp := by omega
      exact getElem_eq_of_eqM F (by omega) hidx
  · have hd1 : d ∉ (HL L hL).darts := by rwa [mem_darts_HL_iff hL]
    have hd2 : d ∉ (HL (L.map List.reverse) (goodList_reverse hL)).darts := by rwa [HL_rev_darts hL]
    rw [(HL (L.map List.reverse) (goodList_reverse hL)).faceMap_permutes d hd2,
      (HL L hL).edgeMap_permutes d hd1, (HL L hL).faceMap_permutes.symm d hd1,
      (HL L hL).edgeMap_permutes d hd1]

theorem HL_rev_faceMap {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) :
    (HL (L.map List.reverse) (goodList_reverse hL)).faceMap =
      (HL L hL).edgeMap * (HL L hL).faceMap.symm * (HL L hL).edgeMap :=
  Equiv.ext fun d => HL_rev_faceMap_apply hL hUniq d

theorem HL_rev_nodeMap {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) :
    (HL (L.map List.reverse) (goodList_reverse hL)).nodeMap = (HL L hL).nodeMap.symm := by
  apply Equiv.ext; intro d
  let hLr := goodList_reverse hL
  have h1 := nodeMap_faceMap_eq_edgeMap_HL hLr ((HL (L.map List.reverse) hLr).faceMap.symm d)
  have h2 : (HL (L.map List.reverse) hLr).nodeMap d =
      (HL (L.map List.reverse) hLr).edgeMap ((HL (L.map List.reverse) hLr).faceMap.symm d) := by
    simpa using h1
  rw [h2, HL_rev_edgeMap hL, HL_rev_faceMap hL hUniq]
  have he_inv : (HL L hL).edgeMap.symm = (HL L hL).edgeMap := by
    apply Equiv.ext; intro x
    have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p x) (plain_HL hL)
    exact (HL L hL).edgeMap.injective (by simpa [Equiv.Perm.mul_apply] using hp.symm)
  have hfs : ((HL L hL).edgeMap * (HL L hL).faceMap.symm * (HL L hL).edgeMap).symm =
      (HL L hL).edgeMap * (HL L hL).faceMap * (HL L hL).edgeMap := by
    apply Equiv.ext; intro x
    apply ((HL L hL).edgeMap * (HL L hL).faceMap.symm * (HL L hL).edgeMap).injective
    rw [Equiv.apply_symm_apply]
    have hplain' : ∀ y, (HL L hL).edgeMap ((HL L hL).edgeMap y) = y := fun y => by
      have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p y) (plain_HL hL)
      simpa [Equiv.Perm.mul_apply] using hp
    simp [Equiv.Perm.mul_apply, hplain']
  rw [hfs]
  have hplain : ∀ x, (HL L hL).edgeMap ((HL L hL).edgeMap x) = x := fun x => by
    have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p x) (plain_HL hL)
    simpa [Equiv.Perm.mul_apply] using hp
  simp only [Equiv.Perm.mul_apply, hplain]
  exact (nodeMap_symm_eq_faceMap_edgeMap_HL hL d).symm

private theorem orbitMap_symm_eq {α : Type*} [DecidableEq α] {p : Equiv.Perm α} {S : Finset α}
    (hp : ∀ a, a ∉ S → p a = a) (x : α) :
    orbitMap p.symm x = orbitMap p x := by
  have hfin : (orbitMap p x).Finite := by
    by_cases hx : x ∈ S
    · refine S.finite_toSet.subset ?_
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simpa using hx
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_contra hnot; exact hnot ((p.injective (hp _ hnot)).symm ▸ ih)
    · have hsing : orbitMap p x = {x} := by
        ext y; simp only [orbitMap, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, rfl⟩
          induction n with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact hp x hx
        · rintro rfl; exact ⟨0, rfl⟩
      rw [hsing]; exact Set.finite_singleton x
  have hper : ∃ k > 0, (p ^ k) x = x := by
    obtain ⟨i, _, j, _, hij, heq⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => (p ^
      n) x)
      Set.infinite_univ (fun (n : ℕ) _ => (⟨n, rfl⟩ : (p ^ n) x ∈ orbitMap p x)) hfin
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, by omega, (p ^ i).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm
    · refine ⟨i - j, by omega, (p ^ j).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq
  obtain ⟨k, hkpos, hpk⟩ := hper
  have hsymm_in : ∀ n, (p.symm ^ n) x ∈ orbitMap p x := by
    intro n
    have hmod : ∃ m, (p ^ m) x = (p.symm ^ n) x := by
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ r ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨m + (k - 1), ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ← hm]
        apply p.injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
        have : m + (k - 1) + 1 = m + k := by omega
        rw [this, pow_add, Equiv.Perm.mul_apply, hpk]
    obtain ⟨m, hm⟩ := hmod; exact ⟨m, hm⟩
  have hp_in : ∀ n, (p ^ n) x ∈ orbitMap p.symm x := by
    intro n
    have hpks : (p.symm ^ k) x = x := by
      have hcancel : ∀ m y, (p ^ m) ((p.symm ^ m) y) = y := by
        intro m; induction m with
        | zero => intro y; rfl
        | succ r ih =>
          intro y; rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.apply_symm_apply, ih]
      apply (p ^ k).injective
      rw [hcancel k x, hpk]
    have hmod : ∃ m, (p.symm ^ m) x = (p ^ n) x := by
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ r ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨m + (k - 1), ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ← hm]
        apply p.symm.injective
        rw [Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
        have : m + (k - 1) + 1 = m + k := by omega
        rw [this, pow_add, Equiv.Perm.mul_apply, hpks]
    obtain ⟨m, hm⟩ := hmod; exact ⟨m, hm⟩
  ext y; constructor
  · rintro ⟨n, rfl⟩; exact hsymm_in n
  · rintro ⟨n, rfl⟩; exact hp_in n

theorem HL_rev_node_eq {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) (d : ℕ × ℕ) :
    (HL (L.map List.reverse) (goodList_reverse hL)).node d = (HL L hL).node d := by
  show orbitMap (HL (L.map List.reverse) (goodList_reverse hL)).nodeMap d = orbitMap (HL L
    hL).nodeMap d
  rw [HL_rev_nodeMap hL hUniq]
  exact orbitMap_symm_eq (HL L hL).nodeMap_permutes d

theorem HL_rev_face_eq {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) (d : ℕ × ℕ) :
    (HL (L.map List.reverse) (goodList_reverse hL)).face d =
      (HL L hL).edgeMap '' (HL L hL).face ((HL L hL).edgeMap d) := by
  show orbitMap (HL (L.map List.reverse) (goodList_reverse hL)).faceMap d = _
  rw [HL_rev_faceMap hL hUniq]
  have he_sq : ∀ x, (HL L hL).edgeMap ((HL L hL).edgeMap x) = x := fun x => by
    have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p x) (plain_HL hL)
    simpa [Equiv.Perm.mul_apply] using hp
  have hpow : ∀ n, (((HL L hL).edgeMap * (HL L hL).faceMap.symm * (HL L hL).edgeMap) ^ n) d =
      (HL L hL).edgeMap (((HL L hL).faceMap.symm ^ n) ((HL L hL).edgeMap d)) := by
    intro n; induction n with
    | zero => simp [he_sq]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp only [Equiv.Perm.mul_apply, he_sq]
  have horb : orbitMap ((HL L hL).edgeMap * (HL L hL).faceMap.symm * (HL L hL).edgeMap) d =
      (HL L hL).edgeMap '' orbitMap (HL L hL).faceMap.symm ((HL L hL).edgeMap d) := by
    ext y; constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, (hpow n).symm⟩
    · rintro ⟨z, ⟨n, rfl⟩, rfl⟩; exact ⟨n, hpow n⟩
  rw [horb, orbitMap_symm_eq (HL L hL).faceMap_permutes]
  rfl

theorem goodListNodesStatic_reverse {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    (hGN : GoodListNodesStatic L hL) :
    GoodListNodesStatic (L.map List.reverse) (goodList_reverse hL) := by
  have hnodeSet : (HL (L.map List.reverse) (goodList_reverse hL)).nodeSet = (HL L hL).nodeSet := by
    ext N; constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, HL_rev_darts hL ▸ hd, (HL_rev_node_eq hL hUniq d).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, (HL_rev_darts hL).symm ▸ hd, HL_rev_node_eq hL hUniq d⟩
  have hnodesEq : rxNodesOfListSet (L.map List.reverse) = rxNodesOfListSet L := by
    have hel : rxElementsOfList (L.map List.reverse) = rxElementsOfList L := by
      ext v; simp only [rxElementsOfList, Set.mem_ofPred_eq, rxListOfElements, List.mem_dedup,
        List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩; exact ⟨f, hf, List.mem_reverse.mp hv⟩
      · rintro ⟨f, hf, hv⟩; exact ⟨f.reverse, ⟨f, hf, rfl⟩, List.mem_reverse.mpr hv⟩
    have hfib : ∀ x : ℕ, {d : ℕ × ℕ | d ∈ rxListOfDarts (L.map List.reverse) ∧ d.1 = x} =
        {d : ℕ × ℕ | d ∈ rxListOfDarts L ∧ d.1 = x} := fun x => by
      ext d; exact and_congr_left fun _ => listOfDarts_reverse_mem hL
    unfold rxNodesOfListSet
    rw [hel]; exact congrArg (fun g => g '' rxElementsOfList L) (funext hfib)
  unfold GoodListNodesStatic rxGoodListNodes at hGN ⊢
  change (HL (L.map List.reverse) (goodList_reverse hL)).nodeSet = rxNodesOfListSet (L.map
    List.reverse)
  change (HL L hL).nodeSet = rxNodesOfListSet L at hGN
  rw [hnodeSet, hnodesEq]; exact hGN

private theorem combComponent_rev_eq {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) (x : ℕ ×
  ℕ) :
    (HL (L.map List.reverse) (goodList_reverse hL)).combComponent x = (HL L hL).combComponent x :=
      by
  let H1 := HL L hL
  let H2 := HL (L.map List.reverse) (goodList_reverse hL)
  have hcomp_trans : ∀ {A : Hypermap (ℕ × ℕ)} {a b c : ℕ × ℕ},
      b ∈ A.combComponent a → c ∈ A.combComponent b → c ∈ A.combComponent a := fun {A a b c} hab hbc
        => by
    have heq := A.combComponent_eq_of_mem hab
    exact heq ▸ hbc
  have hstep_e : ∀ {A : Hypermap (ℕ × ℕ)} (a : ℕ × ℕ), A.edgeMap a ∈ A.combComponent a := fun {A} a
    =>
    ⟨fun i => if i = 0 then a else A.edgeMap a, 1, rfl, rfl, ⟨trivial, Or.inl rfl⟩⟩
  have hstep_n : ∀ {A : Hypermap (ℕ × ℕ)} (a : ℕ × ℕ), A.nodeMap a ∈ A.combComponent a := fun {A} a
    =>
    ⟨fun i => if i = 0 then a else A.nodeMap a, 1, rfl, rfl, ⟨trivial, Or.inr (Or.inl rfl)⟩⟩
  have hstep_f : ∀ {A : Hypermap (ℕ × ℕ)} (a : ℕ × ℕ), A.faceMap a ∈ A.combComponent a := fun {A} a
    =>
    ⟨fun i => if i = 0 then a else A.faceMap a, 1, rfl, rfl, ⟨trivial, Or.inr (Or.inr rfl)⟩⟩
  have hnode_sub : ∀ {A : Hypermap (ℕ × ℕ)} {a y : ℕ × ℕ}, y ∈ A.node a → y ∈ A.combComponent a :=
    by
    intro A a y hy
    obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using A.mem_combComponent_self a
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcomp_trans ih (hstep_n _)
  have hface_sub : ∀ {A : Hypermap (ℕ × ℕ)} {a y : ℕ × ℕ}, y ∈ A.face a → y ∈ A.combComponent a :=
    by
    intro A a y hy
    obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using A.mem_combComponent_self a
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcomp_trans ih (hstep_f _)
  have hstep_12 : ∀ a, H2.edgeMap a ∈ H1.combComponent a ∧
      H2.nodeMap a ∈ H1.combComponent a ∧ H2.faceMap a ∈ H1.combComponent a := by
    intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [HL_rev_edgeMap hL]; exact hstep_e a
    · have hmem : H2.nodeMap a ∈ H1.node a := by
        rw [← HL_rev_node_eq hL hUniq a]; exact ⟨1, by simp [H2]⟩
      exact hnode_sub hmem
    · have hmem : H2.faceMap a ∈ H2.face a := ⟨1, by simp⟩
      rw [HL_rev_face_eq hL hUniq a] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      rw [← hze]
      exact hcomp_trans (hcomp_trans (hstep_e a) (hface_sub hz)) (hstep_e z)
  have hstep_21 : ∀ a, H1.edgeMap a ∈ H2.combComponent a ∧
      H1.nodeMap a ∈ H2.combComponent a ∧ H1.faceMap a ∈ H2.combComponent a := by
    intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [← HL_rev_edgeMap hL]; exact hstep_e a
    · have hmem : H1.nodeMap a ∈ H2.node a := by
        rw [HL_rev_node_eq hL hUniq a]; exact ⟨1, by simp [H1]⟩
      exact hnode_sub hmem
    · have he_sq : ∀ z, H1.edgeMap (H1.edgeMap z) = z := fun z => by
        have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p z) (plain_HL hL)
        simpa [Equiv.Perm.mul_apply] using hp
      have hmem : H1.edgeMap (H1.faceMap a) ∈ H2.face (H1.edgeMap a) := by
        rw [HL_rev_face_eq hL hUniq, he_sq]
        exact ⟨H1.faceMap a, ⟨1, by simp [H1]⟩, rfl⟩
      have h1 : H1.edgeMap a ∈ H2.combComponent a := by rw [← HL_rev_edgeMap hL]; exact hstep_e a
      have h2 : H1.edgeMap (H1.faceMap a) ∈ H2.combComponent (H1.edgeMap a) := hface_sub hmem
      have h3 : H1.edgeMap (H1.edgeMap (H1.faceMap a)) ∈ H2.combComponent (H1.edgeMap (H1.faceMap
        a)) := by
        rw [← HL_rev_edgeMap hL]; exact hstep_e _
      rw [he_sq] at h3
      exact hcomp_trans (hcomp_trans h1 h2) h3
  have hsub : ∀ {A B : Hypermap (ℕ × ℕ)},
      (∀ a, A.edgeMap a ∈ B.combComponent a ∧ A.nodeMap a ∈ B.combComponent a ∧ A.faceMap a ∈
        B.combComponent a) →
      A.combComponent x ⊆ B.combComponent x := by
    intro A B hst y hy
    obtain ⟨p, k, hp0, hpk, hp⟩ := hy
    have hind : ∀ i ≤ k, p i ∈ B.combComponent x := by
      intro i; induction i with
      | zero => intro _; rw [hp0]; exact B.mem_combComponent_self x
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have htr := ((A.isPath_succ p r).mp (A.isPath_mono hp hr)).2
        rcases htr with h | h | h
        · rw [h]; exact hcomp_trans hprev (hst (p r)).1
        · rw [h]; exact hcomp_trans hprev (hst (p r)).2.1
        · rw [h]; exact hcomp_trans hprev (hst (p r)).2.2
    rw [← hpk]; exact hind k le_rfl
  exact Set.Subset.antisymm (hsub hstep_12) (hsub hstep_21)

theorem staticIsRestricted_reverse {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL)) :
    StaticIsRestricted (HL (L.map List.reverse) (goodList_reverse hL)) := by
  let hLr := goodList_reverse hL
  let H1 := HL L hL
  let H2 := HL (L.map List.reverse) hLr
  have hdarts : H2.darts = H1.darts := HL_rev_darts hL
  have hnodes : H2.numberOfNodes = H1.numberOfNodes := by
    unfold Hypermap.numberOfNodes
    congr 1; ext N; constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hdarts ▸ hd, (HL_rev_node_eq hL hUniq d).symm⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hdarts.symm ▸ hd, HL_rev_node_eq hL hUniq d⟩
  have hedges : H2.numberOfEdges = H1.numberOfEdges := by
    unfold Hypermap.numberOfEdges
    congr 1; ext E; constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hdarts ▸ hd, by dsimp only [H1, H2, Hypermap.edge]; rw
      [HL_rev_edgeMap hL]⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hdarts.symm ▸ hd, by dsimp only [H1, H2, Hypermap.edge]; rw
      [HL_rev_edgeMap hL]⟩
  have hfaces : H2.numberOfFaces = H1.numberOfFaces := by
    unfold Hypermap.numberOfFaces
    have himg : H2.faceSet = (fun F : Set (ℕ × ℕ) => H1.edgeMap '' F) '' H1.faceSet := by
      ext S; constructor
      · rintro ⟨d, hd, rfl⟩
        rw [hdarts] at hd
        have hed : H1.edgeMap d ∈ H1.darts := H1.edgeMap_permutes.apply_mem hd
        exact ⟨H1.face (H1.edgeMap d), ⟨H1.edgeMap d, hed, rfl⟩, (HL_rev_face_eq hL hUniq d).symm⟩
      · rintro ⟨F, ⟨d, hd, rfl⟩, rfl⟩
        have hed : H1.edgeMap d ∈ H2.darts := hdarts ▸ H1.edgeMap_permutes.apply_mem hd
        have he_sq : H1.edgeMap (H1.edgeMap d) = d := by
          have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p d) (plain_HL hL)
          simpa [Equiv.Perm.mul_apply] using hp
        exact ⟨H1.edgeMap d, hed, by
          show H2.face (H1.edgeMap d) = H1.edgeMap '' H1.face d
          rw [HL_rev_face_eq hL hUniq, he_sq]⟩
    rw [himg]
    have hinj : Set.InjOn (fun F : Set (ℕ × ℕ) => H1.edgeMap '' F) H1.faceSet :=
      fun _ _ _ _ h => Set.image_injective.mpr H1.edgeMap.injective h
    exact hinj.ncard_image
  have hcomps : H2.numberOfComponents = H1.numberOfComponents := by
    unfold Hypermap.numberOfComponents
    congr 1; ext C; constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hdarts ▸ hd, (combComponent_rev_eq hL hUniq d).symm⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hdarts.symm ▸ hd, combComponent_rev_eq hL hUniq d⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdarts]; exact hRest.1
  · unfold Hypermap.Planar; rw [hnodes, hedges, hfaces, hdarts, hcomps]; exact hRest.2.1
  · unfold Hypermap.Plain; rw [HL_rev_edgeMap hL]; exact hRest.2.2.1
  · unfold Hypermap.Connected; rw [hcomps]; exact hRest.2.2.2.1
  · -- Simple: `H2.node d ∩ H2.face d = {d}`
    intro d hd
    have hdL : d ∈ listOfDarts L := (mem_darts_HL_iff hL).mp (hdarts ▸ hd)
    have hnd_d : d ∈ H2.node d := H2.mem_node_self d
    have hfd_d : d ∈ H2.face d := H2.mem_face_self d
    ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyn, hyf⟩
      rw [HL_rev_node_eq hL hUniq] at hyn
      rw [HL_rev_face_eq hL hUniq] at hyf
      have hy1 : y.1 = d.1 := node_fst_eq hL hGN hdL hyn
      obtain ⟨z, hzf, hze⟩ := hyf
      have hedL : (d.2, d.1) ∈ listOfDarts L := hL.2.2 d hdL
      obtain ⟨F, hFL, hedF⟩ := rxMemListDarts.mp hedL
      have hFnd : F.Nodup := hUniq F hFL
      rw [edgeMap_HL hL hdL, face_HL_eq_listPairs hL hFL hFnd hedF] at hzf
      have hzL : z ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, hzf⟩
      have hy_eq : y = (z.2, z.1) := by rw [← hze, edgeMap_HL hL hzL]
      have hz2 : z.2 = d.1 := by rw [← hy1, hy_eq]
      -- Both `z` and `(d.2, d.1)` lie in `listPairs F` with `.2 = d.1`; since `F.Nodup`, `z = (d.2,
      -- d.1)`!
      obtain ⟨i, hi_lp, hi_eq⟩ := List.mem_iff_getElem.mp hzf
      obtain ⟨j, hj_lp, hj_eq⟩ := List.mem_iff_getElem.mp hedF
      have hi : i < F.length := by rw [← listPairs_length]; exact hi_lp
      have hj : j < F.length := by rw [← listPairs_length]; exact hj_lp
      have hpos : 0 < F.length := by omega
      have hzi := hi_eq.symm.trans (listPairs_getElem hi)
      have hdj := hj_eq.symm.trans (listPairs_getElem hj)
      have h2_eq : F[(i + 1) % F.length]'(Nat.mod_lt _ hpos) = F[(j + 1) % F.length]'(Nat.mod_lt _
        hpos) := by
        have h1 : z.2 = F[(i + 1) % F.length]'(Nat.mod_lt _ hpos) := congrArg Prod.snd hzi
        have h2 : d.1 = F[(j + 1) % F.length]'(Nat.mod_lt _ hpos) := congrArg Prod.snd hdj
        rw [← h1, ← h2, hz2]
      have hmod_eq : (i + 1) % F.length = (j + 1) % F.length :=
        (List.Nodup.getElem_inj_iff hFnd).mp h2_eq
      have hij : i = j := by
        by_cases hi1 : i + 1 < F.length <;> by_cases hj1 : j + 1 < F.length
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod_eq; omega
        · rw [Nat.mod_eq_of_lt hi1, show j + 1 = F.length by omega, Nat.mod_self] at hmod_eq; omega
        · rw [show i + 1 = F.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod_eq; omega
        · omega
      have hzeq : z = (d.2, d.1) := by
        rw [hzi, hdj]
        exact Prod.ext (getElem_eq_of_eqM F hi hij)
          (getElem_eq_of_eqM F (Nat.mod_lt _ hpos) (by rw [hij]))
      rw [hy_eq, hzeq]
    · rintro rfl; exact ⟨hnd_d, hfd_d⟩
  · -- StaticIsNoDoubleJoins
    intro x y hx hyn heyn
    rw [hdarts] at hx
    have hyn' : y ∈ H1.node x := (HL_rev_node_eq hL hUniq x) ▸ hyn
    have heyn' : H1.edgeMap y ∈ H1.node (H1.edgeMap x) := by
      dsimp only [H1, H2] at heyn ⊢
      rw [← HL_rev_edgeMap hL, ← HL_rev_node_eq hL hUniq]; exact heyn
    exact hRest.2.2.2.2.2.1 x y hx hyn' heyn'
  · -- EdgeNondegenerate
    intro d hd; rw [HL_rev_edgeMap hL]; exact hRest.2.2.2.2.2.2.1 d (hdarts ▸ hd)
  · -- NodeNondegenerate
    intro d hd hfix
    have hfix1 : H1.nodeMap.symm d = d := (HL_rev_nodeMap hL hUniq) ▸ hfix
    have hfix' : H1.nodeMap d = d := by
      have := congrArg H1.nodeMap hfix1; simpa using this.symm
    exact hRest.2.2.2.2.2.2.2.1 d (hdarts ▸ hd) hfix'
  · -- `3 ≤ (H2.face d).ncard`
    intro d hd
    show 3 ≤ (H2.face d).ncard
    rw [HL_rev_face_eq hL hUniq, (Set.injOn_of_injective H1.edgeMap.injective).ncard_image]
    exact hRest.2.2.2.2.2.2.2.2 _ (H1.edgeMap_permutes.apply_mem (hdarts ▸ hd))

theorem tameTightS7_fgraph_reverse {L : fgraph ℕ} (ht : tameTightS7_fgraph L) :
    tameTightS7_fgraph (L.map List.reverse) := by
  have hverts_mem : ∀ v, v ∈ vertsF (L.map List.reverse) ↔ v ∈ vertsF L := fun v => by
    simp only [vertsF, List.mem_eraseDups, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩; exact ⟨f, hf, List.mem_reverse.mp hv⟩
    · rintro ⟨f, hf, hv⟩; exact ⟨f.reverse, ⟨f, hf, rfl⟩, List.mem_reverse.mpr hv⟩
  have hverts_len : (vertsF (L.map List.reverse)).length = (vertsF L).length := by
    have htf : (vertsF (L.map List.reverse)).toFinset = (vertsF L).toFinset := by
      ext v; simp [hverts_mem]
    have hnd : ∀ (xs : List ℕ), xs.eraseDups.Nodup := fun xs => by
      have hloop : ∀ (l acc : List ℕ), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup :=
        by
        intro l; induction l with
        | nil => intro acc hacc; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
        | cons a rest ih =>
          intro acc hacc; simp only [List.eraseDupsBy.loop]; split
          · exact ih acc hacc
          · rename_i hnot
            refine ih (a :: acc) (List.nodup_cons.mpr ⟨fun ha => ?_, hacc⟩)
            have htr : (acc.any fun x2 => a == x2) = true := List.any_eq_true.mpr ⟨a, ha,
              beq_self_eq_true a⟩
            rw [htr] at hnot; exact Bool.noConfusion hnot
      exact hloop xs [] List.nodup_nil
    have h1 := List.toFinset_card_of_nodup (hnd (L.map List.reverse).flatten)
    have h2 := List.toFinset_card_of_nodup (hnd L.flatten)
    change (vertsF (L.map List.reverse)).toFinset.card = (vertsF (L.map List.reverse)).length at h1
    change (vertsF L).toFinset.card = (vertsF L).length at h2
    rw [← h1, htf, h2]
  have hfacesAt : ∀ v, facesAtF (L.map List.reverse) v = (facesAtF L v).map List.reverse := fun v =>
    by
    unfold facesAtF
    rw [List.filter_map]
    congr 1; apply List.filter_congr; intro f _; simp [List.contains_eq_mem]
  have hfilt_len : ∀ v (p : ℕ → Bool),
      ((facesAtF (L.map List.reverse) v).filter fun f => p f.length).length =
        ((facesAtF L v).filter fun f => p f.length).length := fun v p => by
    rw [hfacesAt, List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro f _; simp [Function.comp]
  have hfilt_sum : ∀ v (w : List ℕ → ℕ) (p : ℕ → Bool),
      (((facesAtF (L.map List.reverse) v).filter fun f => p f.length).map (fun f => w
        f.reverse)).sum =
        (((facesAtF L v).filter fun f => p f.length).map w).sum := fun v w p => by
    rw [hfacesAt, List.filter_map, List.map_map]
    have h1 : (facesAtF L v).filter ((fun f : List ℕ => p f.length) ∘ List.reverse) =
        (facesAtF L v).filter (fun f => p f.length) := by congr 1; ext f; simp [Function.comp]
    rw [h1]; congr 1; ext f; simp [Function.comp]
  have htri : ∀ v, triF (L.map List.reverse) v = triF L v := fun v => hfilt_len v (fun n => Nat.beq
    n 3)
  have hquad : ∀ v, quadF (L.map List.reverse) v = quadF L v := fun v => hfilt_len v (fun n =>
    Nat.beq n 4)
  have hpent : ∀ v, pentF (L.map List.reverse) v = pentF L v := fun v => hfilt_len v (fun n =>
    Nat.beq n 5)
  have hhex : ∀ v, hexF (L.map List.reverse) v = hexF L v := fun v => hfilt_len v (fun n => Nat.beq
    n 6)
  have hexc : ∀ v, exceptF (L.map List.reverse) v = exceptF L v := fun v => hfilt_len v (fun n =>
    Nat.ble 5 n)
  have hdeg : ∀ v, degF (L.map List.reverse) v = degF L v := fun v => by simp [degF, hfacesAt]
  have hvtype : ∀ v, vertextypeF (L.map List.reverse) v = vertextypeF L v := fun v => by
    simp [vertextypeF, htri, hquad, hexc]
  obtain ⟨ht9, ht10, ht11a, ht11b, ht12, ⟨w, ⟨hA1, hA2, hA3, ⟨hT1, hT2⟩, ⟨hQ1, hQ2, hQ3⟩, hTot⟩,
    hSum⟩⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf; simpa using ht9 f0 hf0
  · unfold tame10F at ht10 ⊢; rw [hverts_len]; exact ht10
  · intro v hv; rw [hdeg]; exact ht11a v ((hverts_mem v).mp hv)
  · intro v hv; rw [hdeg]; exact ht11b v ((hverts_mem v).mp hv)
  · intro v hv h5; rw [hexc] at h5; rw [hdeg, hvtype]; exact ht12 v ((hverts_mem v).mp hv) h5
  · refine ⟨fun f => w f.reverse, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro f hf; obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf; simpa using hA1 f0 hf0
    · intro v hv he0; rw [hexc] at he0; rw [htri, hquad, hfacesAt, List.map_map]
      have hmap : ((facesAtF L v).map ((fun f => w f.reverse) ∘ List.reverse)) = (facesAtF L v).map
        w := by
        congr 1; ext f; simp [Function.comp]
      rw [hmap]; exact hA2 v ((hverts_mem v).mp hv) he0
    · intro v hv hty; rw [hvtype] at hty; rw [hfilt_sum v w (fun n => Nat.beq n 3)]; exact hA3 v
      ((hverts_mem v).mp hv) hty
    · intro v hv hty; rw [hvtype] at hty; rw [hfilt_sum v w (fun n => Nat.beq n 3)]; exact hT1 v
      ((hverts_mem v).mp hv) hty
    · intro v hv hty; rw [hvtype] at hty; rw [hfilt_sum v w (fun n => Nat.beq n 3)]; exact hT2 v
      ((hverts_mem v).mp hv) hty
    · intro v hv hty; rw [hvtype] at hty; rw [hfilt_sum v w (fun n => Nat.ble n 4)]; exact hQ1 v
      ((hverts_mem v).mp hv) hty
    · intro v hv hty; rw [hvtype] at hty; rw [hfilt_sum v w (fun n => Nat.ble n 4)]; exact hQ2 v
      ((hverts_mem v).mp hv) hty
    · intro v hv hty; rw [hvtype] at hty; rw [hfilt_sum v w (fun n => Nat.ble n 4)]; exact hQ3 v
      ((hverts_mem v).mp hv) hty
    · intro v hv; rw [htri, hquad, hpent, hhex, hfacesAt, List.map_map]
      have hmap : ((facesAtF L v).map ((fun f => w f.reverse) ∘ List.reverse)) = (facesAtF L v).map
        w := by
        congr 1; ext f; simp [Function.comp]
      rw [hmap]; exact hTot v ((hverts_mem v).mp hv)
    · rw [List.map_map]
      have hmap : (L.map ((fun f => w f.reverse) ∘ List.reverse)) = L.map w := by
        congr 1; ext f; simp [Function.comp]
      rw [hmap]; exact hSum

theorem iso_fgraph_reverse_left {L a : fgraph ℕ} (h : iso_fgraph (L.map List.reverse) a) :
    iso_fgraph L a := by
  have hrev : iso_fgraph L (L.map List.reverse) := by
    refine ⟨id, Or.inr ⟨⟨?_, ?_⟩, Set.injOn_id _⟩⟩
    · intro F hF
      exact ⟨F.reverse.reverse, ⟨F.reverse, List.mem_map_of_mem hF, rfl⟩, by simpa using cong_refl
        F⟩
    · rintro F' ⟨F0, hF0, rfl⟩
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hF0
      exact ⟨F, hFL, by simpa using cong_refl F⟩
  exact iso_fgraph_trans hrev h

/-! ## §2 Fast Pure-Kernel Primitives Soundness (`natNodupMaskLt`, `isPermOfRange`, `isRotEq`,
`checkFacesMap`) -/

theorem listLenAux_eq {α : Type} (l : List α) (acc : ℕ) :
    listLenAux l acc = acc + l.length := by
  induction l generalizing acc with
  | nil => simp [listLenAux]
  | cons _ xs ih => simp only [listLenAux, List.length_cons, ih]; omega

theorem revAcc_eq {α : Type} (l acc : List α) : revAcc l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => simp [revAcc]
  | cons x xs ih => simp [revAcc, ih]

theorem revFast_eq (l : List ℕ) : revFast l = l.reverse := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => rfl
  | a :: b :: c :: d :: e :: f :: g :: rest =>
    simp [revFast, revAcc_eq]

theorem appendFast_eq {α : Type} (a b : List α) : appendFast a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [appendFast, ih]

theorem dropFast_eq {α : Type} (n : ℕ) (l : List α) : dropFast n l = l.drop n := by
  induction n generalizing l with
  | zero => simp [dropFast]
  | succ k ih => cases l with | nil => rfl | cons _ xs => simp [dropFast, ih]

theorem takeFast_eq {α : Type} (n : ℕ) (l : List α) : takeFast n l = l.take n := by
  induction n generalizing l with
  | zero => simp [takeFast]
  | succ k ih => cases l with | nil => rfl | cons _ xs => simp [takeFast, ih]

theorem eraseIdxFast_eq {α : Type} (l : List α) (n : ℕ) : eraseIdxFast l n = l.eraseIdx n := by
  induction l generalizing n with
  | nil => simp [eraseIdxFast]
  | cons x xs ih => cases n with | zero => rfl | succ k => simp [eraseIdxFast, ih]

theorem listGetOpt_eq {α : Type} (l : List α) (n : ℕ) : listGetOpt l n = l[n]? := by
  induction l generalizing n with
  | nil => simp [listGetOpt]
  | cons x xs ih => cases n with | zero => rfl | succ k => simp [listGetOpt, ih]

theorem natGet_eq (l : List ℕ) (n : ℕ) : natGet l n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [natGet]
  | cons x xs ih => cases n with | zero => rfl | succ k => simp [natGet, ih]

theorem natContains_eq (x : ℕ) (l : List ℕ) : natContains x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [natContains]
  | cons y ys ih =>
    simp only [natContains, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · have hne : Nat.beq x y = false := by
        cases hb : Nat.beq x y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      rw [hne]; simpa [h] using ih

theorem listEqNat_eq (a b : List ℕ) : listEqNat a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [listEqNat]
  | cons x xs ih =>
    cases b with
    | nil => simp [listEqNat]
    | cons y ys =>
      simp only [listEqNat, List.cons.injEq]
      cases hb : Nat.beq x y
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        rintro ⟨rfl, _⟩; simp at hb
      · simp only [↓reduceIte, Nat.eq_of_beq_eq_true hb, ih, true_and]

theorem rotListFast_eq (k : ℕ) (xs : List ℕ) : rotListFast k xs = xs.rotate k := by
  induction k generalizing xs with
  | zero => simp [rotListFast]
  | succ k ih =>
    cases xs with
    | nil => simp [rotListFast]
    | cons x xs =>
      simp only [rotListFast, appendFast_eq, ih]
      rw [← List.rotate_cons_succ]

theorem rotFast_eq (k : ℕ) (xs : List ℕ) : rotFast k xs = xs.rotate k := by
  unfold rotFast
  split <;> first | exact rotListFast_eq _ _ | simp [List.rotate]

theorem isRotEq_sound {a b : List ℕ} (h : isRotEq a b = true) : cong a b := by
  unfold isRotEq at h
  rw [listLenAux_eq, listLenAux_eq, Nat.zero_add, Nat.zero_add] at h
  by_cases hlen : Nat.beq a.length b.length = true
  · rw [ite_eq_left hlen] at h
    by_cases h0 : Nat.beq a.length 0 = true
    · have ha0 : a.length = 0 := Nat.eq_of_beq_eq_true h0
      have hb0 : b.length = 0 := (Nat.eq_of_beq_eq_true hlen).symm.trans ha0
      rw [List.eq_nil_of_length_eq_zero ha0, List.eq_nil_of_length_eq_zero hb0]
      exact cong_refl []
    · rw [ite_eq_right h0] at h
      have haux : ∀ k, isRotEqAux a b k = true → ∃ r, a = b.rotate r := by
        intro k; induction k with
        | zero => simp [isRotEqAux]
        | succ k ih =>
          intro hk; unfold isRotEqAux at hk
          split at hk
          · rename_i heq; exact ⟨k, ((listEqNat_eq _ _).mp heq).trans (rotFast_eq k b)⟩
          · exact ih hk
      obtain ⟨r, hr⟩ := haux a.length h
      exact cong_sym ⟨r, hr⟩
  · rw [ite_eq_right hlen] at h; exact Bool.noConfusion h

theorem mapNatGet_eq (perm l : List ℕ) : mapNatGet perm l = l.map (natGet perm) := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [mapNatGet, ih]

private theorem testBit_add_pow2 {mask x y : ℕ} (h0 : (mask / 2 ^ x) % 2 = 0) :
    ((mask + 2 ^ x) / 2 ^ y) % 2 = if y = x then 1 else (mask / 2 ^ y) % 2 := by
  by_cases hyx : y = x
  · subst hyx; rw [ite_eq_left rfl]
    have hpos : 0 < 2 ^ y := Nat.pos_of_ne_zero (by positivity)
    rw [Nat.add_div_right _ hpos, Nat.add_mod, h0]
  · rw [ite_eq_right hyx]
    rcases Nat.lt_or_gt_of_ne hyx with hlt | hgt
    · -- `y < x`: `2 ^ x = 2 ^ y * (2 * 2 ^ (x - y - 1))`
      have hpow : 2 ^ x = 2 ^ y * (2 * 2 ^ (x - y - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ y := Nat.pos_of_ne_zero (by positivity)
      rw [hpow, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
    · -- `x < y`: since `(mask / 2^x) % 2 = 0`, adding `2^x` does not carry past bit `x`, so `(mask + 2^x) / 2^y = mask / 2^y`!
      have hdiv_eq : (mask + 2 ^ x) / 2 ^ y = mask / 2 ^ y := by
        have hpos_x : 0 < 2 ^ x := Nat.pos_of_ne_zero (by positivity)
        have hpow : 2 ^ y = 2 ^ x * (2 * 2 ^ (y - x - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [hpow]
        rw [← Nat.div_div_eq_div_mul (mask + 2 ^ x) (2 ^ x) (2 * 2 ^ (y - x - 1))]
        rw [← Nat.div_div_eq_div_mul mask (2 ^ x) (2 * 2 ^ (y - x - 1))]
        rw [Nat.add_div_right _ hpos_x]
        rw [← Nat.div_div_eq_div_mul (mask / 2 ^ x + 1) 2 (2 ^ (y - x - 1))]
        rw [← Nat.div_div_eq_div_mul (mask / 2 ^ x) 2 (2 ^ (y - x - 1))]
        have h2 : (mask / 2 ^ x + 1) / 2 = (mask / 2 ^ x) / 2 := by omega
        rw [h2]
      rw [hdiv_eq]

theorem natNodupMaskLt_sound {n mask : ℕ} {xs : List ℕ}
    (h : natNodupMaskLt n mask xs = true) :
    (∀ x ∈ xs, x < n ∧ (mask / 2 ^ x) % 2 = 0) ∧ xs.Nodup := by
  induction xs generalizing mask with
  | nil => exact ⟨fun _ hx => absurd hx (List.not_mem_nil), List.nodup_nil⟩
  | cons x rest ih =>
    unfold natNodupMaskLt at h
    split at h
    · exact Bool.noConfusion h
    · rename_i hlt
      dsimp only at h
      split at h
      · exact Bool.noConfusion h
      · rename_i hbit
        have hxlt : x < n := by
          by_contra hge
          have hble : Nat.ble n x = true := Nat.ble_eq.mpr (by omega)
          exact hlt hble
        have hpow_eq : pow2_16 x = 2 ^ x := by
          match x with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => norm_num
            [pow2_16]
          | k + 16 => simp [pow2_16]
        have hx0 : (mask / 2 ^ x) % 2 = 0 := by
          have hne1 : (mask / 2 ^ x) % 2 ≠ 1 := fun h1 => hbit (by
            show Nat.beq (Nat.mod (Nat.div mask (pow2_16 x)) 2) 1 = true
            rw [hpow_eq]; exact Nat.beq_eq.mpr h1)
          have hlt2 : (mask / 2 ^ x) % 2 < 2 := Nat.mod_lt _ (by omega)
          omega
        have hih_arg : natNodupMaskLt n (mask + 2 ^ x) rest = true := by
          rw [← hpow_eq]; exact h
        obtain ⟨hrest, hnd⟩ := ih hih_arg
        refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨fun hx_in => ?_, hnd⟩⟩
        · rcases List.mem_cons.mp hy with rfl | hyr
          · exact ⟨hxlt, hx0⟩
          · obtain ⟨hylt, hy0⟩ := hrest y hyr
            rw [testBit_add_pow2 hx0] at hy0
            by_cases hyx : y = x
            · rw [ite_eq_left hyx] at hy0; omega
            · rw [ite_eq_right hyx] at hy0; exact ⟨hylt, hy0⟩
        · have hx0' := (hrest x hx_in).2
          rw [testBit_add_pow2 hx0, ite_eq_left rfl] at hx0'; omega

theorem isPermOfRange_sound {xs : List ℕ} {n : ℕ} (h : isPermOfRange xs n = true) :
    xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, x < n) ∧ (∀ k < n, k ∈ xs) := by
  unfold isPermOfRange at h
  rw [Bool.and_eq_true, listLenAux_eq, Nat.zero_add] at h
  have hlen : xs.length = n := Nat.eq_of_beq_eq_true h.1
  obtain ⟨hmem, hnd⟩ := natNodupMaskLt_sound h.2
  have hlt : ∀ x ∈ xs, x < n := fun x hx => (hmem x hx).1
  have hsurj : ∀ k < n, k ∈ xs := by
    have hsub : xs.toFinset ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hcard : xs.toFinset.card = (Finset.range n).card := by
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro k hk
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hk)
  exact ⟨hlen, hnd, hlt, hsurj⟩

theorem listNodupNat_sound {xs : List ℕ} (h : listNodupNat xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    unfold listNodupNat at h
    split at h
    · exact Bool.noConfusion h
    · rename_i hnot
      refine List.nodup_cons.mpr ⟨fun hx => hnot ((natContains_eq x rest).mpr hx), ih h⟩

theorem checkFacesMap_sound {perm : List ℕ} {fs₁ fs₂ : List (List ℕ)} {fm : List ℕ} {mir : Bool}
    (hcheck : checkFacesMap perm fs₂ mir fs₁ fm = true) :
    ∃ hlen : fs₁.length = fm.length,
    ∀ i (hi : i < fs₁.length),
      ∃ (idx : ℕ) (hidx : idx < fs₂.length),
        fm[i]'(hlen ▸ hi) = idx ∧
        cong ((fs₁[i]'hi).map (natGet perm)) (if mir then (fs₂[idx]'hidx).reverse else
          fs₂[idx]'hidx) := by
  induction fs₁ generalizing fm with
  | nil =>
    cases fm with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons _ _ => simp [checkFacesMap] at hcheck
  | cons f₁ rest₁ ih =>
    cases fm with
    | nil => simp [checkFacesMap] at hcheck
    | cons idx restIdx =>
      unfold checkFacesMap at hcheck
      rw [listGetOpt_eq] at hcheck
      cases hget : fs₂[idx]? with
      | none => rw [hget] at hcheck; exact Bool.noConfusion hcheck
      | some f₂ =>
        rw [hget] at hcheck
        dsimp only at hcheck
        have hidx : idx < fs₂.length := (List.getElem?_eq_some_iff.mp hget).1
        have hf₂_eq : fs₂[idx]'hidx = f₂ := (List.getElem?_eq_some_iff.mp hget).2
        by_cases hrot : isRotEq (mapNatGet perm f₁) (if mir then revFast f₂ else f₂) = true
        · rw [ite_eq_left hrot] at hcheck
          obtain ⟨hlen_r, hrest⟩ := ih hcheck
          refine ⟨by simp [hlen_r], fun i hi => ?_⟩
          cases i with
          | zero =>
            refine ⟨idx, hidx, rfl, ?_⟩
            have hc := isRotEq_sound hrot
            rw [mapNatGet_eq] at hc
            cases mir <;> simpa [hf₂_eq, revFast_eq] using hc
          | succ k =>
            exact hrest k (by simp at hi; omega)
        · rw [ite_eq_right hrot] at hcheck; exact Bool.noConfusion hcheck

/-! ## §3 Soundness of `checkPeelIso` (`mir = false` and `mir = true`) & `checkArchLeaf` -/

private theorem list_sum_map_eq_of_bijection {α : Type*} (f : α → ℕ)
    {xs₁ xs₂ : List α} {fm : List ℕ}
    (hlen : xs₁.length = xs₂.length) (hfm_len : fm.length = xs₁.length)
    (hfm_nd : fm.Nodup) (hfm_lt : ∀ x ∈ fm, x < xs₁.length)
    (hmatch : ∀ (i : ℕ) (hi : i < xs₁.length) (hfm_i : i < fm.length) (hj : fm[i]'hfm_i <
        xs₂.length),
      f (xs₂[fm[i]'hfm_i]'hj) = f (xs₁[i]'hi)) :
    (xs₂.map f).sum = (xs₁.map f).sum := by
  have hlist_sum : ∀ (l : List α), (l.map f).sum = ∑ i : Fin l.length, f (l[i.val]'i.isLt) := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
      rfl
  rw [hlist_sum xs₁, hlist_sum xs₂]
  let eFin : Fin xs₁.length → Fin xs₂.length := fun i =>
    ⟨fm[i.val]'(by omega), by have := hfm_lt _ (List.getElem_mem (by omega : i.val < fm.length));
      omega⟩
  have hinj : Function.Injective eFin := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hfm_nd).mp (congrArg Fin.val hab))
  have hcard : Fintype.card (Fin xs₁.length) = Fintype.card (Fin xs₂.length) := by simp [hlen]
  have hbij := (Fintype.bijective_iff_injective_and_card eFin).mpr ⟨hinj, hcard⟩
  exact (Fintype.sum_bijective eFin hbij _ _ (fun i => (hmatch i.val i.isLt _ _).symm)).symm

private structure PeelIsoData (P₁ P₂ : PeelState) (perm fmF fmH : List ℕ) (mir : Bool) where
  hnv : P₁.nv = P₂.nv
  hperm_len : perm.length = P₁.nv
  hperm_nd : perm.Nodup
  hperm_lt : ∀ x ∈ perm, x < P₁.nv
  hperm_surj : ∀ k < P₁.nv, k ∈ perm
  hnf : P₁.finals.length = P₂.finals.length
  hfmF_len : fmF.length = P₁.finals.length
  hfmF_nd : fmF.Nodup
  hfmF_lt : ∀ x ∈ fmF, x < P₁.finals.length
  hfmF_surj : ∀ k < P₁.finals.length, k ∈ fmF
  hnh : P₁.holes.length = P₂.holes.length
  hfmH_len : fmH.length = P₁.holes.length
  hfmH_nd : fmH.Nodup
  hfmH_lt : ∀ x ∈ fmH, x < P₁.holes.length
  hfmH_surj : ∀ k < P₁.holes.length, k ∈ fmH
  hCF : ∀ i (hi : i < P₁.finals.length), ∃ (idx : ℕ) (hidx : idx < P₂.finals.length),
    fmF[i]'(hfmF_len.symm ▸ hi) = idx ∧
    cong ((P₁.finals[i]'hi).map (natGet perm)) (if mir then (P₂.finals[idx]'hidx).reverse else
      P₂.finals[idx]'hidx)
  hCH : ∀ i (hi : i < P₁.holes.length), ∃ (idx : ℕ) (hidx : idx < P₂.holes.length),
    fmH[i]'(hfmH_len.symm ▸ hi) = idx ∧
    cong ((P₁.holes[i]'hi).map (natGet perm)) (if mir then (P₂.holes[idx]'hidx).reverse else
      P₂.holes[idx]'hidx)

private theorem peelIsoData_of_check {P₁ P₂ : PeelState} {perm fmF fmH : List ℕ} {mir : Bool}
    (hiso : checkPeelIso P₁ P₂ perm fmF fmH mir = true) : PeelIsoData P₁ P₂ perm fmF fmH mir := by
  unfold checkPeelIso at hiso
  simp only [Bool.and_eq_true, listLenAux_eq, Nat.zero_add] at hiso
  obtain ⟨⟨⟨⟨⟨⟨⟨hnv_b, hperm_b⟩, hnf_b⟩, hfmF_b⟩, hnh_b⟩, hfmH_b⟩, hCF_b⟩, hCH_b⟩ := hiso
  obtain ⟨hperm_len, hperm_nd, hperm_lt, hperm_surj⟩ := isPermOfRange_sound hperm_b
  obtain ⟨hfmF_len, hfmF_nd, hfmF_lt, hfmF_surj⟩ := isPermOfRange_sound hfmF_b
  obtain ⟨hfmH_len, hfmH_nd, hfmH_lt, hfmH_surj⟩ := isPermOfRange_sound hfmH_b
  obtain ⟨_, hCF⟩ := checkFacesMap_sound hCF_b
  obtain ⟨_, hCH⟩ := checkFacesMap_sound hCH_b
  exact ⟨Nat.eq_of_beq_eq_true hnv_b, hperm_len, hperm_nd, hperm_lt, hperm_surj,
    Nat.eq_of_beq_eq_true hnf_b, hfmF_len, hfmF_nd, hfmF_lt, hfmF_surj,
    Nat.eq_of_beq_eq_true hnh_b, hfmH_len, hfmH_nd, hfmH_lt, hfmH_surj,
    fun i hi => by obtain ⟨idx, hidx, heq, hc⟩ := hCF i hi; exact ⟨idx, hidx, heq, hc⟩,
    fun i hi => by obtain ⟨idx, hidx, heq, hc⟩ := hCH i hi; exact ⟨idx, hidx, heq, hc⟩⟩

private theorem peelIso_face_corr {nv₁ : ℕ} {perm fm : List ℕ} {mir : Bool}
    {fs₁ fs₂ : List (List ℕ)} {φ : ℕ → ℕ}
    (hinv_left : ∀ v < nv₁, perm.idxOf (natGet perm v) = v)
    (hlen : fs₁.length = fs₂.length) (hfm_len : fm.length = fs₁.length)
    (hfm_surj : ∀ k < fs₁.length, k ∈ fm)
    (hCF : ∀ i (hi : i < fs₁.length), ∃ (idx : ℕ) (hidx : idx < fs₂.length),
      fm[i]'(hfm_len.symm ▸ hi) = idx ∧
      cong ((fs₁[i]'hi).map (natGet perm)) (if mir then (fs₂[idx]'hidx).reverse else fs₂[idx]'hidx))
    (hverts : ∀ f ∈ fs₁, ∀ v ∈ f, v < nv₁) :
    let φ' : ℕ → ℕ := fun u => φ (perm.idxOf u)
    (∀ i (hi : i < fs₁.length),
      ∃ (j : ℕ) (hj : j < fs₂.length), fm[i]'(by omega) = j ∧
        cong ((fs₁[i]'hi).map (natGet perm)) (if mir then (fs₂[j]'hj).reverse else fs₂[j]'hj) ∧
        cong ((fs₂[j]'hj).map φ') (if mir then ((fs₁[i]'hi).map φ).reverse else (fs₁[i]'hi).map φ))
          ∧
    (∀ j (hj : j < fs₂.length),
      ∃ (i : ℕ) (hi : i < fs₁.length), fm[i]'(by omega) = j ∧
        cong ((fs₁[i]'hi).map (natGet perm)) (if mir then (fs₂[j]'hj).reverse else fs₂[j]'hj) ∧
        cong ((fs₂[j]'hj).map φ') (if mir then ((fs₁[i]'hi).map φ).reverse else (fs₁[i]'hi).map φ))
          := by
  intro φ'
  have hcorr : ∀ i (hi : i < fs₁.length),
      ∃ (j : ℕ) (hj : j < fs₂.length), fm[i]'(by omega) = j ∧
        cong ((fs₁[i]'hi).map (natGet perm)) (if mir then (fs₂[j]'hj).reverse else fs₂[j]'hj) ∧
        cong ((fs₂[j]'hj).map φ') (if mir then ((fs₁[i]'hi).map φ).reverse else (fs₁[i]'hi).map φ)
          := by
    intro i hi
    obtain ⟨j, hj, hfm_eq, hcong⟩ := hCF i hi
    refine ⟨j, hj, hfm_eq, hcong, ?_⟩
    have hmap_eq : ((fs₁[i]'hi).map (natGet perm)).map φ' = (fs₁[i]'hi).map φ := by
      rw [List.map_map]; apply List.map_congr_left
      intro v hv
      simp only [Function.comp, φ', hinv_left v (hverts _ (List.getElem_mem hi) v hv)]
    cases mir
    · exact cong_sym (hmap_eq ▸ cong_map φ' hcong)
    · have h1 : cong ((fs₁[i]'hi).map φ) ((fs₂[j]'hj).map φ').reverse := by
        simpa [hmap_eq, List.map_reverse] using cong_map φ' hcong
      exact cong_sym (by simpa using list_cong_rev_iff.mpr h1)
  refine ⟨hcorr, fun j hj => ?_⟩
  obtain ⟨i, hi_fm, hi_eq⟩ := List.mem_iff_getElem.mp (hfm_surj j (by omega))
  have hi : i < fs₁.length := by omega
  obtain ⟨j', hj', hj'_eq, hc1, hc2⟩ := hcorr i hi
  have hjj : j' = j := hj'_eq.symm.trans hi_eq
  subst hjj; exact ⟨i, hi, hi_eq, hc1, hc2⟩

private theorem peelIso_darts_len_eq {fs₁ fs₂ : List (List ℕ)} {fm : List ℕ} {mir : Bool} {φ φ' : ℕ
  → ℕ}
    (hlen : fs₁.length = fs₂.length) (hfm_len : fm.length = fs₁.length)
    (hfm_nd : fm.Nodup) (hfm_lt : ∀ x ∈ fm, x < fs₁.length)
    (hcorr : ∀ i (hi : i < fs₁.length),
      ∃ (j : ℕ) (hj : j < fs₂.length), fm[i]'(by omega) = j ∧
        cong ((fs₂[j]'hj).map φ') (if mir then ((fs₁[i]'hi).map φ).reverse else (fs₁[i]'hi).map φ))
          :
    (fs₂.map (fun f => listPairs (f.map φ'))).flatten.length =
      (fs₁.map (fun f => listPairs (f.map φ))).flatten.length := by
  simp only [List.length_flatten, List.map_map]
  have hsimp : ∀ (fs : List (List ℕ)) (g : ℕ → ℕ),
      (List.map (List.length ∘ fun f => listPairs (List.map g f)) fs).sum = (fs.map List.length).sum
        := by
    intro fs g; congr 1; ext f; simp [Function.comp, listPairs_length]
  rw [hsimp, hsimp]
  exact list_sum_map_eq_of_bijection List.length hlen hfm_len hfm_nd hfm_lt fun i hi hfm_i hfm_lt_i
    => by
    obtain ⟨j, hj, hfm_eq, hc⟩ := hcorr i hi
    have hlen_c := (listPairs_cong_iff hc).2
    cases mir <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_reverse]
      at hlen_c
    · rw [getElem_eq_of_eqM fs₂ hfm_lt_i hfm_eq]; exact hlen_c
    · rw [getElem_eq_of_eqM fs₂ hfm_lt_i hfm_eq]; exact hlen_c

private theorem embeds_of_checkPeelIso_false {P₁ P₂ : PeelState} {perm fmF fmH : List ℕ}
    (hiso : checkPeelIso P₁ P₂ perm fmF fmH false = true)
    {L : fgraph ℕ} {hL : GoodList L} {φ : ℕ → ℕ} (hemb : Embeds P₁ L hL φ) :
    ∃ φ', Embeds P₂ L hL φ' := by
  have D := peelIsoData_of_check hiso
  have hnv := D.hnv; have hperm_len := D.hperm_len
  let invP : ℕ → ℕ := fun u => perm.idxOf u
  have hinv_left : ∀ v < P₁.nv, invP (natGet perm v) = v := fun v hv => by
    rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.Nodup.idxOf_getElem D.hperm_nd v (by omega)
  have hinv_lt : ∀ u < P₂.nv, invP u < P₁.nv := fun u hu =>
    hperm_len ▸ List.idxOf_lt_length_of_mem (D.hperm_surj u (by omega))
  have hinv_right : ∀ u < P₂.nv, natGet perm (invP u) = u := fun u hu => by
    have hlt : invP u < perm.length := List.idxOf_lt_length_of_mem (D.hperm_surj u (by omega))
    rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_idxOf hlt
  have hinv_inj : Set.InjOn invP {u | u < P₂.nv} := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [← hinv_right u₁ hu₁, ← hinv_right u₂ hu₂, heq]
  let φ' : ℕ → ℕ := fun u => φ (invP u)
  obtain ⟨hF_corr, hF_surj⟩ := peelIso_face_corr (mir := false) hinv_left
    D.hnf D.hfmF_len D.hfmF_surj D.hCF hemb.finals_verts
  obtain ⟨hH_corr, hH_surj⟩ := peelIso_face_corr (mir := false) hinv_left
    D.hnh D.hfmH_len D.hfmH_surj D.hCH hemb.holes_verts
  simp only [Bool.false_eq_true, ↓reduceIte] at hF_corr hF_surj hH_corr hH_surj
  have hPD_mem : ∀ d, d ∈ placedDarts P₂ φ' ↔ d ∈ placedDarts P₁ φ := fun d => by
    simp only [placedDarts, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f₂, hf₂, rfl⟩, hd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, _, hcong⟩ := hF_surj j hj
      exact ⟨_, ⟨P₁.finals[i]'hi, List.getElem_mem hi, rfl⟩, ((listPairs_cong_iff hcong).1 d).mp hd⟩
    · rintro ⟨_, ⟨f₁, hf₁, rfl⟩, hd⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf₁
      obtain ⟨j, hj, _, _, hcong⟩ := hF_corr i hi
      exact ⟨_, ⟨P₂.finals[j]'hj, List.getElem_mem hj, rfl⟩, ((listPairs_cong_iff hcong).1 d).mpr
        hd⟩
  have hHD_mem : ∀ d, d ∈ holeDarts P₂ φ' ↔ d ∈ holeDarts P₁ φ := fun d => by
    simp only [holeDarts, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨h₂, hh₂, rfl⟩, hd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh₂
      obtain ⟨i, hi, _, _, hcong⟩ := hH_surj j hj
      exact ⟨_, ⟨P₁.holes[i]'hi, List.getElem_mem hi, rfl⟩, ((listPairs_cong_iff hcong).1 d).mp hd⟩
    · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, hd⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh₁
      obtain ⟨j, hj, _, _, hcong⟩ := hH_corr i hi
      exact ⟨_, ⟨P₂.holes[j]'hj, List.getElem_mem hj, rfl⟩, ((listPairs_cong_iff hcong).1 d).mpr hd⟩
  have hPD_len : (placedDarts P₂ φ').length = (placedDarts P₁ φ).length :=
    peelIso_darts_len_eq (mir := false) D.hnf D.hfmF_len D.hfmF_nd D.hfmF_lt
      (fun i hi => by obtain ⟨j, hj, hm, _, hc⟩ := hF_corr i hi; exact ⟨j, hj, hm, hc⟩)
  have hHD_len : (holeDarts P₂ φ').length = (holeDarts P₁ φ).length :=
    peelIso_darts_len_eq (mir := false) D.hnh D.hfmH_len D.hfmH_nd D.hfmH_lt
      (fun i hi => by obtain ⟨j, hj, hm, _, hc⟩ := hH_corr i hi; exact ⟨j, hj, hm, hc⟩)
  refine ⟨φ', {
    inj := fun u₁ hu₁ u₂ hu₂ heq => hinv_inj hu₁ hu₂ (hemb.inj (hinv_lt u₁ hu₁) (hinv_lt u₂ hu₂)
      heq)
    finals_verts := fun f₂ hf₂ u hu => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, hc1, _⟩ := hF_surj j hj
      obtain ⟨r, hr⟩ := hc1
      rw [hr, List.mem_rotate, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      have hv_lt := hemb.finals_verts _ (List.getElem_mem hi) v hv
      have hget : natGet perm v = perm[v]'(by omega) := by
        rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]; exact D.hnv ▸ D.hperm_lt _ (List.getElem_mem (by omega))
    holes_verts := fun h₂ hh₂ u hu => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh₂
      obtain ⟨i, hi, _, hc1, _⟩ := hH_surj j hj
      obtain ⟨r, hr⟩ := hc1
      rw [hr, List.mem_rotate, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      have hv_lt := hemb.holes_verts _ (List.getElem_mem hi) v hv
      have hget : natGet perm v = perm[v]'(by omega) := by
        rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]; exact D.hnv ▸ D.hperm_lt _ (List.getElem_mem (by omega))
    finals_nodup := fun f₂ hf₂ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, hc1, _⟩ := hF_surj j hj
      obtain ⟨r, hr⟩ := hc1
      rw [hr, List.nodup_rotate]
      refine (hemb.finals_nodup _ (List.getElem_mem hi)).map_on ?_
      intro a ha b hb hab
      have ha_lt := hemb.finals_verts _ (List.getElem_mem hi) a ha
      have hb_lt := hemb.finals_verts _ (List.getElem_mem hi) b hb
      rw [← hinv_left a ha_lt, ← hinv_left b hb_lt, hab]
    finals_ne_nil := fun h => hemb.finals_ne_nil (List.eq_nil_of_length_eq_zero (by rw [D.hnf, h];
      rfl))
    finals_in_L := fun f₂ hf₂ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, _, hc2⟩ := hF_surj j hj
      obtain ⟨F, hFL, hFcong⟩ := hemb.finals_in_L _ (List.getElem_mem hi)
      exact ⟨F, hFL, cong_trans hc2 hFcong⟩
    finals_darts_nodup := by
      have htf : (placedDarts P₂ φ').toFinset = (placedDarts P₁ φ).toFinset := by
        ext d; simp [hPD_mem]
      exact nodup_of_toFinset_card (by rw [htf, hPD_len, List.toFinset_card_of_nodup
        hemb.finals_darts_nodup])
    holes_darts_nodup := by
      have htf : (holeDarts P₂ φ').toFinset = (holeDarts P₁ φ).toFinset := by
        ext d; simp [hHD_mem]
      exact nodup_of_toFinset_card (by rw [htf, hHD_len, List.toFinset_card_of_nodup
        hemb.holes_darts_nodup])
    holes_eq_bdry := fun d => by
      rw [hHD_mem d, hemb.holes_eq_bdry d, hPD_mem d, hPD_mem (d.2, d.1)]
    holes_valid := fun h₂ hh₂ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh₂
      obtain ⟨i, hi, _, _, hc2⟩ := hH_surj j hj
      have hhv1 : HoleValid L hL (placedDarts P₁ φ) ((P₁.holes[i]'hi).map φ) :=
        hemb.holes_valid _ (List.getElem_mem hi)
      have hhv2 : HoleValid L hL (placedDarts P₁ φ) ((P₂.holes[j]'hj).map φ') := by
        obtain ⟨r, hr⟩ := cong_sym hc2
        rw [hr]
        exact holeValid_rotate hhv1 r
      obtain ⟨hlen, hnd, hblk⟩ := hhv2
      refine ⟨hlen, hnd, fun k => ?_⟩
      obtain ⟨B, hB⟩ := hblk k
      exact ⟨B, ⟨hB.ne_nil, hB.nodup, hB.head_eq, hB.last_eq, hB.step, fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hB.in_rem x hx
        exact ⟨h1, fun hp => h2 ((hPD_mem x).mp hp), h3⟩⟩⟩
    verts_covered := fun u hu => by
      obtain ⟨d, hd, hd1⟩ := hemb.verts_covered (invP u) (hinv_lt u hu)
      exact ⟨d, (hPD_mem d).mpr hd, hd1⟩
    placed_conn := fun x hx y hy => by
      obtain ⟨p, k, hcont, hp0, hpk, hstay⟩ := hemb.placed_conn x ((hPD_mem x).mp hx) y ((hPD_mem
        y).mp hy)
      exact ⟨p, k, hcont, hp0, hpk, fun i hi => (hPD_mem (p i)).mpr (hstay i hi)⟩
  }⟩

/-- Helper: `HoleValid` reversal lemma: if `HoleValid L hL D₁ hc` and `D₂ ↔ e '' D₁` (with `D₁`
`f`-closed),
then `HoleValid L_rev hL_rev D₂ hc.reverse` via `B' := (B.map (HL L hL).nodeMap).reverse`! -/
private theorem holeValid_reverse {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    (hGN : GoodListNodesStatic L hL)
    {D₁ D₂ : List (ℕ × ℕ)} (hD_iff : ∀ d, d ∈ D₂ ↔ (d.2, d.1) ∈ D₁)
    (hD_fclosed : ∀ d ∈ listOfDarts L, (HL L hL).faceMap d ∈ D₁ ↔ d ∈ D₁)
    {hc : List ℕ} (hhv : HoleValid L hL D₁ hc) :
    HoleValid (L.map List.reverse) (goodList_reverse hL) D₂ hc.reverse := by
  let hLr := goodList_reverse hL
  obtain ⟨hm3, hnd, hblk⟩ := hhv
  refine ⟨by simpa using hm3, List.nodup_reverse.mpr hnd, fun i => ?_⟩
  let m := hc.length
  have hm_pos : 0 < m := by omega
  have hiR : i.val < m := by simpa [m] using i.isLt
  -- Corner `i` in `hc.reverse` corresponds to corner `j := m - 1 - i` in `hc`!
  let j : ℕ := m - 1 - i.val
  have hj : j < m := by omega
  have hrev_at : ∀ (k : ℕ) (hk : k < hc.reverse.length),
      hc.reverse[k]'hk = hc[m - 1 - k]'(by simp at hk; omega) := fun k hk => by
    simp [m]
  have hu_eq : hc.reverse[i.val]'i.isLt = hc[j]'hj := hrev_at i.val i.isLt
  have hprev_eq : hc.reverse[(i.val + hc.reverse.length - 1) % hc.reverse.length]'(Nat.mod_lt _ (by
    simpa using hm_pos)) =
      hc[(j + 1) % m]'(Nat.mod_lt _ hm_pos) := by
    refine (hrev_at _ _).trans ?_
    have hidx : m - 1 - (i.val + hc.reverse.length - 1) % hc.reverse.length = (j + 1) % m := by
      have hrlen : hc.reverse.length = m := List.length_reverse
      generalize hi_v : i.val = iv at hiR ⊢
      have hj_eq : j = m - 1 - iv := by simp [j, hi_v]
      rw [hrlen, hj_eq]
      by_cases hi0 : iv = 0
      · have hj_last : m - 1 - iv + 1 = m := by omega
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 - 0 + 1 = m by
          omega, Nat.mod_self]; omega
      · have h1 : iv + m - 1 = (iv - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : iv - 1 < m),
          Nat.mod_eq_of_lt (by omega : m - 1 - iv + 1 < m)]; omega
    exact getElem_eq_of_eqM hc (by omega) hidx
  have hnext_eq : hc.reverse[(i.val + 1) % hc.reverse.length]'(Nat.mod_lt _ (by simpa using hm_pos))
    =
      hc[(j + m - 1) % m]'(Nat.mod_lt _ hm_pos) := by
    refine (hrev_at _ _).trans ?_
    have hidx : m - 1 - (i.val + 1) % hc.reverse.length = (j + m - 1) % m := by
      have hrlen : hc.reverse.length = m := List.length_reverse
      generalize hi_v : i.val = iv at hiR ⊢
      have hj_eq : j = m - 1 - iv := by simp [j, hi_v]
      rw [hrlen, hj_eq]
      by_cases hil : iv + 1 = m
      · rw [hil, Nat.mod_self, show m - 1 - iv = 0 by omega, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : iv + 1 < m)]
        have h1 : m - 1 - iv + m - 1 = (m - 1 - iv - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - 1 - iv - 1 < m)]; omega
    exact getElem_eq_of_eqM hc (by omega) hidx
  obtain ⟨B, hB⟩ := hblk ⟨j, hj⟩
  let B' : List (ℕ × ℕ) := (B.map (HL L hL).nodeMap).reverse
  have hB'_len : B'.length = B.length := by simp [B']
  have hB'_ne : B' ≠ [] := by
    simp [B', hB.ne_nil]
  have hB_pos : 0 < B.length := List.length_pos_iff_ne_nil.mpr hB.ne_nil
  have he_sq : ∀ x, (HL L hL).edgeMap ((HL L hL).edgeMap x) = x := fun x => by
    have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p x) (plain_HL hL)
    simpa [Equiv.Perm.mul_apply] using hp
  refine ⟨B', {
    ne_nil := hB'_ne
    nodup := List.nodup_reverse.mpr (hB.nodup.map (HL L hL).nodeMap.injective)
    head_eq := by
      rw [List.head_eq_getElem_zero]
      have h0 : B'[0]'(by rw [hB'_len]; exact hB_pos) = (HL L hL).nodeMap (B.getLast hB.ne_nil) :=
        by
        simp only [B', List.getElem_reverse, List.length_map, Nat.sub_zero, List.getElem_map,
          List.getLast_eq_getElem]
      rw [h0, hB.last_eq, hu_eq, hprev_eq, HL_rev_faceMap_apply hL hUniq]
      have hdout_L : (hc[j]'hj, hc[(j + 1) % m]'(Nat.mod_lt _ hm_pos)) ∈ listOfDarts L :=
        (hB.in_rem _ (hB.last_eq ▸ List.getLast_mem hB.ne_nil)).1
      have hdin'_L : (hc[(j + 1) % m]'(Nat.mod_lt _ hm_pos), hc[j]'hj) ∈ listOfDarts L :=
        hL.2.2 _ hdout_L
      rw [edgeMap_HL hL hdin'_L]
      have := nodeMap_faceMap_eq_edgeMap_HL hL ((HL L hL).faceMap.symm (hc[j]'hj, hc[(j + 1) %
        m]'(Nat.mod_lt _ hm_pos)))
      simpa using this
    last_eq := by
      rw [List.getLast_eq_getElem]
      have hlast : B'[B'.length - 1]'(by rw [hB'_len]; omega) = (HL L hL).nodeMap (B.head hB.ne_nil)
        := by
        simp only [B', List.length_reverse, List.length_map, List.getElem_reverse, List.getElem_map,
          List.head_eq_getElem_zero]
        congr 1; exact getElem_eq_of_eqM B (by omega) (Nat.sub_self (B.length - 1))
      rw [hlast, hB.head_eq, hu_eq, hnext_eq, nodeMap_faceMap_eq_edgeMap_HL hL]
      have hfb_L : (HL L hL).faceMap (hc[(j + m - 1) % m]'(Nat.mod_lt _ hm_pos), hc[j]'hj) ∈
        listOfDarts L :=
        (hB.in_rem _ (hB.head_eq ▸ List.head_mem hB.ne_nil)).1
      have hdin_L : (hc[(j + m - 1) % m]'(Nat.mod_lt _ hm_pos), hc[j]'hj) ∈ listOfDarts L := by
        by_contra hnot
        have hnotD : (hc[(j + m - 1) % m]'(Nat.mod_lt _ hm_pos), hc[j]'hj) ∉ (HL L hL).darts := by
          rwa [mem_darts_HL_iff hL]
        have hfix := (HL L hL).faceMap_permutes _ hnotD
        exact hnotD (hfix ▸ (mem_darts_HL_iff hL).mpr hfb_L)
      rw [edgeMap_HL hL hdin_L]
    step := fun k hk => by
      have hkB : k + 1 < B.length := by simpa [hB'_len] using hk
      rw [HL_rev_nodeMap hL hUniq, Equiv.symm_symm]
      simp only [B', List.getElem_reverse, List.length_map, List.getElem_map]
      have hidx : B.length - 1 - k = (B.length - 1 - (k + 1)) + 1 := by omega
      rw [getElem_eq_of_eqM B (by omega) hidx, hB.step (B.length - 1 - (k + 1)) (by omega)]
      simp
    in_rem := fun x hx => by
      simp only [B', List.mem_reverse, List.mem_map] at hx
      obtain ⟨b, hbB, rfl⟩ := hx
      obtain ⟨hbL, hbNot, hb1⟩ := hB.in_rem b hbB
      have hnbL : (HL L hL).nodeMap b ∈ listOfDarts L :=
        (mem_darts_HL_iff hL).mp ((HL L hL).nodeMap_permutes.apply_mem ((mem_darts_HL_iff hL).mpr
          hbL))
      have hnb1 : ((HL L hL).nodeMap b).1 = hc[j]'hj := by
        rw [← hb1]; exact node_fst_eq hL hGN hbL ⟨1, by simp⟩
      have hnb_not : (HL L hL).nodeMap b ∉ D₂ := by
        intro hmem
        have he_mem : (((HL L hL).nodeMap b).2, ((HL L hL).nodeMap b).1) ∈ D₁ := (hD_iff _).mp hmem
        have he_eq : (((HL L hL).nodeMap b).2, ((HL L hL).nodeMap b).1) = (HL L hL).faceMap.symm b
          := by
          rw [← edgeMap_HL hL hnbL]
          have h1 := nodeMap_faceMap_eq_edgeMap_HL hL ((HL L hL).faceMap.symm b)
          have h2 : (HL L hL).nodeMap b = (HL L hL).edgeMap ((HL L hL).faceMap.symm b) := by simpa
            using h1
          rw [h2, he_sq]
        rw [he_eq] at he_mem
        have hfinvL : (HL L hL).faceMap.symm b ∈ listOfDarts L :=
          (mem_darts_HL_iff hL).mp ((HL L hL).faceMap_permutes.symm.apply_mem ((mem_darts_HL_iff
            hL).mpr hbL))
        have hb_in : b ∈ D₁ := by
          have := (hD_fclosed _ hfinvL).mpr he_mem
          simpa using this
        exact hbNot hb_in
      exact ⟨(listOfDarts_reverse_mem hL).mpr hnbL, hnb_not, by rw [hu_eq]; exact hnb1⟩
  }⟩

/-- Mirror `placed_conn` transport: every contour step in `D₁` becomes a 3-step or `f_rev^{k-1}`
contour in `D₂`! -/
private theorem placed_conn_reverse {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    {D₁ D₂ : List (ℕ × ℕ)} (hD_iff : ∀ d, d ∈ D₂ ↔ (d.2, d.1) ∈ D₁)
    (hD_sub : ∀ d ∈ D₁, d ∈ listOfDarts L)
    (hD_fclosed : ∀ d ∈ listOfDarts L, (HL L hL).faceMap d ∈ D₁ ↔ d ∈ D₁)
    (hconn₁ : ∀ x ∈ D₁, ∀ y ∈ D₁,
      ∃ p k, (HL L hL).isContour p k ∧ p 0 = x ∧ p k = y ∧ ∀ i ≤ k, p i ∈ D₁) :
    ∀ x ∈ D₂, ∀ y ∈ D₂,
      ∃ p k, (HL (L.map List.reverse) (goodList_reverse hL)).isContour p k ∧
        p 0 = x ∧ p k = y ∧ ∀ i ≤ k, p i ∈ D₂ := by
  let H1 := HL L hL
  let H2 := HL (L.map List.reverse) (goodList_reverse hL)
  have he_sq : ∀ z, H1.edgeMap (H1.edgeMap z) = z := fun z => by
    have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p z) (plain_HL hL)
    simpa [Equiv.Perm.mul_apply] using hp
  have he_D2 : ∀ z ∈ D₁, H1.edgeMap z ∈ D₂ := fun z hz => by
    rw [edgeMap_HL hL (hD_sub z hz), hD_iff]; simpa using hz
  have hstep_f : ∀ z ∈ D₁, ∃ p k, H2.isContour p k ∧ p 0 = H1.edgeMap z ∧
      p k = H1.edgeMap (H1.faceMap z) ∧ ∀ i ≤ k, p i ∈ D₂ := by
    intro z hz
    have hzL : z ∈ listOfDarts L := hD_sub z hz
    obtain ⟨F, hFL, hzF⟩ := rxMemListDarts.mp hzL
    have hFnd := hUniq F hFL
    have hFne := hL.2.1 F hFL
    have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hFne
    -- `f_rev` has order `F.length` on `e z` and `f_rev(e(f z)) = e z`, so `f_rev^(F.length - 1)(e
    -- z) = e(f z)`!
    have hpow_f : ∀ n, (H2.faceMap ^ n) (H1.edgeMap z) = H1.edgeMap ((H1.faceMap.symm ^ n) z) := by
      intro n; induction n with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, HL_rev_faceMap_apply hL hUniq, he_sq,
          pow_succ', Equiv.Perm.mul_apply]
    have hpow_D1 : ∀ n, (H1.faceMap.symm ^ n) z ∈ D₁ := by
      intro n; induction n with
      | zero => simpa using hz
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hrL : (H1.faceMap.symm ^ r) z ∈ listOfDarts L := hD_sub _ ih
        have hprevL : H1.faceMap.symm ((H1.faceMap.symm ^ r) z) ∈ listOfDarts L :=
          (mem_darts_HL_iff hL).mp (H1.faceMap_permutes.symm.apply_mem ((mem_darts_HL_iff hL).mpr
            hrL))
        exact (hD_fclosed _ hprevL).mp (by simpa [H1] using ih)
    have hper : (H1.faceMap ^ F.length) z = z := by
      obtain ⟨j, hj_lp, hj_eq⟩ := List.mem_iff_getElem.mp hzF
      have hj : j < F.length := by rw [← listPairs_length]; exact hj_lp
      rw [← hj_eq, listPairs_getElem hj, pow_faceMap_of_face hL hFL hFnd hFne j F.length hj]
      refine Prod.ext (getElem_eq_of_eqM F _ (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]))
        (getElem_eq_of_eqM F _ (by rw [show j + F.length + 1 = (j + 1) + F.length by omega,
          Nat.add_mod_right]))
    have hper_s : (H1.faceMap.symm ^ F.length) z = z := by
      have hcancel : ∀ m y, (H1.faceMap ^ m) ((H1.faceMap.symm ^ m) y) = y := by
        intro m; induction m with
        | zero => intro y; rfl
        | succ r ih => intro y; rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.apply_symm_apply, ih]
      apply (H1.faceMap ^ F.length).injective; rw [hcancel F.length z, hper]
    refine ⟨fun i => (H2.faceMap ^ i) (H1.edgeMap z), F.length - 1, ?_, by simp, ?_, ?_⟩
    · exact isContour_of_forall fun i _ => Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply])
    · dsimp only; rw [hpow_f]; congr 1
      apply H1.faceMap.symm.injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, hper_s]; simp
    · intro i _; dsimp only; rw [hpow_f]; exact he_D2 _ (hpow_D1 i)
  have hstep_ninv : ∀ z ∈ D₁, H1.nodeMap.symm z ∈ D₁ →
      ∃ p k, H2.isContour p k ∧ p 0 = H1.edgeMap z ∧ p k = H1.edgeMap (H1.nodeMap.symm z) ∧ ∀ i ≤ k,
        p i ∈ D₂ := by
    intro z hz hnz
    -- `H1.nodeMap.symm z = H1.faceMap (H1.edgeMap z) ∈ D₁`, so `w := H1.edgeMap z ∈ D₁`!
    let w := H1.edgeMap z
    have hfw : H1.faceMap w = H1.nodeMap.symm z := (nodeMap_symm_eq_faceMap_edgeMap_HL hL z).symm
    have hfw_D1 : H1.faceMap w ∈ D₁ := hfw ▸ hnz
    have hfw_L : H1.faceMap w ∈ listOfDarts L := hD_sub _ hfw_D1
    have hw_L : w ∈ listOfDarts L := by
      by_contra hnot
      have hnotD : w ∉ H1.darts := by rwa [mem_darts_HL_iff hL]
      exact hnotD (H1.faceMap_permutes w hnotD ▸ (mem_darts_HL_iff hL).mpr hfw_L)
    have hw_D1 : w ∈ D₁ := (hD_fclosed w hw_L).mp hfw_D1
    obtain ⟨F, hFL, hwF⟩ := rxMemListDarts.mp hw_L
    have hFnd := hUniq F hFL
    have hFne := hL.2.1 F hFL
    have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hFne
    have hpow_D1 : ∀ n, (H1.faceMap.symm ^ n) w ∈ D₁ := by
      intro n; induction n with
      | zero => simpa using hw_D1
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hrL := hD_sub _ ih
        have hprevL : H1.faceMap.symm ((H1.faceMap.symm ^ r) w) ∈ listOfDarts L := by
          by_contra hnot
          have hnotD : H1.faceMap.symm ((H1.faceMap.symm ^ r) w) ∉ H1.darts := by rwa
            [mem_darts_HL_iff hL]
          have hfix := H1.faceMap_permutes _ hnotD
          rw [Equiv.apply_symm_apply] at hfix
          exact hnotD (hfix ▸ (mem_darts_HL_iff hL).mpr hrL)
        exact (hD_fclosed _ hprevL).mp (by simpa [H1] using ih)
    have hper : (H1.faceMap ^ F.length) w = w := by
      obtain ⟨j, hj_lp, hj_eq⟩ := List.mem_iff_getElem.mp hwF
      have hj : j < F.length := by rw [← listPairs_length]; exact hj_lp
      rw [← hj_eq, listPairs_getElem hj, pow_faceMap_of_face hL hFL hFnd hFne j F.length hj]
      refine Prod.ext (getElem_eq_of_eqM F _ (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]))
        (getElem_eq_of_eqM F _ (by rw [show j + F.length + 1 = (j + 1) + F.length by omega,
          Nat.add_mod_right]))
    have hper_s : (H1.faceMap.symm ^ F.length) w = w := by
      have hcancel : ∀ m y, (H1.faceMap ^ m) ((H1.faceMap.symm ^ m) y) = y := by
        intro m; induction m with
        | zero => intro y; rfl
        | succ r ih => intro y; rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.apply_symm_apply, ih]
      apply (H1.faceMap ^ F.length).injective; rw [hcancel F.length w, hper]
    -- `p 0 = w`, `p (i + 1) = H2.faceMap^i (H2.nodeMap.symm w) = e ((f⁻¹)^(i+1) w)`!
    let p : ℕ → ℕ × ℕ := fun i => if i = 0 then w else H1.edgeMap ((H1.faceMap.symm ^ i) w)
    refine ⟨p, 2 * F.length - 1, ?_, rfl, ?_, ?_⟩
    · refine isContour_of_forall fun i hi => ?_
      cases i with
      | zero =>
        right
        dsimp only [p, H1, H2]
        rw [ite_eq_left rfl, ite_eq_right (by omega), pow_one, HL_rev_nodeMap hL hUniq,
          Equiv.symm_symm]
        have := nodeMap_faceMap_eq_edgeMap_HL hL (H1.faceMap.symm w)
        simpa [H1] using this.symm
      | succ r =>
        left
        dsimp only [p, H1, H2]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), HL_rev_faceMap_apply hL hUniq, he_sq,
          pow_succ', Equiv.Perm.mul_apply]
    · simp only [p, show 2 * F.length - 1 ≠ 0 by omega, ↓reduceIte, ← hfw]
      congr 1
      apply H1.faceMap.symm.injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show 2 * F.length - 1 + 1 = F.length + F.length by
        omega,
        pow_add, Equiv.Perm.mul_apply, hper_s, hper_s, Equiv.symm_apply_apply]
    · intro i _
      cases i with
      | zero => exact he_D2 z hz
      | succ r => exact he_D2 _ (hpow_D1 (r + 1))
  intro x hx y hy
  have hx1 : (x.2, x.1) ∈ D₁ := (hD_iff x).mp hx
  have hy1 : (y.2, y.1) ∈ D₁ := (hD_iff y).mp hy
  have hx_eq : H1.edgeMap (x.2, x.1) = x := by rw [edgeMap_HL hL (hD_sub _ hx1)]
  have hy_eq : H1.edgeMap (y.2, y.1) = y := by rw [edgeMap_HL hL (hD_sub _ hy1)]
  obtain ⟨q, k, hq_cont, hq0, hqk, hq_stay⟩ := hconn₁ (x.2, x.1) hx1 (y.2, y.1) hy1
  have hind : ∀ m ≤ k, ∃ p len, H2.isContour p len ∧ p 0 = x ∧ p len = H1.edgeMap (q m) ∧ ∀ i ≤ len,
    p i ∈ D₂ := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun _ => x, 0, trivial, rfl, by rw [hq0, hx_eq], fun i hi => hx⟩
    | succ r ih =>
      intro hr
      obtain ⟨p1, l1, hc1, hp10, hp1l, hst1⟩ := ih (by omega)
      have hstep_r : H1.oneStepContour (q r) (q (r + 1)) := ((H1.isContour_succ q r).mp
        (H1.isContour_mono hq_cont hr)).2
      have hsub_step : ∃ p2 l2, H2.isContour p2 l2 ∧ p2 0 = H1.edgeMap (q r) ∧
          p2 l2 = H1.edgeMap (q (r + 1)) ∧ ∀ i ≤ l2, p2 i ∈ D₂ := by
        rcases hstep_r with hf | hni
        · rw [hf]; exact hstep_f (q r) (hq_stay r (by omega))
        · rw [hni]; exact hstep_ninv (q r) (hq_stay r (by omega)) (hni ▸ hq_stay (r + 1) hr)
      obtain ⟨p2, l2, hc2, hp20, hp2l, hst2⟩ := hsub_step
      let p : ℕ → ℕ × ℕ := fun i => if i ≤ l1 then p1 i else p2 (i - l1)
      refine ⟨p, l1 + l2, ?_, ?_, ?_, ?_⟩
      · refine isContour_of_forall fun i hi => ?_
        by_cases hlt : i < l1
        · have h1 : p i = p1 i := ite_eq_left (by omega)
          have h2 : p (i + 1) = p1 (i + 1) := ite_eq_left (by omega)
          rw [h1, h2]; exact ((H2.isContour_succ p1 i).mp (H2.isContour_mono hc1 (by omega))).2
        · by_cases heq : i = l1
          · have h1 : p i = p2 0 := by dsimp only [p]; rw [heq, ite_eq_left le_rfl, hp1l, ← hp20]
            have h2 : p (i + 1) = p2 1 := by
              dsimp only [p]; rw [heq, ite_eq_right (by omega), Nat.add_sub_cancel_left]
            rw [h1, h2]; exact ((H2.isContour_succ p2 0).mp (H2.isContour_mono hc2 (by omega))).2
          · have h1 : p i = p2 (i - l1) := ite_eq_right (by omega)
            have h2 : p (i + 1) = p2 (i - l1 + 1) := by
              dsimp only [p]; rw [ite_eq_right (by omega)]; congr 1; omega
            rw [h1, h2]; exact ((H2.isContour_succ p2 (i - l1)).mp (H2.isContour_mono hc2 (by
              omega))).2
      · dsimp only [p]; rw [ite_eq_left (Nat.zero_le _)]; exact hp10
      · dsimp only [p]
        by_cases hl2 : l2 = 0
        · subst hl2; rw [Nat.add_zero, ite_eq_left le_rfl, hp1l, ← hp20, hp2l]
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact hp2l
      · intro i hi
        dsimp only [p]; split
        · rename_i hle; exact hst1 i hle
        · rename_i hgt; exact hst2 (i - l1) (by omega)
  obtain ⟨p, len, hc, hp0, hpl, hst⟩ := hind k le_rfl
  exact ⟨p, len, hc, hp0, hpl.trans (by rw [hqk, hy_eq]), hst⟩

private theorem embeds_of_checkPeelIso_true {P₁ P₂ : PeelState} {perm fmF fmH : List ℕ}
    (hiso : checkPeelIso P₁ P₂ perm fmF fmH true = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    {φ : ℕ → ℕ} (hemb : Embeds P₁ L hL φ) :
    ∃ φ', Embeds P₂ (L.map List.reverse) (goodList_reverse hL) φ' := by
  have D := peelIsoData_of_check hiso
  have hnv := D.hnv; have hperm_len := D.hperm_len
  let invP : ℕ → ℕ := fun u => perm.idxOf u
  have hinv_left : ∀ v < P₁.nv, invP (natGet perm v) = v := fun v hv => by
    rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.Nodup.idxOf_getElem D.hperm_nd v (by omega)
  have hinv_lt : ∀ u < P₂.nv, invP u < P₁.nv := fun u hu =>
    hperm_len ▸ List.idxOf_lt_length_of_mem (D.hperm_surj u (by omega))
  have hinv_right : ∀ u < P₂.nv, natGet perm (invP u) = u := fun u hu => by
    have hlt : invP u < perm.length := List.idxOf_lt_length_of_mem (D.hperm_surj u (by omega))
    rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_idxOf hlt
  have hinv_inj : Set.InjOn invP {u | u < P₂.nv} := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [← hinv_right u₁ hu₁, ← hinv_right u₂ hu₂, heq]
  let φ' : ℕ → ℕ := fun u => φ (invP u)
  obtain ⟨hF_corr, hF_surj⟩ := peelIso_face_corr (mir := true) hinv_left
    D.hnf D.hfmF_len D.hfmF_surj D.hCF hemb.finals_verts
  obtain ⟨hH_corr, hH_surj⟩ := peelIso_face_corr (mir := true) hinv_left
    D.hnh D.hfmH_len D.hfmH_surj D.hCH hemb.holes_verts
  simp only [↓reduceIte] at hF_corr hF_surj hH_corr hH_surj
  have hPD_mem : ∀ d, d ∈ placedDarts P₂ φ' ↔ (d.2, d.1) ∈ placedDarts P₁ φ := fun d => by
    simp only [placedDarts, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f₂, hf₂, rfl⟩, hd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, _, hcong⟩ := hF_surj j hj
      exact ⟨_, ⟨P₁.finals[i]'hi, List.getElem_mem hi, rfl⟩,
        listPairs_reverse_mem.mp (((listPairs_cong_iff hcong).1 d).mp hd)⟩
    · rintro ⟨_, ⟨f₁, hf₁, rfl⟩, hd⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf₁
      obtain ⟨j, hj, _, _, hcong⟩ := hF_corr i hi
      exact ⟨_, ⟨P₂.finals[j]'hj, List.getElem_mem hj, rfl⟩,
        ((listPairs_cong_iff hcong).1 d).mpr (listPairs_reverse_mem.mpr hd)⟩
  have hHD_mem : ∀ d, d ∈ holeDarts P₂ φ' ↔ (d.2, d.1) ∈ holeDarts P₁ φ := fun d => by
    simp only [holeDarts, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨h₂, hh₂, rfl⟩, hd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh₂
      obtain ⟨i, hi, _, _, hcong⟩ := hH_surj j hj
      exact ⟨_, ⟨P₁.holes[i]'hi, List.getElem_mem hi, rfl⟩,
        listPairs_reverse_mem.mp (((listPairs_cong_iff hcong).1 d).mp hd)⟩
    · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, hd⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh₁
      obtain ⟨j, hj, _, _, hcong⟩ := hH_corr i hi
      exact ⟨_, ⟨P₂.holes[j]'hj, List.getElem_mem hj, rfl⟩,
        ((listPairs_cong_iff hcong).1 d).mpr (listPairs_reverse_mem.mpr hd)⟩
  have hPD_len : (placedDarts P₂ φ').length = (placedDarts P₁ φ).length :=
    peelIso_darts_len_eq (mir := true) D.hnf D.hfmF_len D.hfmF_nd D.hfmF_lt
      (fun i hi => by obtain ⟨j, hj, hm, _, hc⟩ := hF_corr i hi; exact ⟨j, hj, hm, hc⟩)
  have hHD_len : (holeDarts P₂ φ').length = (holeDarts P₁ φ).length :=
    peelIso_darts_len_eq (mir := true) D.hnh D.hfmH_len D.hfmH_nd D.hfmH_lt
      (fun i hi => by obtain ⟨j, hj, hm, _, hc⟩ := hH_corr i hi; exact ⟨j, hj, hm, hc⟩)
  have hPD_nd : (placedDarts P₂ φ').Nodup := by
    have himg : (placedDarts P₂ φ').toFinset = (placedDarts P₁ φ).toFinset.image (fun d => (d.2,
      d.1)) := by
      ext ⟨a, b⟩; simp only [List.mem_toFinset, Finset.mem_image, hPD_mem]
      constructor
      · intro h; exact ⟨(b, a), h, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, heq⟩; cases heq; exact hxy
    exact nodup_of_toFinset_card (by
      rw [himg, Finset.card_image_of_injective _ (fun ⟨a, b⟩ ⟨c, d⟩ h => by cases h; rfl),
        List.toFinset_card_of_nodup hemb.finals_darts_nodup, hPD_len])
  have hHD_nd : (holeDarts P₂ φ').Nodup := by
    have himg : (holeDarts P₂ φ').toFinset = (holeDarts P₁ φ).toFinset.image (fun d => (d.2, d.1))
      := by
      ext ⟨a, b⟩; simp only [List.mem_toFinset, Finset.mem_image, hHD_mem]
      constructor
      · intro h; exact ⟨(b, a), h, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, heq⟩; cases heq; exact hxy
    exact nodup_of_toFinset_card (by
      rw [himg, Finset.card_image_of_injective _ (fun ⟨a, b⟩ ⟨c, d⟩ h => by cases h; rfl),
        List.toFinset_card_of_nodup hemb.holes_darts_nodup, hHD_len])
  refine ⟨φ', {
    inj := fun u₁ hu₁ u₂ hu₂ heq => hinv_inj hu₁ hu₂ (hemb.inj (hinv_lt u₁ hu₁) (hinv_lt u₂ hu₂)
      heq)
    finals_verts := fun f₂ hf₂ u hu => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, hc1, _⟩ := hF_surj j hj
      obtain ⟨r, hr⟩ := hc1
      have hu' : u ∈ (P₂.finals[j]'hj).reverse := List.mem_reverse.mpr hu
      rw [hr, List.mem_rotate, List.mem_map] at hu'
      obtain ⟨v, hv, rfl⟩ := hu'
      have hv_lt := hemb.finals_verts _ (List.getElem_mem hi) v hv
      have hget : natGet perm v = perm[v]'(by omega) := by
        rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]; exact D.hnv ▸ D.hperm_lt _ (List.getElem_mem (by omega))
    holes_verts := fun h₂ hh₂ u hu => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh₂
      obtain ⟨i, hi, _, hc1, _⟩ := hH_surj j hj
      obtain ⟨r, hr⟩ := hc1
      have hu' : u ∈ (P₂.holes[j]'hj).reverse := List.mem_reverse.mpr hu
      rw [hr, List.mem_rotate, List.mem_map] at hu'
      obtain ⟨v, hv, rfl⟩ := hu'
      have hv_lt := hemb.holes_verts _ (List.getElem_mem hi) v hv
      have hget : natGet perm v = perm[v]'(by omega) := by
        rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]; exact D.hnv ▸ D.hperm_lt _ (List.getElem_mem (by omega))
    finals_nodup := fun f₂ hf₂ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, hc1, _⟩ := hF_surj j hj
      obtain ⟨r, hr⟩ := hc1
      rw [← List.nodup_reverse, hr, List.nodup_rotate]
      refine (hemb.finals_nodup _ (List.getElem_mem hi)).map_on ?_
      intro a ha b hb hab
      rw [← hinv_left a (hemb.finals_verts _ (List.getElem_mem hi) a ha),
        ← hinv_left b (hemb.finals_verts _ (List.getElem_mem hi) b hb), hab]
    finals_ne_nil := fun h => hemb.finals_ne_nil (List.eq_nil_of_length_eq_zero (by rw [D.hnf, h];
      rfl))
    finals_in_L := fun f₂ hf₂ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      obtain ⟨i, hi, _, _, hc2⟩ := hF_surj j hj
      obtain ⟨F, hFL, hFcong⟩ := hemb.finals_in_L _ (List.getElem_mem hi)
      exact ⟨F.reverse, List.mem_map_of_mem hFL, cong_trans hc2 (list_cong_rev_iff.mpr hFcong)⟩
    finals_darts_nodup := hPD_nd
    holes_darts_nodup := hHD_nd
    holes_eq_bdry := fun d => by
      rw [hHD_mem d, hemb.holes_eq_bdry (d.2, d.1), listOfDarts_reverse_mem hL, hPD_mem d, hPD_mem
        (d.2, d.1)]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hL.2.2 _ h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨hL.2.2 _ h1, h2, h3⟩⟩
    holes_valid := fun h₂ hh₂ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh₂
      obtain ⟨i, hi, _, _, hc2⟩ := hH_surj j hj
      have hhv1 : HoleValid (L.map List.reverse) (goodList_reverse hL) (placedDarts P₂ φ')
          ((P₁.holes[i]'hi).map φ).reverse :=
        holeValid_reverse hL hUniq hGN hPD_mem (fun d hd => placedDarts_faceMap_iff hUniq hemb hd)
          (hemb.holes_valid _ (List.getElem_mem hi))
      obtain ⟨r, hr⟩ := cong_sym hc2
      rw [hr]; exact holeValid_rotate hhv1 r
    verts_covered := fun u hu => by
      obtain ⟨d, hd, hd1⟩ := hemb.verts_covered (invP u) (hinv_lt u hu)
      have hdL := placedDarts_subset_listOfDarts hemb hd
      have hfinvL : (HL L hL).faceMap.symm d ∈ listOfDarts L :=
        (mem_darts_HL_iff hL).mp ((HL L hL).faceMap_permutes.symm.apply_mem ((mem_darts_HL_iff
          hL).mpr hdL))
      have hfinv_in : (HL L hL).faceMap.symm d ∈ placedDarts P₁ φ :=
        (placedDarts_faceMap_iff hUniq hemb hfinvL).mp (by simpa using hd)
      have hnd_eq : (HL L hL).nodeMap d = (HL L hL).edgeMap ((HL L hL).faceMap.symm d) := by
        have := nodeMap_faceMap_eq_edgeMap_HL hL ((HL L hL).faceMap.symm d); simpa using this
      have hnd_in : (HL L hL).nodeMap d ∈ placedDarts P₂ φ' := by
        rw [hnd_eq, edgeMap_HL hL hfinvL, hPD_mem]; simpa using hfinv_in
      exact ⟨(HL L hL).nodeMap d, hnd_in, (node_fst_eq hL hGN hdL ⟨1, by simp⟩).trans hd1⟩
    placed_conn := placed_conn_reverse hL hUniq hPD_mem
      (fun d hd => placedDarts_subset_listOfDarts hemb hd)
      (fun d hd => placedDarts_faceMap_iff hUniq hemb hd) hemb.placed_conn
  }⟩

theorem embeds_of_checkPeelIso {P₁ P₂ : PeelState} {perm fmF fmH : List ℕ} {mir : Bool}
    (hiso : checkPeelIso P₁ P₂ perm fmF fmH mir = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    {φ : ℕ → ℕ} (hemb : Embeds P₁ L hL φ) :
    (mir = false ∧ ∃ φ', Embeds P₂ L hL φ') ∨
    (mir = true ∧ ∃ φ', Embeds P₂ (L.map List.reverse) (goodList_reverse hL) φ') := by
  cases mir
  · exact Or.inl ⟨rfl, embeds_of_checkPeelIso_false hiso hemb⟩
  · exact Or.inr ⟨rfl, embeds_of_checkPeelIso_true hiso hUniq hGN hemb⟩

/-- Soundness of `checkArchLeaf`: produces `a ∈ arch` with `iso_fgraph L a`! -/
theorem iso_fgraph_of_checkArchLeaf {arch : ArchTree} {archDepth : ℕ} {P : PeelState}
    {archIdx : ℕ} {perm fmF : List ℕ} {mir : Bool}
    (hcheck : checkArchLeaf arch archDepth P archIdx perm fmF mir = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    ∃ a, arch.getAt archDepth archIdx = some a ∧ iso_fgraph L a := by
  unfold checkArchLeaf at hcheck
  cases hholes : P.holes with
  | cons _ _ => rw [hholes] at hcheck; exact Bool.noConfusion hcheck
  | nil =>
    rw [hholes] at hcheck
    cases hget : arch.getAt archDepth archIdx with
    | none => rw [hget] at hcheck; exact Bool.noConfusion hcheck
    | some a =>
      rw [hget] at hcheck
      simp only [Bool.and_eq_true, listLenAux_eq, Nat.zero_add] at hcheck
      obtain ⟨⟨⟨⟨hplen_b, hpnd_b⟩, hflen_b⟩, hfm_b⟩, hCF_b⟩ := hcheck
      have hplen : perm.length = P.nv := Nat.eq_of_beq_eq_true hplen_b
      have hpnd : perm.Nodup := listNodupNat_sound hpnd_b
      have hflen : P.finals.length = a.length := Nat.eq_of_beq_eq_true hflen_b
      obtain ⟨hfm_len, hfm_nd, hfm_lt, hfm_surj⟩ := isPermOfRange_sound hfm_b
      obtain ⟨_, hCF⟩ := checkFacesMap_sound hCF_b
      -- Step 1: `iso_fgraph P.finals a` via `natGet perm`!
      have hiso_Pa : iso_fgraph P.finals a := by
        have hinj : Set.InjOn (natGet perm) (⋃ F ∈ {F | F ∈ P.finals}, {v | v ∈ F}) := by
          intro v₁ hv₁ v₂ hv₂ heq
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv₁ hv₂
          obtain ⟨f₁, hf₁, hv₁f⟩ := hv₁
          obtain ⟨f₂, hf₂, hv₂f⟩ := hv₂
          have hv₁_lt : v₁ < perm.length := hplen ▸ hemb.finals_verts f₁ hf₁ v₁ hv₁f
          have hv₂_lt : v₂ < perm.length := hplen ▸ hemb.finals_verts f₂ hf₂ v₂ hv₂f
          rw [natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₁_lt,
              natGet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₂_lt] at heq
          exact (List.Nodup.getElem_inj_iff hpnd).mp heq
        cases mir
        · refine ⟨natGet perm, Or.inl ⟨⟨?_, ?_⟩, hinj⟩⟩
          · intro f hf
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
            obtain ⟨idx, hidx, _, hc⟩ := hCF i hi
            exact ⟨a[idx]'hidx, List.getElem_mem hidx, by simpa using hc⟩
          · intro F hFa
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hFa
            obtain ⟨i, hi_fm, hi_eq⟩ := List.mem_iff_getElem.mp (hfm_surj idx (by omega))
            obtain ⟨idx', hidx', hidx'_eq, hc⟩ := hCF i (by omega)
            have : idx' = idx := hidx'_eq.symm.trans hi_eq
            subst this
            exact ⟨P.finals[i]'(by omega), List.getElem_mem _, by simpa using hc⟩
        · refine ⟨natGet perm, Or.inr ⟨⟨?_, ?_⟩, hinj⟩⟩
          · intro f hf
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
            obtain ⟨idx, hidx, _, hc⟩ := hCF i hi
            exact ⟨(a[idx]'hidx).reverse, ⟨a[idx]'hidx, List.getElem_mem hidx, rfl⟩, by simpa using
              hc⟩
          · rintro F' ⟨F, hFa, rfl⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hFa
            obtain ⟨i, hi_fm, hi_eq⟩ := List.mem_iff_getElem.mp (hfm_surj idx (by omega))
            obtain ⟨idx', hidx', hidx'_eq, hc⟩ := hCF i (by omega)
            have : idx' = idx := hidx'_eq.symm.trans hi_eq
            subst this
            exact ⟨P.finals[i]'(by omega), List.getElem_mem _, by simpa using hc⟩
      -- Step 2: `iso_fgraph L P.finals` (symmetry of `embeds_holes_nil_iso`)!
      have hiso_PL : iso_fgraph P.finals L := embeds_holes_nil_iso hUniq hRest hemb hholes
      have hiso_LP : iso_fgraph L P.finals := by
        obtain ⟨ψ, hψ⟩ := hiso_PL
        -- Since `ψ` is injective on `V(P.finals)` and maps `V(P.finals)` onto `V(L)`, its inverse
        -- gives `iso_fgraph L P.finals`!
        have hsymm_pr : ∀ {A B : Fgraph ℕ} {g : ℕ → ℕ}, is_pr_Iso g A B → ∃ g', is_pr_Iso g' B A :=
          by
          intro A B g ⟨⟨hAB, hBA⟩, hinj⟩
          let VA := ⋃ F ∈ A, {v | v ∈ F}
          let g' : ℕ → ℕ := Function.invFunOn g VA
          have hg'_left : ∀ v ∈ VA, g' (g v) = v := fun v hv =>
            hinj (Function.invFunOn_mem (⟨v, hv, rfl⟩ : g v ∈ g '' VA)) hv
              (Function.invFunOn_eq (⟨v, hv, rfl⟩ : g v ∈ g '' VA))
          have hg'_right : ∀ w ∈ g '' VA, g (g' w) = w := fun w hw => Function.invFunOn_eq hw
          have hVB : (⋃ F ∈ B, {v | v ∈ F}) = g '' VA := (pr_Hom_pres_nodes ⟨hAB, hBA⟩).symm
          refine ⟨g', ⟨?_, ?_⟩, ?_⟩
          · intro F' hF'
            obtain ⟨F, hF, hc⟩ := hBA F' hF'
            have hmap : (F.map g).map g' = F := by
              rw [List.map_map]
              have : F.map (g' ∘ g) = F.map id := List.map_congr_left fun v hv =>
                hg'_left v (Set.mem_iUnion₂.mpr ⟨F, hF, hv⟩)
              simpa using this
            exact ⟨F, hF, hmap ▸ cong_map g' (cong_sym hc)⟩
          · intro F hF
            obtain ⟨F', hF', hc⟩ := hAB F hF
            have hmap : (F.map g).map g' = F := by
              rw [List.map_map]
              have : F.map (g' ∘ g) = F.map id := List.map_congr_left fun v hv =>
                hg'_left v (Set.mem_iUnion₂.mpr ⟨F, hF, hv⟩)
              simpa using this
            exact ⟨F', hF', hmap ▸ cong_map g' (cong_sym hc)⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            rw [hVB] at hw₁ hw₂
            rw [← hg'_right w₁ hw₁, ← hg'_right w₂ hw₂, heq]
        rcases hψ with hpr | hrev
        · obtain ⟨ψ', hψ'⟩ := hsymm_pr hpr
          exact ⟨ψ', Or.inl hψ'⟩
        · obtain ⟨ψ', hψ'⟩ := hsymm_pr hrev
          have hH : is_pr_Hom ψ' {F | F ∈ L} (List.reverse '' {F | F ∈ P.finals}) := by
            have := is_pr_Hom_rev hψ'.1
            rwa [reverse_image_reverse_image] at this
          have hinj' : Set.InjOn ψ' (⋃ F ∈ {F | F ∈ L}, {v | v ∈ F}) := by
            have h1 := hψ'.2
            rwa [biUnion_reverse_image] at h1
          exact ⟨ψ', Or.inr ⟨hH, hinj'⟩⟩
      exact ⟨a, rfl, iso_fgraph_trans hiso_LP hiso_Pa⟩

end Kepler.Graphs.StaticCert
