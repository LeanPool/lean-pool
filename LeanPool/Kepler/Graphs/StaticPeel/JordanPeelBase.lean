/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticPeel.FgraphExtract
public import LeanPool.Kepler.Graphs.StaticCert.Defs

/-!
# Jordan Peel Base

Kepler 2.0 Route B2 — Stage M3.2 Part 1: `StaticPeel` Embedding Invariant, Loop Builder,
Seed & Termination (`Kepler.Text.Tame.Static.JordanPeelBase`).

Imports ONLY `Kepler.Text.Tame.Static.FgraphExtract` and `Kepler.Graphs.StaticCert.Defs`
(zero banned imports!).

Provides:
- `HL` orbit/face/node/edge characterization on `hypermapOfListStatic L hL`
- `loopOfList`: builds a `Loop` from any cyclic `oneStepContour` list
- `cyclicArcBetween`: extracts the cyclic sub-contour between two distinct elements
- `BlockValid`, `HoleValid`, `Embeds P L hL φ`
- `holeLoop`: constructs `L_C : Loop (ℕ × ℕ)` for any hole in `Embeds`
- `staticPeel_seed`: proves `Embeds (seedState f0.length) L hL φ0`
- `embeds_holes_nil_iso`: proves `P.holes = [] → Embeds P L hL φ → iso_fgraph P.finals L`

True Standard Three: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.Tame.Static

open Kepler.Text (Hypermap Loop orbitMap
  mem_orbitMap_self orbitMap_finite orbitMap_subset_of_permutesOn orbit_cyclic
  card_orbit_le)
open Kepler.Text.Loop (IsInjList pathSupport mem_pathSupport)
open Kepler.Graphs (fgraph cong isoFgraph isIsoFaceSet isProperIso isProperHom)
open Kepler.Assembly (listPairs listOfDarts nextEl prevEl GoodList)
open Kepler.Graphs.StaticCert

private theorem getElem_eq_of_eq {α : Type*} {l : List α} {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

/-! ## §1 Basic `hypermapOfListStatic` Face/Node/Edge Lemmas -/

section ListHypermapFacts

variable {L : fgraph ℕ} (hL : GoodList L)

/-- Hypermap associated with a well-formed list of faces in the static peeling argument. -/
noncomputable abbrev HL (L : fgraph ℕ) (hL : GoodList L) : Hypermap (ℕ × ℕ) :=
  hypermapOfListStatic L hL

theorem mem_darts_HL_iff {d : ℕ × ℕ} : d ∈ (HL L hL).darts ↔ d ∈ listOfDarts L := by
  have h := darts_hypermapOfListG L hL
  constructor
  · intro hd
    have h' : d ∈ (↑(HL L hL).darts : Set (ℕ × ℕ)) := hd
    rw [h] at h'; exact h'
  · intro hd
    have h' : d ∈ (↑(HL L hL).darts : Set (ℕ × ℕ)) := by rw [h]; exact hd
    exact h'

theorem edgeMap_HL {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    (HL L hL).edgeMap d = (d.2, d.1) :=
  edgeMap_hypermapOfListG L hL ((mem_darts_HL_iff hL).mpr hd)

theorem faceMap_HL {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    (HL L hL).faceMap d = nextEl (rxFindFace L d) d :=
  faceMap_hypermapOfListG L hL ((mem_darts_HL_iff hL).mpr hd)

theorem nodeMap_HL {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    (HL L hL).nodeMap d = rxESwap (prevEl (rxFindFace L d) d) :=
  nodeMap_hypermapOfListG L hL ((mem_darts_HL_iff hL).mpr hd)

theorem plain_HL : (HL L hL).Plain := by
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hd : d ∈ listOfDarts L
  · rw [edgeMap_HL hL hd, edgeMap_HL hL (hL.2.2 d hd)]
  · have hnd : d ∉ (HL L hL).darts := fun h => hd ((mem_darts_HL_iff hL).mp h)
    rw [(HL L hL).edgeMap_permutes d hnd, (HL L hL).edgeMap_permutes d hnd]

theorem nodeMap_faceMap_eq_edgeMap_HL (d : ℕ × ℕ) :
    (HL L hL).nodeMap ((HL L hL).faceMap d) = (HL L hL).edgeMap d :=
  (edgeMap_apply_of_plain (HL L hL) (plain_HL hL) d).symm

theorem nodeMap_symm_eq_faceMap_edgeMap_HL (d : ℕ × ℕ) :
    (HL L hL).nodeMap.symm d = (HL L hL).faceMap ((HL L hL).edgeMap d) := by
  apply (HL L hL).nodeMap.injective
  rw [Equiv.apply_symm_apply, nodeMap_faceMap_eq_edgeMap_HL hL]
  have hp := congrArg (fun p : Equiv.Perm (ℕ × ℕ) => p d) (plain_HL hL)
  simpa [Equiv.Perm.mul_apply] using hp.symm

theorem faceMap_HL_of_mem_face {F : List ℕ} (hFL : F ∈ L) {d : ℕ × ℕ} (hd : d ∈ listPairs F) :
    (HL L hL).faceMap d = nextEl (listPairs F) d := by
  have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, hd⟩
  rw [faceMap_HL hL hdL, rxFindFace_eq_of_mem hL.1 hFL hd]

theorem nodeMap_HL_of_mem_face {F : List ℕ} (hFL : F ∈ L) {d : ℕ × ℕ} (hd : d ∈ listPairs F) :
    (HL L hL).nodeMap d = rxESwap (prevEl (listPairs F) d) := by
  have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, hd⟩
  rw [nodeMap_HL hL hdL, rxFindFace_eq_of_mem hL.1 hFL hd]

theorem listPairs_map_fst {α : Type*} (l : List α) : (listPairs l).map Prod.fst = l :=
  List.map_fst_zip (by cases l <;> simp)

theorem listPairs_set_ncard {L : fgraph ℕ} (hL : GoodList L) {f : List ℕ} (hf : f ∈ L) :
    ({d : ℕ × ℕ | d ∈ listPairs f}).ncard = f.length := by
  have hcoe : ({d : ℕ × ℕ | d ∈ listPairs f} : Set (ℕ × ℕ)) = ↑(listPairs f).toFinset := by
    ext x; simp
  have hnd : (listPairs f).Nodup :=
    flatten_nodup_mem hL.1 (List.mem_map.mpr ⟨f, hf, rfl⟩)
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, listPairs_length]

theorem listPairs_getElem {F : List ℕ} {i : ℕ} (hi : i < F.length) :
    (listPairs F)[i]'(by rw [listPairs_length]; exact hi) =
      (F[i]'hi, F[(i + 1) % F.length]'(Nat.mod_lt _ (by omega))) := by
  have h1 : i < (F.drop 1 ++ F.take 1).length := by cases F <;> simp at hi ⊢; omega
  have hpair : (listPairs F)[i]'(by rw [listPairs_length]; exact hi) =
      (F[i]'hi, (F.drop 1 ++ F.take 1)[i]'h1) := List.getElem_zip
  refine hpair.trans (Prod.ext rfl ?_)
  rcases Nat.lt_or_ge i (F.length - 1) with hlt | hge
  · have hd : i < (F.drop 1).length := by simp; omega
    rw [List.getElem_append_left hd, List.getElem_drop]
    exact getElem_eq_of_eq _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · have hd : (F.drop 1).length ≤ i := by simp; omega
    rw [List.getElem_append_right hd, List.getElem_take]
    exact getElem_eq_of_eq _ _ (by
      rw [show i + 1 = F.length by omega, Nat.mod_self]; simp; omega)

theorem pow_faceMap_of_face {F : List ℕ} (hFL : F ∈ L) (hnd : F.Nodup) (hne : F ≠ [])
    (i k : ℕ) (hi : i < F.length) :
    ((HL L hL).faceMap ^ k) (F[i]'hi, F[(i + 1) % F.length]'(Nat.mod_lt _ (by omega))) =
      (F[(i + k) % F.length]'(Nat.mod_lt _ (by omega)),
       F[(i + k + 1) % F.length]'(Nat.mod_lt _ (by omega))) := by
  have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero]
    exact Prod.ext (getElem_eq_of_eq _ _ (Nat.mod_eq_of_lt hi).symm) rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    set j := (i + k) % F.length
    have hj : j < F.length := Nat.mod_lt _ hpos
    have hmem : (F[j]'hj, F[(i + k + 1) % F.length]'(Nat.mod_lt _ hpos)) ∈ listPairs F := by
      have hmod : (j + 1) % F.length = (i + k + 1) % F.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq := listPairs_getElem hj
      rw [getElem_eq_of_eq _ (Nat.mod_lt _ hpos) hmod] at heq
      rw [← heq]; exact List.getElem_mem _
    rw [faceMap_HL_of_mem_face hL hFL hmem, nextElListPairsG hnd hmem]
    refine Prod.ext (getElem_eq_of_eq _ _ (by congr 1)) ?_
    have hj1 : (i + k + 1) % F.length < F.length := Nat.mod_lt _ hpos
    have hm2 : F[(i + k + 1) % F.length]'hj1 ∈ F := List.getElem_mem hj1
    rw [nextEl_eq_getD hm2]
    have hidx : F.idxOf (F[(i + k + 1) % F.length]'hj1) = (i + k + 1) % F.length :=
      List.Nodup.idxOf_getElem hnd _ hj1
    rw [hidx]
    have hlt2 : ((i + k + 1) % F.length + 1) % F.length < F.length := Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]
    exact getElem_eq_of_eq hlt2 (Nat.mod_lt _ hpos) (by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1)

theorem face_HL_eq_listPairs {F : List ℕ} (hFL : F ∈ L) (hnd : F.Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listPairs F) : (HL L hL).face d = {e | e ∈ listPairs F} := by
  have hne : F ≠ [] := hL.2.1 F hFL
  have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hd
  have hiF : i < F.length := by rw [← listPairs_length]; exact hi
  have hd_eq : d = (F[i]'hiF, F[(i + 1) % F.length]'(Nat.mod_lt _ hpos)) :=
    heq.symm.trans (listPairs_getElem hiF)
  ext e; constructor
  · rintro ⟨k, rfl⟩
    rw [hd_eq, pow_faceMap_of_face hL hFL hnd hne i k hiF]
    set j := (i + k) % F.length
    have hj : j < F.length := Nat.mod_lt _ hpos
    have hmod : (j + 1) % F.length = (i + k + 1) % F.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hlp := listPairs_getElem hj
    have hjPairs : j < (listPairs F).length := by
      rwa [listPairs_length]
    rw [show (F[j]'hj, F[(i + k + 1) % F.length]'(Nat.mod_lt _ hpos)) = (listPairs F)[j]'hjPairs by
      rw [hlp]
      exact Prod.ext rfl (getElem_eq_of_eq _ _ hmod.symm)]
    exact List.getElem_mem _
  · intro he
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
    have hjF : j < F.length := by rw [← listPairs_length]; exact hj
    have he_eq : e = (F[j]'hjF, F[(j + 1) % F.length]'(Nat.mod_lt _ hpos)) :=
      hje.symm.trans (listPairs_getElem hjF)
    refine ⟨(j + F.length - i) % F.length, ?_⟩
    rw [hd_eq, he_eq, pow_faceMap_of_face hL hFL hnd hne i _ hiF]
    have hmod : (i + (j + F.length - i) % F.length) % F.length = j := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i + (j + F.length - i) = j + F.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjF]
    have hmod2 : (i + (j + F.length - i) % F.length + 1) % F.length = (j + 1) % F.length := by
      rw [Nat.add_mod (i + _) 1, hmod, Nat.add_mod j 1, Nat.mod_eq_of_lt hjF]
    exact Prod.ext (getElem_eq_of_eq _ _ hmod) (getElem_eq_of_eq _ _ hmod2)

theorem node_HL_eq_fiber (hGN : GoodListNodesStatic L hL) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : (HL L hL).node d = {e | e ∈ listOfDarts L ∧ e.1 = d.1} := by
  have hmem : (HL L hL).node d ∈ (HL L hL).nodeSet :=
    ⟨d, (mem_darts_HL_iff hL).mpr hd, rfl⟩
  rw [hGN] at hmem
  obtain ⟨v, _, hv⟩ := hmem
  have hd_in : d ∈ (HL L hL).node d := (HL L hL).mem_node_self d
  rw [← hv] at hd_in
  have hvd : d.1 = v := hd_in.2
  rw [← hv, hvd]; rfl

theorem node_fst_eq (hGN : GoodListNodesStatic L hL) {d e : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) (he : e ∈ (HL L hL).node d) : e.1 = d.1 := by
  rw [node_HL_eq_fiber hL hGN hd] at he; exact he.2

theorem nodeMap_symm_fst (hGN : GoodListNodesStatic L hL) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : ((HL L hL).nodeMap.symm d).1 = d.1 := by
  have hm : (HL L hL).nodeMap.symm d ∈ (HL L hL).node d := by
    have h := (HL L hL).node_eq_of_mem (x := (HL L hL).nodeMap.symm d) (y := d) ⟨1, by simp⟩
    rw [← h]; exact (HL L hL).mem_node_self _
  exact node_fst_eq hL hGN hd hm

theorem listPairs_rotate (a : List ℕ) (n : ℕ) : listPairs (a.rotate n) = (listPairs a).rotate n :=
  by
  by_cases ha : a = []
  · subst ha; simp [listPairs]
  have hpos : 0 < a.length := List.length_pos_iff_ne_nil.mpr ha
  apply List.ext_getElem (by simp [listPairs_length])
  intro j hj1 hj2
  have hjR : j < (a.rotate n).length := by rwa [← listPairs_length]
  have hjA : (j + n) % a.length < a.length := Nat.mod_lt _ hpos
  rw [listPairs_getElem hjR, List.getElem_rotate, List.getElem_rotate]
  conv_rhs => rw [List.getElem_rotate]; simp only [listPairs_length]; rw [listPairs_getElem hjA]
  refine Prod.ext rfl (getElem_eq_of_eq _ _ ?_)
  rw [List.length_rotate]
  simp only [Nat.mod_add_mod]
  congr 1; omega

theorem listPairs_cong_iff {a b : List ℕ} (hc : cong a b) :
    (∀ d, d ∈ listPairs a ↔ d ∈ listPairs b) ∧ a.length = b.length := by
  obtain ⟨n, rfl⟩ := hc
  refine ⟨fun d => ?_, (List.length_rotate a n).symm⟩
  rw [listPairs_rotate]
  exact List.mem_rotate.symm

end ListHypermapFacts

/-! ## §2 `loopOfList` & `cyclicArcBetween` -/

section LoopBuilders

variable {α : Type*} [DecidableEq α]

/-- A cyclic contour list: nonempty, `Nodup`, and every consecutive pair (wrapping around)
is a `oneStepContour` of `H`. -/
structure CyclicContour (H : Hypermap α) (xs : List α) : Prop where
  ne_nil : xs ≠ []
  nodup : xs.Nodup
  step : ∀ i : ℕ, (hi : i < xs.length) →
    H.oneStepContour (xs[i]'hi) (xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega)))

/-- Build a `Loop α` of `H` directly from a `CyclicContour H xs`. -/
noncomputable def loopOfList (H : Hypermap α) (xs : List α) (hc : CyclicContour H xs) : Loop α :=
  let hpos : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hc.ne_nil
  let p : ℕ → α := fun i => xs[i % xs.length]'(Nat.mod_lt _ hpos)
  have hinj : IsInjList p (xs.length - 1) := by
    intro i j hi hj heq
    have hi' : i < xs.length := by omega
    have hj' : j < xs.length := by omega
    dsimp only [p] at heq
    have h1 : xs[i % xs.length]'(Nat.mod_lt _ hpos) = xs[i]'hi' := by
      congr 1
      exact Nat.mod_eq_of_lt hi'
    have h2 : xs[j % xs.length]'(Nat.mod_lt _ hpos) = xs[j]'hj' := by
      congr 1
      exact Nat.mod_eq_of_lt hj'
    rw [h1, h2] at heq
    exact (List.Nodup.getElem_inj_iff hc.nodup).mp heq
  Loop.ofPath p (xs.length - 1) hinj

theorem loopOfList_isLoopOf (H : Hypermap α) (xs : List α) (hc : CyclicContour H xs) :
    Loop.IsLoopOf H (loopOfList H xs hc) := by
  have hpos : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hc.ne_nil
  let p : ℕ → α := fun i => xs[i % xs.length]'(Nat.mod_lt _ hpos)
  have hcont : H.isContour p (xs.length - 1) := by
    rw [H.isContour_iff]; intro i hi
    have hi' : i < xs.length := by omega
    have hi1 : i + 1 < xs.length := by omega
    have hs := hc.step i hi'
    dsimp only [p]
    have e1 : xs[i % xs.length]'(Nat.mod_lt _ hpos) = xs[i]'hi' := by
      congr 1
      exact Nat.mod_eq_of_lt hi'
    have e2 : xs[(i + 1) % xs.length]'(Nat.mod_lt _ hpos) = xs[(i + 1) % xs.length]'(Nat.mod_lt _
      hpos) := rfl
    rw [e1]; exact hs
  have hinj_c : H.isInjContour p (xs.length - 1) := by
    rw [H.isInjContour_iff]; refine ⟨hcont, fun i j hi hji heq => ?_⟩
    have hi' : i < xs.length := by omega
    have hj' : j < xs.length := by omega
    dsimp only [p] at heq
    have h1 : xs[j % xs.length]'(Nat.mod_lt _ hpos) = xs[j]'hj' := by
      congr 1
      exact Nat.mod_eq_of_lt hj'
    have h2 : xs[i % xs.length]'(Nat.mod_lt _ hpos) = xs[i]'hi' := by
      congr 1
      exact Nat.mod_eq_of_lt hi'
    rw [h1, h2] at heq
    have := (List.Nodup.getElem_inj_iff hc.nodup).mp heq
    omega
  have hclose : H.oneStepContour (p (xs.length - 1)) (p 0) := by
    have hs := hc.step (xs.length - 1) (by omega)
    dsimp only [p]
    have e1 : xs[(xs.length - 1) % xs.length]'(Nat.mod_lt _ hpos) = xs[xs.length - 1]'(by omega) :=
      by
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have e2 : xs[(xs.length - 1 + 1) % xs.length]'(Nat.mod_lt _ hpos) = xs[0 %
      xs.length]'(Nat.mod_lt _ hpos) := by
      congr 1; rw [show xs.length - 1 + 1 = xs.length by omega, Nat.mod_self, Nat.zero_mod]
    rw [e1, ← e2]; exact hs
  exact Loop.isLoopOf_ofPath hinj_c hclose

theorem mem_loopOfList_iff (H : Hypermap α) (xs : List α) (hc : CyclicContour H xs) (y : α) :
    y ∈ (loopOfList H xs hc).darts ↔ y ∈ xs := by
  have hpos : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hc.ne_nil
  change y ∈ pathSupport (fun i => xs[i % xs.length]'(Nat.mod_lt _ hpos)) (xs.length - 1) ↔ y ∈ xs
  rw [mem_pathSupport]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact List.getElem_mem _
  · intro hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    refine ⟨j, by omega, ?_⟩
    congr 1; exact Nat.mod_eq_of_lt hj

/-- Cyclic sub-list of `xs` starting at `a` (inclusive) and ending immediately before `b`. -/
def cyclicArcBetween (xs : List α) (a b : α) : List α :=
  let rot := xs.rotate (xs.idxOf a)
  rot.take (rot.idxOf b)

theorem cyclicArcBetween_spec {H : Hypermap α} {xs : List α} (hc : CyclicContour H xs)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) :
    let arc := cyclicArcBetween xs a b
    ∃ hne : arc ≠ [],
      arc.Nodup ∧
      arc.head hne = a ∧
      (∀ j : ℕ, (hj : j + 1 < arc.length) → H.oneStepContour (arc[j]'(by omega)) (arc[j + 1]'hj)) ∧
      H.oneStepContour (arc[arc.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne)
        Nat.one_pos)) b ∧
      (∀ x ∈ arc, x ∈ xs ∧ x ≠ b) := by
  have hpos : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hc.ne_nil
  let r := xs.idxOf a
  let rot := xs.rotate r
  have hrot_len : rot.length = xs.length := List.length_rotate xs r
  have hrot_nd : rot.Nodup := List.nodup_rotate.mpr hc.nodup
  have hrot0 : rot[0]'(by omega) = a := by
    change (xs.rotate r)[0]'_ = a
    rw [List.getElem_rotate]
    have hidx_lt : r < xs.length := List.idxOf_lt_length_iff.mpr ha
    rw [getElem_eq_of_eq (Nat.mod_lt _ hpos) hidx_lt (by rw [Nat.zero_add, Nat.mod_eq_of_lt
      hidx_lt])]
    exact List.getElem_idxOf hidx_lt
  have hb_rot : b ∈ rot := List.mem_rotate.mpr hb
  have hk_lt : rot.idxOf b < rot.length := List.idxOf_lt_length_iff.mpr hb_rot
  have hk_pos : 0 < rot.idxOf b := by
    by_contra h0
    have h0' : rot.idxOf b = 0 := by omega
    have hb0 : rot[0]'(by omega) = b := by
      rw [← getElem_eq_of_eq hk_lt (by omega : 0 < rot.length) h0']
      exact List.getElem_idxOf hk_lt
    exact hab (hrot0.symm.trans hb0)
  have hstep_rot : ∀ j : ℕ, (hj : j < rot.length) →
      H.oneStepContour (rot[j]'hj) (rot[(j + 1) % rot.length]'(Nat.mod_lt _ (by omega))) := by
    intro j hj
    change H.oneStepContour ((xs.rotate r)[j]'hj) ((xs.rotate r)[(j + 1) % rot.length]'_)
    rw [List.getElem_rotate, List.getElem_rotate]
    have h1 := hc.step ((j + r) % xs.length) (Nat.mod_lt _ hpos)
    have hmod : ((j + r) % xs.length + 1) % xs.length = ((j + 1) % rot.length + r) % xs.length := by
      rw [hrot_len]
      have hL1 : ((j + r) % xs.length + 1) % xs.length = (j + r + 1) % xs.length := by
        rw [Nat.add_mod (j + r) 1, Nat.add_mod ((j + r) % xs.length) 1, Nat.mod_mod]
      have hR1 : ((j + 1) % xs.length + r) % xs.length = (j + 1 + r) % xs.length := by
        rw [Nat.add_mod (j + 1) r, Nat.add_mod ((j + 1) % xs.length) r, Nat.mod_mod]
      rw [hL1, hR1]; congr 1; omega
    rwa [getElem_eq_of_eq _ (Nat.mod_lt _ hpos) hmod] at h1
  dsimp only
  have harc_len : (cyclicArcBetween xs a b).length = rot.idxOf b :=
    List.length_take_of_le (Nat.le_of_lt hk_lt)
  have harc_ne : cyclicArcBetween xs a b ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have htake : ∀ i (hi : i < (cyclicArcBetween xs a b).length),
      (cyclicArcBetween xs a b)[i]'hi = rot[i]'(by omega) := by
    intro i hi
    change (rot.take (rot.idxOf b))[i]'_ = rot[i]'(by omega)
    exact List.getElem_take
  refine ⟨harc_ne, hrot_nd.sublist (List.take_sublist _ _), ?_, ?_, ?_, ?_⟩
  · have h0 : (cyclicArcBetween xs a b)[0]'(by omega) = a := by
      rw [htake]; exact hrot0
    rw [List.head_eq_getElem_zero]; exact h0
  · intro j hj
    rw [htake j (by omega), htake (j + 1) hj]
    have hs := hstep_rot j (by omega)
    have hm : (j + 1) % rot.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    rwa [getElem_eq_of_eq (Nat.mod_lt _ (by omega)) (by omega : j + 1 < rot.length) hm] at hs
  · rw [htake ((cyclicArcBetween xs a b).length - 1) (by omega)]
    have hs := hstep_rot ((cyclicArcBetween xs a b).length - 1) (by omega)
    have hm : ((cyclicArcBetween xs a b).length - 1 + 1) % rot.length = rot.idxOf b := by
      rw [show (cyclicArcBetween xs a b).length - 1 + 1 = rot.idxOf b by omega, Nat.mod_eq_of_lt
        hk_lt]
    have hb_eq : rot[((cyclicArcBetween xs a b).length - 1 + 1) % rot.length]'(Nat.mod_lt _ (by
      omega)) = b := by
      rw [getElem_eq_of_eq (Nat.mod_lt _ (by omega)) hk_lt hm]
      exact List.getElem_idxOf hk_lt
    rwa [hb_eq] at hs
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjr : j < rot.length := by omega
    have hget : (cyclicArcBetween xs a b)[j]'hj = rot[j]'hjr := by
      change (rot.take (rot.idxOf b))[j]'_ = rot[j]'hjr; exact List.getElem_take
    rw [hget]
    refine ⟨List.mem_rotate.mp (List.getElem_mem _), fun hxb => ?_⟩
    have hidx : rot.idxOf b = j := by rw [← hxb]; exact List.Nodup.idxOf_getElem hrot_nd _ hjr
    omega

end LoopBuilders

/-! ## §3 `StaticPeel` Embedding Invariant `Embeds` -/

/-- Set of darts covered by `P.finals` under vertex embedding `φ`. -/
def placedDarts (P : PeelState) (φ : ℕ → ℕ) : List (ℕ × ℕ) :=
  (P.finals.map fun f => listPairs (f.map φ)).flatten

/-- Set of darts belonging to open holes `P.holes` under `φ`. -/
def holeDarts (P : PeelState) (φ : ℕ → ℕ) : List (ℕ × ℕ) :=
  (P.holes.map fun h => listPairs (h.map φ)).flatten

/-- A valid `n⁻¹`-sector block `B` at vertex `u` of a hole, running from `f(d_in)` to `d_out`
inside the uncovered darts `D_rem`. -/
structure BlockValid (L : fgraph ℕ) (hL : GoodList L) (D_placed : List (ℕ × ℕ))
    (u : ℕ) (d_in d_out : ℕ × ℕ) (B : List (ℕ × ℕ)) : Prop where
  ne_nil : B ≠ []
  nodup : B.Nodup
  head_eq : B.head ne_nil = (HL L hL).faceMap d_in
  last_eq : B.getLast ne_nil = d_out
  step : ∀ j : ℕ, (hj : j + 1 < B.length) → B[j + 1]'hj = (HL L hL).nodeMap.symm (B[j]'(by omega))
  in_rem : ∀ x ∈ B, x ∈ listOfDarts L ∧ x ∉ D_placed ∧ x.1 = u

/-- A hole `hc` (already mapped via `φ`) carries valid `n⁻¹`-sector blocks at every corner. -/
def HoleValid (L : fgraph ℕ) (hL : GoodList L) (D_placed : List (ℕ × ℕ)) (hc : List ℕ) : Prop :=
  ∃ hlen : 3 ≤ hc.length, hc.Nodup ∧
    ∀ i : Fin hc.length,
      let d_in := (hc[(i.val + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)),
        hc[i.val]'i.isLt)
      let d_out := (hc[i.val]'i.isLt, hc[(i.val + 1) % hc.length]'(Nat.mod_lt _ (by omega)))
      ∃ B : List (ℕ × ℕ), BlockValid L hL D_placed (hc[i.val]'i.isLt) d_in d_out B

/-- Core inductive embedding invariant for `StaticPeel` on a static `fgraph ℕ`. -/
structure Embeds (P : PeelState) (L : fgraph ℕ) (hL : GoodList L) (φ : ℕ → ℕ) : Prop where
  inj : Set.InjOn φ {i | i < P.nv}
  finals_verts : ∀ f ∈ P.finals, ∀ v ∈ f, v < P.nv
  holes_verts : ∀ h ∈ P.holes, ∀ v ∈ h, v < P.nv
  finals_nodup : ∀ f ∈ P.finals, f.Nodup
  finals_ne_nil : P.finals ≠ []
  finals_in_L : ∀ f ∈ P.finals, ∃ F ∈ L, cong (f.map φ) F
  finals_darts_nodup : (placedDarts P φ).Nodup
  holes_darts_nodup : (holeDarts P φ).Nodup
  holes_eq_bdry : ∀ d : ℕ × ℕ,
    d ∈ holeDarts P φ ↔ d ∈ listOfDarts L ∧ d ∉ placedDarts P φ ∧ (d.2, d.1) ∈ placedDarts P φ
  holes_valid : ∀ h ∈ P.holes, HoleValid L hL (placedDarts P φ) (h.map φ)
  verts_covered : ∀ v < P.nv, ∃ d ∈ placedDarts P φ, d.1 = φ v
  placed_conn : ∀ x ∈ placedDarts P φ, ∀ y ∈ placedDarts P φ,
    ∃ p k, (HL L hL).isContour p k ∧ p 0 = x ∧ p k = y ∧ ∀ i ≤ k, p i ∈ placedDarts P φ

/-! ### Consequences of `Embeds` & `HoleValid` -/

theorem placedDarts_subset_listOfDarts {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {d : ℕ × ℕ} (hd : d ∈ placedDarts P φ) :
    d ∈ listOfDarts L := by
  obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
  obtain ⟨F, hFL, hcong⟩ := hemb.finals_in_L f hf
  exact rxMemListDarts.mpr ⟨F, hFL, (listPairs_cong_iff hcong).1 d |>.mp hdlp⟩

theorem placedDarts_faceMap_closed {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (_hUniq : AllUniq L) (hemb : Embeds P L hL φ)
    {d : ℕ × ℕ} (hd : d ∈ placedDarts P φ) :
    (HL L hL).faceMap d ∈ placedDarts P φ := by
  obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
  obtain ⟨F, hFL, hcong⟩ := hemb.finals_in_L f hf
  have hdF : d ∈ listPairs F := (listPairs_cong_iff hcong).1 d |>.mp hdlp
  rw [faceMap_HL_of_mem_face hL hFL hdF]
  have hnF : nextEl (listPairs F) d ∈ listPairs F := nextEl_mem_of_mem hdF
  exact List.mem_flatten.mpr ⟨listPairs (f.map φ), List.mem_map.mpr ⟨f, hf, rfl⟩,
    (listPairs_cong_iff hcong).1 _ |>.mpr hnF⟩

theorem placedDarts_faceMap_iff {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hUniq : AllUniq L) (hemb : Embeds P L hL φ)
    {d : ℕ × ℕ} (_hd : d ∈ listOfDarts L) :
    (HL L hL).faceMap d ∈ placedDarts P φ ↔ d ∈ placedDarts P φ := by
  constructor
  · intro hfd
    have hpow : ∀ k, ((HL L hL).faceMap ^ k) ((HL L hL).faceMap d) ∈ placedDarts P φ := by
      intro k; induction k with
      | zero => simpa using hfd
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact placedDarts_faceMap_closed hUniq hemb ih
    have hpos : 0 < ((HL L hL).face d).ncard := by
      change 0 < (orbitMap (HL L hL).faceMap d).ncard
      rw [Set.ncard_pos (orbitMap_finite (HL L hL).faceMap_permutes d)]
      exact ⟨d, mem_orbitMap_self _ d⟩
    have hfix := (HL L hL).pow_card_face_apply_self d
    have hback := hpow (((HL L hL).face d).ncard - 1)
    have hpow_eq : ((HL L hL).faceMap ^ (((HL L hL).face d).ncard - 1)) ((HL L hL).faceMap d) =
        ((HL L hL).faceMap ^ ((HL L hL).face d).ncard) d := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ,
        show ((HL L hL).face d).ncard - 1 + 1 = ((HL L hL).face d).ncard by omega]
    rwa [hpow_eq, hfix] at hback
  · exact placedDarts_faceMap_closed hUniq hemb

/-- Assemble the full cyclic contour list `L_C` for a hole `hc` from its vertex blocks `Bs`. -/
theorem holeLoop_of_valid {L : fgraph ℕ} {hL : GoodList L} {D_placed : List (ℕ × ℕ)}
    {hc : List ℕ} (hv : HoleValid L hL D_placed hc) :
    ∃ (Bs : List (List (ℕ × ℕ))) (hBs_len : Bs.length = hc.length),
      (∀ (i : ℕ) (hi : i < hc.length),
        let d_in := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
        let d_out := (hc[i]'hi, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)))
        BlockValid L hL D_placed (hc[i]'hi) d_in d_out (Bs[i]'(hBs_len ▸ hi))) ∧
      CyclicContour (HL L hL) Bs.flatten := by
  obtain ⟨hlen, hnd, hblk⟩ := hv
  choose Bfn hBfn using hblk
  let Bs : List (List (ℕ × ℕ)) := List.ofFn fun i : Fin hc.length => Bfn i
  have hBs_len : Bs.length = hc.length := List.length_ofFn
  have hBs_get : ∀ (i : ℕ) (hi : i < hc.length),
      Bs[i]'(hBs_len ▸ hi) = Bfn ⟨i, hi⟩ := fun i hi => by
    change (List.ofFn fun i : Fin hc.length => Bfn i)[i]'_ = Bfn ⟨i, hi⟩
    rw [List.getElem_ofFn]
  have hBs_bv : ∀ (i : ℕ) (hi : i < hc.length),
      let d_in := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
      let d_out := (hc[i]'hi, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)))
      BlockValid L hL D_placed (hc[i]'hi) d_in d_out (Bs[i]'(hBs_len ▸ hi)) := by
    intro i hi; rw [hBs_get i hi]; exact hBfn ⟨i, hi⟩
  refine ⟨Bs, hBs_len, hBs_bv, ?_⟩
  have hne : Bs.flatten ≠ [] := by
    intro h0
    have hbv0 := hBs_bv 0 (by omega)
    have hm : (Bs[0]'(by omega)).head hbv0.ne_nil ∈ Bs.flatten :=
      List.mem_flatten.mpr ⟨Bs[0]'(by omega), List.getElem_mem _, List.head_mem hbv0.ne_nil⟩
    rw [h0] at hm; simp at hm
  have hflat_nd : Bs.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      exact (hBs_bv i (by omega)).nodup
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hxi hxj
      have h1 := ((hBs_bv i (by omega)).in_rem x hxi).2.2
      have h2 := ((hBs_bv j (by omega)).in_rem x hxj).2.2
      have heq : hc[i]'(by omega) = hc[j]'(by omega) := h1.symm.trans h2
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
  -- Helper: map any flat index `k < Bs.flatten.length` to `(blockIdx, offset)`
  have hstep : ∀ k : ℕ, (hk : k < Bs.flatten.length) →
      (HL L hL).oneStepContour (Bs.flatten[k]'hk)
        (Bs.flatten[(k + 1) % Bs.flatten.length]'(Nat.mod_lt _ (by omega))) := by
    -- Locate `(bi, off)` by induction on `Bs`
    have hlocate : ∀ (xs : List (List (ℕ × ℕ))) (k : ℕ) (hk : k < xs.flatten.length),
        ∃ (bi : ℕ) (hbi : bi < xs.length) (off : ℕ) (hoff : off < (xs[bi]'hbi).length),
          xs.flatten[k]'hk = (xs[bi]'hbi)[off]'hoff ∧
          ((∃ hoff1 : off + 1 < (xs[bi]'hbi).length,
            ∃ hk1 : k + 1 < xs.flatten.length,
              xs.flatten[k + 1]'hk1 = (xs[bi]'hbi)[off + 1]'hoff1) ∨
           (off + 1 = (xs[bi]'hbi).length ∧
            (((∃ hbi1 : bi + 1 < xs.length, (∀ b ∈ xs, b ≠ []) →
              ∃ (hk1 : k + 1 < xs.flatten.length) (h0 : 0 < (xs[bi + 1]'hbi1).length),
                xs.flatten[k + 1]'hk1 = (xs[bi + 1]'hbi1)[0]'h0)) ∨
             (bi + 1 = xs.length ∧ k + 1 = xs.flatten.length)))) := by
      intro xs
      induction xs with
      | nil => intro k hk; simp at hk
      | cons a t ih =>
        intro k hk
        have hlen_c : (a :: t).flatten.length = a.length + t.flatten.length := by
          rw [List.flatten_cons, List.length_append]
        by_cases hka : k < a.length
        · refine ⟨0, by simp, k, hka, by simp [List.getElem_append_left hka], ?_⟩
          by_cases hka1 : k + 1 < a.length
          · left
            refine ⟨hka1, by omega, ?_⟩
            simp [List.getElem_append_left hka1]
          · right
            refine ⟨by change k + 1 = a.length; omega, ?_⟩
            cases t with
            | nil =>
              right; refine ⟨by simp, by rw [hlen_c]; simp; omega⟩
            | cons b t' =>
              left; refine ⟨by simp, fun hall => ?_⟩
              have hbne : b ≠ [] := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hbpos : 0 < b.length := List.length_pos_iff_ne_nil.mpr hbne
              have hlen_t : (b :: t').flatten.length = b.length + t'.flatten.length := by
                rw [List.flatten_cons, List.length_append]
              refine ⟨by omega, hbpos, ?_⟩
              simp only [List.flatten_cons]
              rw [List.getElem_append_right (by omega : a.length ≤ k + 1),
                List.getElem_append_left (by omega : k + 1 - a.length < b.length)]
              exact getElem_eq_of_eq _ hbpos (by omega)
        · have hkt : k - a.length < t.flatten.length := by omega
          obtain ⟨bi, hbi, off, hoff, hget, hnext⟩ := ih (k - a.length) hkt
          refine ⟨bi + 1, by simp; omega, off, hoff, ?_, ?_⟩
          · simp only [List.flatten_cons]
            rw [List.getElem_append_right (by omega)]
            exact hget
          · rcases hnext with ⟨hoff1, hk1, hget1⟩ | ⟨hbiEnd, htail⟩
            · left
              refine ⟨hoff1, by omega, ?_⟩
              simp only [List.flatten_cons]
              rw [List.getElem_append_right (by omega : a.length ≤ k + 1)]
              exact (getElem_eq_of_eq _ hk1 (by omega)).trans hget1
            · right
              refine ⟨hbiEnd, ?_⟩
              rcases htail with ⟨hbi1, hcont⟩ | ⟨hbiL, hkEnd⟩
              · left; refine ⟨by simp; omega, fun hall => ?_⟩
                obtain ⟨hk1, h0, hget1⟩ := hcont (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                refine ⟨by omega, h0, ?_⟩
                simp only [List.flatten_cons]
                rw [List.getElem_append_right (by omega : a.length ≤ k + 1)]
                exact (getElem_eq_of_eq _ hk1 (by omega)).trans hget1
              · right; exact ⟨by simp; omega, by omega⟩
    have hall_ne : ∀ b ∈ Bs, b ≠ [] := by
      intro b hb; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb; exact (hBs_bv i (by
        omega)).ne_nil
    intro k hk
    obtain ⟨bi, hbi, off, hoff, hget, hnext⟩ := hlocate Bs k hk
    have hbi_hc : bi < hc.length := by omega
    have hbv := hBs_bv bi hbi_hc
    rw [hget]
    rcases hnext with ⟨hoff1, hk1, hget1⟩ | ⟨hoffEnd, htail⟩
    · have hmod : (k + 1) % Bs.flatten.length = k + 1 := Nat.mod_eq_of_lt hk1
      have hnext_eq : Bs.flatten[(k + 1) % Bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
          (Bs[bi]'hbi)[off + 1]'hoff1 :=
        (getElem_eq_of_eq _ hk1 hmod).trans hget1
      rw [hnext_eq]
      exact Or.inr (hbv.step off hoff1)
    · have hlast : (Bs[bi]'hbi)[off]'hoff = (hc[bi]'hbi_hc, hc[(bi + 1) % hc.length]'(Nat.mod_lt _
      (by omega))) := by
        have := hbv.last_eq
        rw [List.getLast_eq_getElem] at this
        exact (getElem_eq_of_eq hoff _ (by omega)).trans this
      rcases htail with ⟨hbi1, hcont⟩ | ⟨hbiEnd, hkEnd⟩
      · obtain ⟨hk1, h0, hget1⟩ := hcont hall_ne
        have hmod : (k + 1) % Bs.flatten.length = k + 1 := Nat.mod_eq_of_lt hk1
        have hnext_eq : Bs.flatten[(k + 1) % Bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
            (Bs[bi + 1]'hbi1)[0]'h0 :=
          (getElem_eq_of_eq _ hk1 hmod).trans hget1
        rw [hnext_eq, hlast]
        have hbi1_hc : bi + 1 < hc.length := by omega
        have hbv1 := hBs_bv (bi + 1) hbi1_hc
        have hhead := hbv1.head_eq
        rw [List.head_eq_getElem_zero] at hhead
        rw [hhead]; left; congr 1
        refine Prod.ext ?_ ?_
        · exact getElem_eq_of_eq _ hbi_hc (by
            rw [show bi + 1 + hc.length - 1 = bi + hc.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hbi_hc])
        · exact getElem_eq_of_eq hbi1_hc _ (Nat.mod_eq_of_lt hbi1_hc).symm
      · have hmod : (k + 1) % Bs.flatten.length = 0 := by rw [hkEnd, Nat.mod_self]
        have hbv0 := hBs_bv 0 (by omega)
        have h0_bs : 0 < (Bs[0]'(by omega)).length := List.length_pos_iff_ne_nil.mpr hbv0.ne_nil
        have hflat0 : Bs.flatten[0]'(by omega) = (Bs[0]'(by omega))[0]'h0_bs := by
          have hcons : ∃ b0 rest, Bs = b0 :: rest :=
            List.exists_cons_of_ne_nil (List.length_pos_iff_ne_nil.mp (by omega))
          obtain ⟨b0, rest, hBs⟩ := hcons
          have hb0_pos : 0 < b0.length := by simpa [hBs] using h0_bs
          have h1 : (b0 :: rest).flatten[0]'(by simp; omega) = b0[0]'hb0_pos := by
            simp [List.getElem_append_left hb0_pos]
          convert h1 using 1 <;> simp [hBs]
        have hnext_eq : Bs.flatten[(k + 1) % Bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
            (Bs[0]'(by omega))[0]'h0_bs :=
          (getElem_eq_of_eq _ (by omega) hmod).trans hflat0
        rw [hnext_eq, hlast]
        have hhead := hbv0.head_eq
        rw [List.head_eq_getElem_zero] at hhead
        rw [hhead]; left; congr 1
        refine Prod.ext ?_ ?_
        · exact getElem_eq_of_eq _ hbi_hc (by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
        · exact getElem_eq_of_eq (by omega) _ (by
            rw [show bi + 1 = hc.length by omega, Nat.mod_self])
  exact ⟨hne, hflat_nd, hstep⟩

/-! ## §4 Seed Theorem (`staticPeel_seed`) -/

private theorem seed_face_length {L : fgraph ℕ} (hL : GoodList L)
    (hRest : StaticIsRestricted (HL L hL)) {F₀ : List ℕ} (hF₀ : F₀ ∈ L)
    (hnd : F₀.Nodup) (hpos : 0 < F₀.length) : 3 ≤ F₀.length := by
  have hd0 : (F₀[0]'hpos, F₀[1 % F₀.length]'(Nat.mod_lt _ hpos)) ∈ listPairs F₀ := by
    have := listPairs_getElem hpos
    rw [← this]; exact List.getElem_mem _
  have hcard := hRest.three_le_ncard_face ((mem_darts_HL_iff hL).mpr (rxMemListDarts.mpr ⟨F₀, hF₀,
    hd0⟩))
  rw [face_HL_eq_listPairs hL hF₀ hnd hd0] at hcard
  have hcoe : {e : ℕ × ℕ | e ∈ listPairs F₀} = ↑(listPairs F₀).toFinset := by ext e; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup (flatten_nodup_mem hL.1
    (List.mem_map.mpr ⟨F₀, hF₀, rfl⟩)),
    listPairs_length] at hcard
  exact hcard

private theorem listPairs_reverse_mem {F₀ : List ℕ} (hpos : 0 < F₀.length) :
    ∀ d : ℕ × ℕ, d ∈ listPairs F₀.reverse ↔ (d.2, d.1) ∈ listPairs F₀ := by
  intro d
  have hrev_len : F₀.reverse.length = F₀.length := List.length_reverse
  constructor <;> intro hd
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have hiR : i < F₀.reverse.length := by rw [← listPairs_length]; exact hi
    rw [listPairs_getElem hiR]
    have hiF : i < F₀.length := by omega
    have hmod_lt : (i + 1) % F₀.length < F₀.length := Nat.mod_lt _ hpos
    have hj : (F₀.length - 1 - (i + 1) % F₀.length) < F₀.length := by omega
    have hlp := listPairs_getElem hj
    have e1 : F₀.reverse[(i + 1) % F₀.reverse.length]'(Nat.mod_lt _ (by omega)) = F₀[F₀.length - 1
      - (i + 1) % F₀.length]'hj := by
      rw [List.getElem_reverse]; exact getElem_eq_of_eq _ hj (by rw [hrev_len])
    have e2 : F₀.reverse[i]'hiR = F₀[((F₀.length - 1 - (i + 1) % F₀.length) + 1) %
      F₀.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_reverse]
      refine getElem_eq_of_eq _ _ ?_
      by_cases hlast : i + 1 = F₀.length
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel hpos, Nat.mod_self]; omega
      · have hm : (i + 1) % F₀.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm, show F₀.length - 1 - (i + 1) + 1 = F₀.length - 1 - i by omega,
          Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [e1, e2, ← hlp]; exact List.getElem_mem _
  · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hd
    have hjF : j < F₀.length := by rw [← listPairs_length]; exact hj
    have hdj : (d.2, d.1) = (F₀[j]'hjF, F₀[(j + 1) % F₀.length]'(Nat.mod_lt _ hpos)) :=
      he.symm.trans (listPairs_getElem hjF)
    have hd_eq : d = (F₀[(j + 1) % F₀.length]'(Nat.mod_lt _ hpos), F₀[j]'hjF) :=
      Prod.ext (congrArg Prod.snd hdj) (congrArg Prod.fst hdj)
    rw [hd_eq]
    let i := F₀.length - 1 - (j + 1) % F₀.length
    have hmod_lt : (j + 1) % F₀.length < F₀.length := Nat.mod_lt _ hpos
    have hiR : i < F₀.reverse.length := by rw [hrev_len]; omega
    have hlp := listPairs_getElem hiR
    have e1 : F₀.reverse[i]'hiR = F₀[(j + 1) % F₀.length]'hmod_lt := by
      rw [List.getElem_reverse]; exact getElem_eq_of_eq _ hmod_lt (by dsimp only [i]; omega)
    have e2 : F₀.reverse[(i + 1) % F₀.reverse.length]'(Nat.mod_lt _ (by omega)) = F₀[j]'hjF := by
      rw [List.getElem_reverse]
      refine getElem_eq_of_eq _ hjF ?_
      by_cases hlast : j + 1 = F₀.length
      · have hi0 : i = F₀.length - 1 := by dsimp only [i]; rw [hlast, Nat.mod_self, Nat.sub_zero]
        rw [hrev_len, hi0, Nat.sub_add_cancel hpos, Nat.mod_self]; omega
      · have hi' : i = F₀.length - 1 - (j + 1) := by dsimp only [i]; rw [Nat.mod_eq_of_lt (by
        omega)]
        rw [hrev_len, hi', show F₀.length - 1 - (j + 1) + 1 = F₀.length - 1 - j by omega,
          Nat.mod_eq_of_lt (by omega)]; omega
    rw [← e1, ← e2, ← hlp]; exact List.getElem_mem _

private theorem listPairs_no_reverse {F₀ : List ℕ} (hnd : F₀.Nodup)
    (h3 : 3 ≤ F₀.length) (hpos : 0 < F₀.length) :
    ∀ d ∈ listPairs F₀, (d.2, d.1) ∉ listPairs F₀ := by
  intro d hd hrev
  obtain ⟨i, hi, he1⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j, hj, he2⟩ := List.mem_iff_getElem.mp hrev
  have hiF : i < F₀.length := by rw [← listPairs_length]; exact hi
  have hjF : j < F₀.length := by rw [← listPairs_length]; exact hj
  have e1 := he1.symm.trans (listPairs_getElem hiF)
  have e2 := he2.symm.trans (listPairs_getElem hjF)
  have h1 : F₀[j]'hjF = F₀[(i + 1) % F₀.length]'(Nat.mod_lt _ hpos) :=
    (congrArg Prod.fst e2).symm.trans (congrArg Prod.snd e1)
  have h2 : F₀[i]'hiF = F₀[(j + 1) % F₀.length]'(Nat.mod_lt _ hpos) :=
    (congrArg Prod.fst e1).symm.trans (congrArg Prod.snd e2)
  have hj_eq : j = (i + 1) % F₀.length := (List.Nodup.getElem_inj_iff hnd).mp h1
  have hi_eq : i = (j + 1) % F₀.length := (List.Nodup.getElem_inj_iff hnd).mp h2
  have h2mod : (i + 2) % F₀.length = i := by
    have h1 : (i + 2) % F₀.length = ((i + 1) % F₀.length + 1) % F₀.length := by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.add_mod (i + 1) 1,
        Nat.add_mod ((i + 1) % F₀.length) 1, Nat.mod_mod]
    rw [h1, ← hj_eq, ← hi_eq]
  have hlt2 : 2 < F₀.length := by omega
  by_cases hwrap : i + 2 < F₀.length
  · rw [Nat.mod_eq_of_lt hwrap] at h2mod; omega
  · have : (i + 2) % F₀.length = i + 2 - F₀.length := by
      have hsub : i + 2 = (i + 2 - F₀.length) + F₀.length := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem map_range_getD_eq (face : List ℕ) :
    (List.range face.length).map (fun i => face.getD i 0) = face := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi₂]
  rfl

/-- **Base Case (`staticPeel_seed`)**: Any face `F₀ ∈ L` embeds `seedState F₀.length` into `L`. -/
theorem staticPeel_seed {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {F₀ : List ℕ} (hF₀ : F₀ ∈ L) :
    ∃ φ : ℕ → ℕ, Embeds (seedState F₀.length) L hL φ := by
  have hne : F₀ ≠ [] := hL.2.1 F₀ hF₀
  have hnd : F₀.Nodup := hUniq F₀ hF₀
  have hpos : 0 < F₀.length := List.length_pos_iff_ne_nil.mpr hne
  have h3 := seed_face_length hL hRest hF₀ hnd hpos
  let φ : ℕ → ℕ := fun i => F₀.getD i 0
  have hmap_range : (List.range F₀.length).map φ = F₀ := map_range_getD_eq F₀
  have hmap_rev : (List.range F₀.length).reverse.map φ = F₀.reverse := by
    rw [List.map_reverse, hmap_range]
  have hlp_rev := listPairs_reverse_mem hpos
  have hno_sym_F₀ := listPairs_no_reverse hnd h3 hpos
  have hplaced_eq : placedDarts (seedState F₀.length) φ = listPairs F₀ := by
    simp [placedDarts, seedState, hmap_range]
  have hhole_eq : holeDarts (seedState F₀.length) φ = listPairs F₀.reverse := by
    simp [holeDarts, seedState, hmap_rev]
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_ofPred_eq, seedState] at hi hj
    simp only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem
      hj] at hij
    exact (List.Nodup.getElem_inj_iff hnd).mp hij
  · intro f hf v hv
    simp only [seedState, List.mem_singleton] at hf
    subst hf
    exact List.mem_range.mp hv
  · intro h hh v hv
    simp only [seedState, List.mem_singleton] at hh
    subst hh
    exact List.mem_range.mp (List.mem_reverse.mp hv)
  · intro f hf; simp only [seedState, List.mem_singleton] at hf; subst hf; exact List.nodup_range
  · simp [seedState]
  · intro f hf
    simp only [seedState, List.mem_singleton] at hf
    subst hf
    exact ⟨F₀, hF₀, hmap_range ▸ ⟨0, by simp⟩⟩
  · rw [hplaced_eq]; exact flatten_nodup_mem hL.1 (List.mem_map.mpr ⟨F₀, hF₀, rfl⟩)
  · rw [hhole_eq]
    exact List.Nodup.of_map Prod.fst (by rw [listPairs_map_fst]; exact List.nodup_reverse.mpr hnd)
  · intro d
    rw [hplaced_eq, hhole_eq, hlp_rev]
    constructor
    · intro hdrev
      have hdin : (d.2, d.1) ∈ listOfDarts L := rxMemListDarts.mpr ⟨F₀, hF₀, hdrev⟩
      exact ⟨hL.2.2 _ hdin, fun h => hno_sym_F₀ _ hdrev h, hdrev⟩
    · rintro ⟨_, _, hrev⟩; exact hrev
  · intro h hh
    simp only [seedState, List.mem_singleton] at hh; subst hh
    rw [hplaced_eq, hmap_rev]
    refine ⟨by rw [List.length_reverse]; exact h3, List.nodup_reverse.mpr hnd, fun i => ?_⟩
    have hm : F₀.reverse.length = F₀.length := List.length_reverse
    let d_in := (F₀.reverse[(i.val + F₀.reverse.length - 1) % F₀.reverse.length]'(Nat.mod_lt _ (by
      omega)), F₀.reverse[i.val]'i.isLt)
    let d_out := (F₀.reverse[i.val]'i.isLt, F₀.reverse[(i.val + 1) % F₀.reverse.length]'(Nat.mod_lt
      _ (by omega)))
    have hdin_mem : d_in ∈ listPairs F₀.reverse := by
      have hlp := listPairs_getElem (Nat.mod_lt (i.val + F₀.reverse.length - 1) (by omega : 0 <
        F₀.reverse.length))
      have hmod : ((i.val + F₀.reverse.length - 1) % F₀.reverse.length + 1) % F₀.reverse.length =
        i.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + F₀.reverse.length - 1 + 1 = i.val + F₀.reverse.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [show d_in = (listPairs F₀.reverse)[(i.val + F₀.reverse.length - 1) %
        F₀.reverse.length]'(by
          rw [listPairs_length]; exact Nat.mod_lt _ (by omega)) by
        rw [hlp]; exact Prod.ext rfl (getElem_eq_of_eq i.isLt _ hmod.symm)]
      exact List.getElem_mem _
    have hdout_mem : d_out ∈ listPairs F₀.reverse := by
      have hlp := listPairs_getElem i.isLt
      rw [show d_out = (listPairs F₀.reverse)[i.val]'(by rw [listPairs_length]; exact i.isLt) from
        hlp.symm]
      exact List.getElem_mem _
    let p_u : ℕ × ℕ := (d_in.2, d_in.1)
    have hpu_F₀ : p_u ∈ listPairs F₀ := (hlp_rev d_in).mp hdin_mem
    have hpu_L : p_u ∈ listOfDarts L := rxMemListDarts.mpr ⟨F₀, hF₀, hpu_F₀⟩
    have hpu_D : p_u ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hpu_L
    have hdeg2 : 2 ≤ ((HL L hL).node p_u).ncard := by
      have hne1 : (HL L hL).nodeMap p_u ≠ p_u := hRest.nodeNondegenerate p_u hpu_D
      have hsub : ({p_u, (HL L hL).nodeMap p_u} : Set (ℕ × ℕ)) ⊆ (HL L hL).node p_u := by
        rintro x (rfl | rfl)
        · exact (HL L hL).mem_node_self p_u
        · exact ⟨1, by simp⟩
      have h2 := Set.ncard_le_ncard hsub (orbitMap_finite (HL L hL).nodeMap_permutes p_u)
      rwa [Set.ncard_pair hne1.symm] at h2
    let deg := ((HL L hL).node p_u).ncard
    let B : List (ℕ × ℕ) := (List.range (deg - 1)).map fun t => ((HL L hL).nodeMap.symm ^ (t + 1))
      p_u
    have hB_len : B.length = deg - 1 := by simp [B]
    have hB_ne : B ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
    have hfix_n : ((HL L hL).nodeMap ^ deg) p_u = p_u := (HL L hL).pow_card_node_apply_self p_u
    have hfix_ns : ((HL L hL).nodeMap.symm ^ deg) p_u = p_u := by
      apply ((HL L hL).nodeMap ^ deg).injective
      have hmul1 : (HL L hL).nodeMap * (HL L hL).nodeMap.symm = 1 :=
        Equiv.Perm.ext fun x => by simp
      have hmul2 : (HL L hL).nodeMap.symm * (HL L hL).nodeMap = 1 :=
        Equiv.Perm.ext fun x => by simp
      have hmul : (HL L hL).nodeMap ^ deg * (HL L hL).nodeMap.symm ^ deg = 1 := by
        have hcomm : Commute (HL L hL).nodeMap (HL L hL).nodeMap.symm := hmul1.trans hmul2.symm
        rw [← hcomm.mul_pow, hmul1, one_pow]
      rw [← Equiv.Perm.mul_apply, hmul, Equiv.Perm.one_apply, hfix_n]
    have hns_inj : ∀ a b, a < deg → b < deg →
        ((HL L hL).nodeMap.symm ^ a) p_u = ((HL L hL).nodeMap.symm ^ b) p_u → a = b := by
      intro a b ha hb heq
      by_contra hne_ab
      wlog hlt : a < b generalizing a b
      · exact this b a hb ha heq.symm (Ne.symm hne_ab) (by omega)
      have h1 : ((HL L hL).nodeMap.symm ^ a) (((HL L hL).nodeMap.symm ^ (b - a)) p_u) =
          ((HL L hL).nodeMap.symm ^ b) p_u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      have hfix' : ((HL L hL).nodeMap.symm ^ (b - a)) p_u = p_u :=
        ((HL L hL).nodeMap.symm ^ a).injective (h1.trans heq.symm)
      have hcle : (orbitMap (HL L hL).nodeMap.symm p_u).ncard ≤ b - a :=
        card_orbit_le (HL L hL).nodeMap.symm (by omega) hfix'
      have horb_eq : orbitMap (HL L hL).nodeMap.symm p_u = (HL L hL).node p_u :=
        (HL L hL).nodeMap_permutes.orbitMap_symm p_u
      rw [horb_eq] at hcle; omega
    have hnpu_eq_dout : (HL L hL).nodeMap p_u = d_out := by
      have hdout_F₀ : (d_out.2, d_out.1) ∈ listPairs F₀ := (hlp_rev d_out).mp hdout_mem
      have hfdout_F₀ : (HL L hL).faceMap (d_out.2, d_out.1) ∈ listPairs F₀ := by
        rw [faceMap_HL_of_mem_face hL hF₀ hdout_F₀]; exact nextEl_mem_of_mem hdout_F₀
      have hfdout_fst : ((HL L hL).faceMap (d_out.2, d_out.1)).1 = F₀.reverse[i.val]'i.isLt := by
        rw [faceMap_HL_of_mem_face hL hF₀ hdout_F₀, nextElListPairsG hnd hdout_F₀]
      have hfdout_eq : (HL L hL).faceMap (d_out.2, d_out.1) = p_u := by
        obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hfdout_F₀
        obtain ⟨b, hb, heb⟩ := List.mem_iff_getElem.mp hpu_F₀
        have haF : a < F₀.length := by rw [← listPairs_length]; exact ha
        have hbF : b < F₀.length := by rw [← listPairs_length]; exact hb
        have ea := hea.symm.trans (listPairs_getElem haF)
        have eb := heb.symm.trans (listPairs_getElem hbF)
        have hfst : F₀[a]'haF = F₀[b]'hbF :=
          (congrArg Prod.fst ea).symm.trans (hfdout_fst.trans (congrArg Prod.fst eb))
        have hab : a = b := (List.Nodup.getElem_inj_iff hnd).mp hfst
        subst hab; exact ea.trans eb.symm
      rw [← hfdout_eq, nodeMap_faceMap_eq_edgeMap_HL hL,
        edgeMap_HL hL (rxMemListDarts.mpr ⟨F₀, hF₀, hdout_F₀⟩)]
    refine ⟨B, hB_ne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      have := hns_inj (a + 1) (b + 1) (by have := List.mem_range.mp ha; omega)
        (by have := List.mem_range.mp hb; omega) heq
      omega
    · rw [List.head_eq_getElem_zero]
      simp only [B, List.getElem_map, List.getElem_range, Nat.zero_add, pow_one,
        nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hpu_L]
      exact congrArg (HL L hL).faceMap (Prod.ext rfl rfl)
    · rw [List.getLast_eq_getElem]
      simp only [B, hB_len, List.getElem_map, List.getElem_range]
      rw [show deg - 1 - 1 + 1 = deg - 1 by omega]
      apply (HL L hL).nodeMap.symm.injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hfix_ns]
      change p_u = (HL L hL).nodeMap.symm d_out
      rw [← hnpu_eq_dout, Equiv.symm_apply_apply]
    · intro j hj
      simp only [B, List.getElem_map, List.getElem_range]
      rw [show j + 1 + 1 = (j + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht' : t < deg - 1 := List.mem_range.mp ht
      have hxm : ((HL L hL).nodeMap.symm ^ (t + 1)) p_u ∈ (HL L hL).node p_u := by
        change ((HL L hL).nodeMap.symm ^ (t + 1)) p_u ∈ orbitMap (HL L hL).nodeMap p_u
        rw [← (HL L hL).nodeMap_permutes.orbitMap_symm p_u]; exact ⟨t + 1, rfl⟩
      have hxD : ((HL L hL).nodeMap.symm ^ (t + 1)) p_u ∈ listOfDarts L :=
        (mem_darts_HL_iff hL).mp ((HL L hL).node_subset_darts hpu_D hxm)
      have hxfst : (((HL L hL).nodeMap.symm ^ (t + 1)) p_u).1 = F₀.reverse[i.val]'i.isLt :=
        node_fst_eq hL hGN hpu_L hxm
      refine ⟨hxD, ?_, hxfst⟩
      intro hxF₀
      -- Only one dart in `listPairs F₀` starts at `F₀.reverse[i.val]`, namely `p_u`!
      obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hxF₀
      obtain ⟨b, hb, heb⟩ := List.mem_iff_getElem.mp hpu_F₀
      have haF : a < F₀.length := by rw [← listPairs_length]; exact ha
      have hbF : b < F₀.length := by rw [← listPairs_length]; exact hb
      have ea := hea.symm.trans (listPairs_getElem haF)
      have eb := heb.symm.trans (listPairs_getElem hbF)
      have hab : a = b := (List.Nodup.getElem_inj_iff hnd).mp
        ((congrArg Prod.fst ea).symm.trans (hxfst.trans (congrArg Prod.fst eb)))
      subst hab
      have hxeq : ((HL L hL).nodeMap.symm ^ (t + 1)) p_u = p_u := ea.trans eb.symm
      have := hns_inj (t + 1) 0 (by omega) (by omega) (by simpa using hxeq)
      omega
  · intro v hv
    rw [hplaced_eq]
    have hv' : v < F₀.length := hv
    have hlp := listPairs_getElem hv'
    refine ⟨(F₀[v]'hv', F₀[(v + 1) % F₀.length]'(Nat.mod_lt _ hpos)), ?_, ?_⟩
    · rw [← hlp]; exact List.getElem_mem _
    · simp only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv']; rfl
  · -- `placed_conn` on a single face `F₀`: every dart reaches every other dart by `faceMap` steps!
    intro x hx y hy
    rw [hplaced_eq] at hx hy
    have hfy : y ∈ (HL L hL).face x := by rw [face_HL_eq_listPairs hL hF₀ hnd hx]; exact hy
    obtain ⟨k, rfl⟩ := hfy
    refine ⟨fun i => ((HL L hL).faceMap ^ i) x, k, ?_, by simp, rfl, fun i _ => ?_⟩
    · rw [(HL L hL).isContour_iff]; intro i _
      left; rw [pow_succ', Equiv.Perm.mul_apply]
    · rw [hplaced_eq]
      have hmem : ((HL L hL).faceMap ^ i) x ∈ (HL L hL).face x := ⟨i, rfl⟩
      rwa [face_HL_eq_listPairs hL hF₀ hnd hx] at hmem

/-! ## §5 Termination Theorem (`embeds_holes_nil_iso`) -/

/-- When all holes are closed (`P.holes = []`), `placedDarts P φ` covers ALL darts of `L`,
and `P.finals` is face-graph isomorphic (`iso_fgraph`) to `L`! -/
theorem embeds_holes_nil_iso {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hRest : StaticIsRestricted (HL L hL)) {φ : ℕ → ℕ}
    (hemb : Embeds P L hL φ) (hnil : P.holes = []) :
    isoFgraph P.finals L := by
  -- 1. `placedDarts P φ` is closed under `e`, `f`, `n`, and nonempty, so by Connected it equals ALL
  -- darts!
  have hhd_nil : holeDarts P φ = [] := by simp [holeDarts, hnil]
  have he_closed : ∀ d ∈ placedDarts P φ, (HL L hL).edgeMap d ∈ placedDarts P φ := by
    intro d hd
    have hdL := placedDarts_subset_listOfDarts hemb hd
    rw [edgeMap_HL hL hdL]
    by_contra hnot
    have hbdry : (d.2, d.1) ∈ holeDarts P φ :=
      (hemb.holes_eq_bdry (d.2, d.1)).mpr ⟨hL.2.2 d hdL, hnot, hd⟩
    rw [hhd_nil] at hbdry; simp at hbdry
  have hf_closed : ∀ d ∈ placedDarts P φ, (HL L hL).faceMap d ∈ placedDarts P φ :=
    fun d hd => placedDarts_faceMap_closed hUniq hemb hd
  have hn_closed : ∀ d ∈ placedDarts P φ, (HL L hL).nodeMap d ∈ placedDarts P φ := by
    intro d hd
    have hdL := placedDarts_subset_listOfDarts hemb hd
    have hfi : (HL L hL).faceMap.symm d ∈ placedDarts P φ := by
      have h1 : (HL L hL).faceMap ((HL L hL).faceMap.symm d) ∈ placedDarts P φ := by
        simpa using hd
      exact (placedDarts_faceMap_iff hUniq hemb ((mem_darts_HL_iff hL).mp
        ((HL L hL).faceMap_permutes.symm.apply_mem ((mem_darts_HL_iff hL).mpr hdL)))).mp h1
    have hnef : (HL L hL).nodeMap d = (HL L hL).edgeMap ((HL L hL).faceMap.symm d) := by
      have := nodeMap_faceMap_eq_edgeMap_HL hL ((HL L hL).faceMap.symm d)
      simpa using this
    rw [hnef]; exact he_closed _ hfi
  -- Pick any dart `x₀ ∈ placedDarts P φ`
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil P.finals hemb.finals_ne_nil
  obtain ⟨F₀, hF₀L, hcong₀⟩ := hemb.finals_in_L f₀ hf₀
  have hF₀ne : F₀ ≠ [] := hL.2.1 F₀ hF₀L
  have hlen₀ : (f₀.map φ).length = F₀.length := (listPairs_cong_iff hcong₀).2
  have hlp₀_ne : listPairs (f₀.map φ) ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by
      rw [listPairs_length, hlen₀]
      exact List.length_pos_iff_ne_nil.mpr hF₀ne)
  obtain ⟨x₀, hx₀p⟩ := List.exists_mem_of_ne_nil _ hlp₀_ne
  have hx₀ : x₀ ∈ placedDarts P φ := List.mem_flatten.mpr ⟨listPairs (f₀.map φ), List.mem_map.mpr
    ⟨f₀, hf₀, rfl⟩, hx₀p⟩
  have hx₀D : x₀ ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr (placedDarts_subset_listOfDarts hemb
    hx₀)
  have hall_darts : ∀ d ∈ listOfDarts L, d ∈ placedDarts P φ := by
    intro d hd
    have hdD : d ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hd
    have hcomp_eq : (HL L hL).combComponent x₀ = (HL L hL).combComponent d := by
      have h1 : (HL L hL).combComponent x₀ ∈ (HL L hL).setOfComponents := ⟨x₀, hx₀D, rfl⟩
      have h2 : (HL L hL).combComponent d ∈ (HL L hL).setOfComponents := ⟨d, hdD, rfl⟩
      obtain ⟨C, hC⟩ := Set.ncard_eq_one.mp hRest.connected
      rw [hC] at h1 h2
      exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
    have hin : d ∈ (HL L hL).combComponent x₀ := hcomp_eq ▸ (HL L hL).mem_combComponent_self d
    obtain ⟨p, k, hp0, hpk, hp⟩ := hin
    have hstay : ∀ i ≤ k, p i ∈ placedDarts P φ := by
      intro i; induction i with
      | zero => intro _; rw [hp0]; exact hx₀
      | succ i ih =>
        intro hi
        have hst := ((HL L hL).isPath_succ p i).mp ((HL L hL).isPath_mono hp hi) |>.2
        rcases hst with h | h | h
        · rw [h]; exact he_closed _ (ih (by omega))
        · rw [h]; exact hn_closed _ (ih (by omega))
        · rw [h]; exact hf_closed _ (ih (by omega))
    rw [← hpk]; exact hstay k le_rfl
  -- 2. Prove `is_pr_Iso φ {f | f ∈ P.finals} {F | F ∈ L}` → `iso_fgraph P.finals L`!
  refine ⟨φ, Or.inl ⟨?_, ?_⟩⟩
  · -- `is_pr_Hom φ {f | f ∈ P.finals} {F | F ∈ L}`
    refine ⟨fun f hf => hemb.finals_in_L f hf, fun F hFL => ?_⟩
    have hFne : F ≠ [] := hL.2.1 F hFL
    have hFpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hFne
    have hdF : (F[0]'hFpos, F[1 % F.length]'(Nat.mod_lt _ hFpos)) ∈ listPairs F := by
      have := listPairs_getElem hFpos; rw [← this]; exact List.getElem_mem _
    have hdp := hall_darts _ (rxMemListDarts.mpr ⟨F, hFL, hdF⟩)
    obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hdp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
    obtain ⟨F', hF'L, hcong⟩ := hemb.finals_in_L f hf
    have hdF' : (F[0]'hFpos, F[1 % F.length]'(Nat.mod_lt _ hFpos)) ∈ listPairs F' :=
      (listPairs_cong_iff hcong).1 _ |>.mp hdlp
    have hplEq : listPairs F' = listPairs F :=
      flatten_nodup_inj hL.1 (List.mem_map.mpr ⟨F', hF'L, rfl⟩) (List.mem_map.mpr ⟨F, hFL, rfl⟩)
        hdF' hdF
    have hFeq : F' = F := by
      rw [← listPairs_map_fst F', ← listPairs_map_fst F, hplEq]
    exact ⟨f, hf, hFeq ▸ hcong⟩
  · -- `Set.InjOn φ (⋃ F ∈ {f | f ∈ P.finals}, {x | x ∈ F})`
    intro u hu v hv huv
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hu hv
    obtain ⟨fu, hfu, hufu⟩ := hu
    obtain ⟨fv, hfv, hvfv⟩ := hv
    exact hemb.inj (hemb.finals_verts fu hfu u hufu) (hemb.finals_verts fv hfv v hvfv) huv

/-- The vertex list contains each vertex exactly once. -/
theorem vertsF_nodup (L : fgraph ℕ) : (vertsF L).Nodup := by
  unfold vertsF
  have hloop : ∀ (l acc : List ℕ), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    intro l; induction l with
    | nil =>
      intro acc hacc
      simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
    | cons a rest ih =>
      intro acc hacc
      unfold List.eraseDupsBy.loop
      split
      · exact ih acc hacc
      · rename_i hnot
        refine ih (a :: acc) (List.nodup_cons.mpr ⟨fun ha => ?_, hacc⟩)
        have htrue : (acc.any fun x2 => a == x2) = true := List.any_eq_true.mpr ⟨a, ha,
          beq_self_eq_true a⟩
        exact Bool.noConfusion (hnot.symm.trans htrue)
  simpa [List.eraseDups, List.eraseDupsBy] using hloop L.flatten [] List.nodup_nil

end Kepler.Text.Tame.Static
