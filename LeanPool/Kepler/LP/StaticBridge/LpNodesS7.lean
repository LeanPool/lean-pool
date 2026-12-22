/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpNodesS7, AllHlpS7Static
module

public import LeanPool.Kepler.Graphs.GoodList.GoodListDefs
public import LeanPool.Kepler.LP.DenseCore.Fleet.S7Partition
public import LeanPool.Kepler.LP.DenseCore.Fleet.Waves.WM2500Sound
public import LeanPool.Kepler.LP.DenseCore.Fleet.Waves.WM2501Sound
public import LeanPool.Kepler.LP.DenseCore.Fleet.Waves.WM300Sound
public import LeanPool.Kepler.LP.DenseCore.Fleet.Waves.WMx00Sound
public import LeanPool.Kepler.LP.DenseCore.SoundGeo
public import LeanPool.Kepler.LP.GeoCore.LpNodesCheck
public import LeanPool.Kepler.LP.StaticBridge.NodesS7.Base

/-! ### Section: `LpNodesS7` -/

@[expose] public section

section
namespace Kepler.LP.StaticBridge

open Kepler.Graphs (fgraph)
open Kepler.Assembly (listPairs listOfDarts GoodList nList prevEl findFaceDarts)
open Kepler.Text (orbitMap)
open Kepler.Text.TameLp (GoodListNodesTl hypermapOfList
  darts_hypermapOfList idxOf_getElem li_idxOf_congr getD_eq_getElem_of_lt)
open Kepler.Text.LP.GeoCore.Nodes (iterNList iterNList_add iterNList_mem iterNList_fst
  mem_orbitMap_iff_iterNList fst_mem_listOfElements)
open Kepler.Text.LP.DenseCore (tameArchiveListsS7)
open Kepler.Text.LP.DenseCore.Fleet.S7Partition (s7_partition_mem m3All m25All mxAll)
open Kepler.LP.StaticBridge.NodesS7

/-! ## §1 `prevEl` from adjacent / wrap-around pairs in `listPairs` -/

private theorem prevEl_of_adj {s s1 s2 : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hN : s.Nodup) (hs : s = s1 ++ a :: b :: s2) :
    prevEl s b = a := by
  have hb : b ∈ s := by rw [hs]; simp
  have hlt1 : s1.length + 1 < s.length := by rw [hs]; simp
  have hget1 : s[s1.length + 1]'hlt1 = b := by
    subst hs
    rw [List.getElem_append_right (by omega)]
    have hsub : s1.length + 1 - s1.length = 1 := by omega
    simp [hsub]
  have hidx : s.idxOf b = s1.length + 1 := by
    rw [← hget1]
    exact idxOf_getElem hN hlt1
  unfold prevEl
  have hnb : ¬ (b ∉ s) := not_not.mpr hb
  simp only [hnb, ↓reduceIte, li_idxOf_congr, hidx]
  have hlt0 : s1.length < s.length := by omega
  rw [show s1.length + 1 - 1 = s1.length from by omega,
    getD_eq_getElem_of_lt hlt0]
  subst hs
  rw [List.getElem_append_right (by omega)]
  simp

private theorem prevEl_of_head_last {s s1 : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hs : s = b :: (s1 ++ [a])) :
    prevEl s b = a := by
  have hb : b ∈ s := by rw [hs]; simp
  unfold prevEl
  have hnb : ¬ (b ∉ s) := not_not.mpr hb
  simp only [hnb, ↓reduceIte, li_idxOf_congr]
  subst hs
  rw [List.idxOf_cons_self]
  simp [List.getLastD]

/-! ## §2 `faceTriples` soundness and coverage -/

private theorem faceTriplesLoop_spec (first second : ℕ) :
    ∀ (l : List ℕ) (prev : ℕ) (pre : List (ℕ × ℕ)) (s : List (ℕ × ℕ)),
      s.Nodup →
      (hne : l ≠ []) →
      s = pre ++ (prev, l.head hne) :: l.zip (l.tail ++ [first]) →
      (∃ pre', pre ++ [(prev, l.head hne)] = (first, second) :: pre') →
      (∀ u v w, (u, v, w) ∈ faceTriplesLoop first second prev l →
        (u, v) ∈ s ∧ prevEl s (u, v) = (w, u)) ∧
      (∀ d ∈ (first, second) :: l.zip (l.tail ++ [first]),
        ∃ w, (d.1, d.2, w) ∈ faceTriplesLoop first second prev l) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons cur rest ih =>
    cases rest with
    | nil =>
      intro prev pre s hN _ hs ⟨pre', hhead⟩
      simp only [List.head_cons, List.tail_cons, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right] at hs hhead ⊢
      constructor
      · intro u v w hm
        simp only [faceTriplesLoop, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨by rw [hs]; simp, prevEl_of_adj hN hs⟩
        · have hs2 : s = (u, v) :: (pre' ++ [(w, u)]) := by
            rw [hs, show pre ++ (prev, w) :: [(w, u)] = (pre ++ [(prev, w)]) ++ [(w, u)] by simp,
              hhead, List.cons_append]
          exact ⟨by rw [hs2]; simp, prevEl_of_head_last hs2⟩
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨cur, by simp [faceTriplesLoop]⟩
        · exact ⟨prev, by simp [faceTriplesLoop]⟩
    | cons next rest' =>
      intro prev pre s hN _ hs ⟨pre', hhead⟩
      simp only [List.head_cons, List.tail_cons, List.cons_append, List.zip_cons_cons] at hs hhead ⊢
      have hne' : next :: rest' ≠ [] := List.cons_ne_nil _ _
      have hs' : s = (pre ++ [(prev, cur)]) ++ (cur, next) :: (next :: rest').zip (rest' ++ [first])
        := by
        simpa [List.append_assoc] using hs
      have hhead' : ∃ pre'', (pre ++ [(prev, cur)]) ++ [(cur, next)] = (first, second) :: pre'' :=
        ⟨pre' ++ [(cur, next)], by rw [hhead, List.cons_append]⟩
      have hrec := ih cur (pre ++ [(prev, cur)]) s hN hne' hs' hhead'
      constructor
      · intro u v w hm
        simp only [faceTriplesLoop, List.mem_cons] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | hm'
        · exact ⟨by rw [hs]; simp, prevEl_of_adj hN hs⟩
        · exact hrec.1 u v w hm'
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd'
        · obtain ⟨w, hw⟩ := hrec.2 (first, second) (List.mem_cons_self ..)
          exact ⟨w, List.mem_cons_of_mem _ hw⟩
        · exact ⟨prev, List.mem_cons_self ..⟩
        · obtain ⟨w, hw⟩ := hrec.2 d (List.mem_cons_of_mem _ hd')
          exact ⟨w, List.mem_cons_of_mem _ hw⟩

private theorem faceTriples_spec {f : List ℕ} (hN : (listPairs f).Nodup) :
    (∀ u v w, (u, v, w) ∈ faceTriples f →
      (u, v) ∈ listPairs f ∧ prevEl (listPairs f) (u, v) = (w, u)) ∧
    (∀ d ∈ listPairs f, ∃ w, (d.1, d.2, w) ∈ faceTriples f) := by
  cases f with
  | nil =>
    simp [faceTriples, listPairs]
  | cons a rest =>
    cases rest with
    | nil =>
      constructor
      · intro u v w hm
        simp only [faceTriples, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        have hlp : listPairs [w] = [(w, w)] := rfl
        rw [hlp]
        exact ⟨by simp, by unfold prevEl; simp⟩
      · intro d hd
        have hlp : listPairs [a] = [(a, a)] := rfl
        rw [hlp, List.mem_singleton] at hd
        subst hd
        exact ⟨a, by simp [faceTriples]⟩
    | cons b rest' =>
      have hlp : listPairs (a :: b :: rest') =
          [] ++ (a, b) :: (b :: rest').zip (rest' ++ [a]) := by
        simp [listPairs]
      exact faceTriplesLoop_spec a b (b :: rest') a [] (listPairs (a :: b :: rest'))
        hN (List.cons_ne_nil _ _) hlp ⟨[], rfl⟩

/-! ## §3 `faceTriples` and `nList` correspondence -/

private theorem find?_eq_some_of_nodup :
    ∀ {L : fgraph ℕ} {f : List ℕ} {d : ℕ × ℕ},
      (L.map listPairs).flatten.Nodup → f ∈ L → d ∈ listPairs f →
      L.find? (fun l => decide (d ∈ listPairs l)) = some f
  | [], _, _, _, hf, _ => by cases hf
  | x :: xs, f, d, hN, hf, hd => by
    rw [List.map_cons, List.flatten_cons, List.nodup_append] at hN
    simp only [List.find?]
    by_cases hdx : d ∈ listPairs x
    · rw [decide_eq_true hdx]
      rcases List.mem_cons.mp hf with rfl | hf'
      · rfl
      · exfalso
        have hm : d ∈ (xs.map listPairs).flatten :=
          List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, hf', rfl⟩, hd⟩
        exact hN.2.2 d hdx d hm rfl
    · rw [decide_eq_false hdx]
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd hd hdx
      · exact find?_eq_some_of_nodup hN.2.1 hf' hd

private theorem listPairs_nodup_of_mem {L : fgraph ℕ} (hN : (listOfDarts L).Nodup)
    {f : List ℕ} (hf : f ∈ L) : (listPairs f).Nodup :=
  (List.nodup_flatten.mp hN).1 (listPairs f) (List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem nList_of_mem_faceTriples {L : fgraph ℕ} (hL : GoodList L)
    {f : List ℕ} (hf : f ∈ L) {u v w : ℕ} (htf : (u, v, w) ∈ faceTriples f) :
    (u, v) ∈ listOfDarts L ∧ nList L (u, v) = (u, w) := by
  have hNf : (listPairs f).Nodup := listPairs_nodup_of_mem hL.1 hf
  obtain ⟨hmem, hprev⟩ := (faceTriples_spec hNf).1 u v w htf
  have hdart : (u, v) ∈ listOfDarts L :=
    List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, hf, rfl⟩, hmem⟩
  have hfind : findFaceDarts L (u, v) = listPairs f := by
    unfold findFaceDarts
    rw [find?_eq_some_of_nodup hL.1 hf hmem, Option.getD_some]
  refine ⟨hdart, ?_⟩
  unfold nList
  rw [hfind, hprev]
  rfl

private theorem exists_triple_of_mem_listOfDarts {L : fgraph ℕ} (hL : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    ∃ f ∈ L, ∃ w, (d.1, d.2, w) ∈ faceTriples f := by
  obtain ⟨ps, hps, hdp⟩ := List.mem_flatten.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps
  have hNf : (listPairs f).Nodup := listPairs_nodup_of_mem hL.1 hf
  obtain ⟨w, hw⟩ := (faceTriples_spec hNf).2 d hdp
  exact ⟨f, hf, w, hw⟩

/-! ## §4 `Buckets4` radix-trie soundness -/

private def noFail4 : Buckets4 → Bool
  | .empty => true
  | .fail => false
  | .node _ c0 c1 c2 c3 => noFail4 c0 && noFail4 c1 && noFail4 c2 && noFail4 c3

private theorem checkBuckets4_spec :
    ∀ (bk : Buckets4) (fuel u : ℕ),
      checkBuckets4 bk = true →
      noFail4 bk = true ∧ checkVertWheel (lookup4 fuel u bk) = true
  | .empty, fuel, u, _ => ⟨rfl, by cases fuel <;> cases u <;> rfl⟩
  | .fail, _, _, h => by cases h
  | .node h c0 c1 c2 c3, fuel, u, hchk => by
    simp only [checkBuckets4, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hh, h0⟩, h1⟩, h2⟩, h3⟩
    have s0 := checkBuckets4_spec c0 (fuel - 1) (u / 4) h0
    have s1 := checkBuckets4_spec c1 (fuel - 1) (u / 4) h1
    have s2 := checkBuckets4_spec c2 (fuel - 1) (u / 4) h2
    have s3 := checkBuckets4_spec c3 (fuel - 1) (u / 4) h3
    refine ⟨by simp [noFail4, s0.1, s1.1, s2.1, s3.1], ?_⟩
    cases fuel with
    | zero =>
      cases u with
      | zero => exact hh
      | succ _ => rfl
    | succ fuel' =>
      cases u with
      | zero => exact hh
      | succ _ =>
        dsimp only [lookup4]
        split
        · exact s0.2
        · split
          · exact s1.2
          · split
            · exact s2.2
            · exact s3.2

private theorem noFail4_insert4 :
    ∀ (fuel u : ℕ) (e : ℕ × ℕ) (bk : Buckets4),
      noFail4 (insert4 fuel u e bk) = true → noFail4 bk = true
  | _, _, _, .fail, h => by simp [insert4, noFail4] at h
  | _, _, _, .empty, _ => rfl
  | _, 0, _, .node _ _ _ _ _, h => by simpa [insert4, noFail4] using h
  | 0, _ + 1, _, .node _ _ _ _ _, h => by cases h
  | fuel + 1, u + 1, e, .node h c0 c1 c2 c3, hnf => by
    simp only [insert4] at hnf
    simp only [noFail4, Bool.and_eq_true]
    split at hnf
    · simp only [noFail4, Bool.and_eq_true] at hnf
      exact ⟨⟨⟨noFail4_insert4 fuel ((u + 1) / 4) e c0 hnf.1.1.1, hnf.1.1.2⟩, hnf.1.2⟩, hnf.2⟩
    · split at hnf
      · simp only [noFail4, Bool.and_eq_true] at hnf
        exact ⟨⟨⟨hnf.1.1.1, noFail4_insert4 fuel ((u + 1) / 4) e c1 hnf.1.1.2⟩, hnf.1.2⟩, hnf.2⟩
      · split at hnf
        · simp only [noFail4, Bool.and_eq_true] at hnf
          exact ⟨⟨⟨hnf.1.1.1, hnf.1.1.2⟩, noFail4_insert4 fuel ((u + 1) / 4) e c2 hnf.1.2⟩, hnf.2⟩
        · simp only [noFail4, Bool.and_eq_true] at hnf
          exact ⟨⟨⟨hnf.1.1.1, hnf.1.1.2⟩, hnf.1.2⟩, noFail4_insert4 fuel ((u + 1) / 4) e c3 hnf.2⟩

private theorem lookup4_insert4 :
    ∀ (fuel u : ℕ) (e : ℕ × ℕ) (bk : Buckets4) (u' : ℕ) (e' : ℕ × ℕ),
      noFail4 bk = true →
      noFail4 (insert4 fuel u e bk) = true →
      (e' ∈ lookup4 fuel u' (insert4 fuel u e bk) ↔
        (u' = u ∧ e' = e) ∨ e' ∈ lookup4 fuel u' bk)
  | fuel, 0, e, bk, u', e', hbk, _ => by
    cases bk with
    | fail => cases hbk
    | empty =>
      cases u' <;> cases fuel <;> simp [insert4, lookup4]
    | node h c0 c1 c2 c3 =>
      cases u' with
      | zero => cases fuel <;> simp [insert4, lookup4]
      | succ _ =>
        cases fuel with
        | zero => simp [insert4, lookup4]
        | succ fuel' =>
          simp only [insert4, lookup4]
          constructor
          · exact Or.inr
          · rintro (⟨h0, _⟩ | hm)
            · cases h0
            · exact hm
  | 0, u + 1, e, bk, u', e', hbk, hnf => by
    cases bk with
    | fail => cases hbk
    | empty => cases hnf
    | node _ _ _ _ _ => cases hnf
  | fuel + 1, u + 1, e, bk, 0, e', hbk, _ => by
    cases bk with
    | fail => cases hbk
    | empty =>
      simp only [insert4]
      split
      · simp [lookup4]
      · split
        · simp [lookup4]
        · split <;> simp [lookup4]
    | node h c0 c1 c2 c3 =>
      simp only [insert4]
      split
      · simp [lookup4]
      · split
        · simp [lookup4]
        · split <;> simp [lookup4]
  | fuel + 1, u + 1, e, bk, u' + 1, e', hbk, hnf => by
    have mod_cases : ∀ x : ℕ, x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    cases bk with
    | fail => cases hbk
    | empty =>
      rcases mod_cases (u + 1) with hu | hu | hu | hu <;>
      rcases mod_cases (u' + 1) with hu' | hu' | hu' | hu' <;>
      simp only [insert4, noFail4, Bool.and_eq_true, lookup4, Nat.beq_eq,
        Nat.succ_eq_add_one, hu, hu', ↓reduceIte, Nat.reduceEqDiff] at hnf ⊢ <;>
      first
      | (rw [lookup4_insert4 fuel _ e .empty _ e' rfl hnf.1.1.1];
         simp only [lookup4, List.not_mem_nil, or_false,
           show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (rw [lookup4_insert4 fuel _ e .empty _ e' rfl hnf.1.1.2];
         simp only [lookup4, List.not_mem_nil, or_false,
           show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (rw [lookup4_insert4 fuel _ e .empty _ e' rfl hnf.1.2];
         simp only [lookup4, List.not_mem_nil, or_false,
           show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (rw [lookup4_insert4 fuel _ e .empty _ e' rfl hnf.2];
         simp only [lookup4, List.not_mem_nil, or_false,
           show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (simp only [List.not_mem_nil, or_false, false_iff, not_and]; intro heq; omega)
    | node h c0 c1 c2 c3 =>
      simp only [noFail4, Bool.and_eq_true] at hbk
      rcases mod_cases (u + 1) with hu | hu | hu | hu <;>
      rcases mod_cases (u' + 1) with hu' | hu' | hu' | hu' <;>
      simp only [insert4, noFail4, Bool.and_eq_true, lookup4, Nat.beq_eq,
        Nat.succ_eq_add_one, hu, hu', ↓reduceIte, Nat.reduceEqDiff] at hnf ⊢ <;>
      first
      | (rw [lookup4_insert4 fuel _ e c0 _ e' hbk.1.1.1 hnf.1.1.1];
         simp only [show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (rw [lookup4_insert4 fuel _ e c1 _ e' hbk.1.1.2 hnf.1.1.2];
         simp only [show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (rw [lookup4_insert4 fuel _ e c2 _ e' hbk.1.2 hnf.1.2];
         simp only [show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (rw [lookup4_insert4 fuel _ e c3 _ e' hbk.2 hnf.2];
         simp only [show ((u' + 1) / 4 = (u + 1) / 4) ↔ (u' = u) by omega])
      | (have hne : u' ≠ u := by omega
         simp [hne])

private theorem addFaceLoop4_spec (first second : ℕ) :
    ∀ (l : List ℕ) (prev : ℕ) (bk : Buckets4),
      noFail4 (addFaceLoop4 first second prev l bk) = true →
      noFail4 bk = true ∧ ∀ u' e',
        (e' ∈ lookup4 8 u' (addFaceLoop4 first second prev l bk) ↔
          (u', e'.1, e'.2) ∈ faceTriplesLoop first second prev l ∨ e' ∈ lookup4 8 u' bk)
  | [], _, bk, hnf => ⟨hnf, fun _ _ => by simp [addFaceLoop4, faceTriplesLoop]⟩
  | [last], prev, bk, hnf => by
    simp only [addFaceLoop4] at hnf ⊢
    have hnf1 : noFail4 (insert4 8 first (second, last) bk) = true :=
      noFail4_insert4 8 last (first, prev) _ hnf
    have hbk : noFail4 bk = true := noFail4_insert4 8 first (second, last) bk hnf1
    refine ⟨hbk, fun u' e' => ?_⟩
    rw [lookup4_insert4 8 last (first, prev) _ u' e' hnf1 hnf,
        lookup4_insert4 8 first (second, last) bk u' e' hbk hnf1]
    simp only [faceTriplesLoop, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm)
      · exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inr hm
    · rintro ((⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩) | hm)
      · left; exact ⟨rfl, Prod.ext h1 h2⟩
      · right; left; exact ⟨rfl, Prod.ext h1 h2⟩
      · right; right; exact hm
  | cur :: next :: rest, prev, bk, hnf => by
    simp only [addFaceLoop4] at hnf ⊢
    have hrec := addFaceLoop4_spec first second (next :: rest) cur
      (insert4 8 cur (next, prev) bk) hnf
    have hnf1 : noFail4 (insert4 8 cur (next, prev) bk) = true := hrec.1
    have hbk : noFail4 bk = true := noFail4_insert4 8 cur (next, prev) bk hnf1
    refine ⟨hbk, fun u' e' => ?_⟩
    rw [hrec.2 u' e', lookup4_insert4 8 cur (next, prev) bk u' e' hbk hnf1]
    simp only [faceTriplesLoop, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (hm | ⟨rfl, rfl⟩ | hm)
      · exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr hm
    · rintro ((⟨rfl, h1, h2⟩ | hm) | hm)
      · right; left; exact ⟨rfl, Prod.ext h1 h2⟩
      · left; exact hm
      · right; right; exact hm

private theorem addFace4_spec :
    ∀ (f : List ℕ) (bk : Buckets4),
      noFail4 (addFace4 f bk) = true →
      noFail4 bk = true ∧ ∀ u' e',
        (e' ∈ lookup4 8 u' (addFace4 f bk) ↔
          (u', e'.1, e'.2) ∈ faceTriples f ∨ e' ∈ lookup4 8 u' bk)
  | [], bk, hnf => ⟨hnf, fun _ _ => by simp [addFace4, faceTriples]⟩
  | [a], bk, hnf => by
    simp only [addFace4] at hnf ⊢
    have hbk := noFail4_insert4 8 a (a, a) bk hnf
    refine ⟨hbk, fun u' e' => ?_⟩
    rw [lookup4_insert4 8 a (a, a) bk u' e' hbk hnf]
    simp only [faceTriples, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | hm)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr hm
    · rintro (⟨rfl, h1, h2⟩ | hm)
      · exact Or.inl ⟨rfl, Prod.ext h1 h2⟩
      · exact Or.inr hm
  | a :: b :: rest, bk, hnf =>
    addFaceLoop4_spec a b (b :: rest) a bk hnf

private theorem buildBuckets4_spec :
    ∀ (L : List (List ℕ)) (bk : Buckets4),
      noFail4 (buildBuckets4 L bk) = true →
      noFail4 bk = true ∧ ∀ u' e',
        (e' ∈ lookup4 8 u' (buildBuckets4 L bk) ↔
          (∃ f ∈ L, (u', e'.1, e'.2) ∈ faceTriples f) ∨ e' ∈ lookup4 8 u' bk)
  | [], bk, hnf => ⟨hnf, fun _ _ => by simp [buildBuckets4]⟩
  | f :: fs, bk, hnf => by
    simp only [buildBuckets4] at hnf ⊢
    have hrec := buildBuckets4_spec fs (addFace4 f bk) hnf
    have hadd := addFace4_spec f bk hrec.1
    refine ⟨hadd.1, fun u' e' => ?_⟩
    rw [hrec.2 u' e', hadd.2 u' e']
    constructor
    · rintro (⟨g, hg, htg⟩ | htf | hm)
      · exact Or.inl ⟨g, List.mem_cons_of_mem _ hg, htg⟩
      · exact Or.inl ⟨f, List.mem_cons_self .., htf⟩
      · exact Or.inr hm
    · rintro (⟨g, hg, htg⟩ | hm)
      · rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inr (Or.inl htg)
        · exact Or.inl ⟨g, hg', htg⟩
      · exact Or.inr (Or.inr hm)

/-! ## §5 Cycle checker soundness (`nodesWheelB` → `GoodListNodesTl`) -/

private theorem popEdge_spec {cur : ℕ} :
    ∀ {rem : List (ℕ × ℕ)} {nxt : ℕ} {rem' : List (ℕ × ℕ)},
      popEdge cur rem = some (nxt, rem') →
      (cur, nxt) ∈ rem ∧ ∀ e ∈ rem, e = (cur, nxt) ∨ e ∈ rem'
  | [], _, _, h => by cases h
  | (v, w) :: rest, nxt, rem', h => by
    unfold popEdge at h
    by_cases hv : Nat.beq v cur = true
    · have hveq : v = cur := Nat.eq_of_beq_eq_true hv
      subst hveq
      simp only [hv, ↓reduceIte] at h
      cases h
      exact ⟨List.mem_cons_self .., fun e he => List.mem_cons.mp he⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : popEdge cur rest with
      | none => rw [hp] at h; cases h
      | some val =>
        rcases val with ⟨w', rest'⟩
        rw [hp] at h
        cases h
        obtain ⟨hmem, hsub⟩ := popEdge_spec hp
        refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hsub e hrest with rfl | hr'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hr')

private theorem popEdge_sub {cur : ℕ} :
    ∀ {rem : List (ℕ × ℕ)} {nxt : ℕ} {rem' : List (ℕ × ℕ)},
      popEdge cur rem = some (nxt, rem') →
      ∀ e ∈ rem', e ∈ rem
  | [], _, _, h, _, _ => by cases h
  | (v, w) :: rest, nxt, rem', h, e, he => by
    unfold popEdge at h
    by_cases hv : Nat.beq v cur = true
    · simp only [hv, ↓reduceIte] at h; cases h; exact List.mem_cons_of_mem _ he
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : popEdge cur rest with
      | none => rw [hp] at h; cases h
      | some val =>
        rcases val with ⟨w', rest'⟩
        rw [hp] at h; cases h
        rcases List.mem_cons.mp he with rfl | he'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (popEdge_sub hp e he')

private theorem iterNList_succ_left (L : fgraph ℕ) (k : ℕ) (d : ℕ × ℕ) :
    iterNList L (k + 1) d = iterNList L k (nList L d) := by
  have h1 := iterNList_add L 1 k d
  rw [Nat.add_comm] at h1
  simpa [iterNList] using h1

private theorem walkCycle_spec (L : fgraph ℕ) (u target : ℕ) :
    ∀ (k cur : ℕ) (rem : List (ℕ × ℕ)),
      walkCycle target k cur rem = true →
      (∀ e ∈ rem, nList L (u, e.1) = (u, e.2)) →
      iterNList L k (u, cur) = (u, target) ∧
      ∀ e ∈ rem, ∃ j < k, iterNList L j (u, cur) = (u, e.1)
  | 0, cur, [], h, _ => by
    unfold walkCycle at h
    have heq : cur = target := Nat.eq_of_beq_eq_true h
    subst heq
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | 0, _, _ :: _, h, _ => by cases h
  | k + 1, cur, rem, h, hstep => by
    unfold walkCycle at h
    cases hp : popEdge cur rem with
    | none => rw [hp] at h; cases h
    | some val =>
      rcases val with ⟨nxt, rem'⟩
      rw [hp] at h
      obtain ⟨hmem, hsub⟩ := popEdge_spec hp
      have hn : nList L (u, cur) = (u, nxt) := hstep (cur, nxt) hmem
      have hstep' : ∀ e ∈ rem', nList L (u, e.1) = (u, e.2) :=
        fun e he => hstep e (popEdge_sub hp e he)
      obtain ⟨hend, hcov⟩ := walkCycle_spec L u target k nxt rem' h hstep'
      refine ⟨by rw [iterNList_succ_left, hn, hend], ?_⟩
      intro e he
      rcases hsub e he with rfl | he'
      · exact ⟨0, Nat.zero_lt_succ k, rfl⟩
      · obtain ⟨j, hj, hje⟩ := hcov e he'
        exact ⟨j + 1, Nat.succ_lt_succ hj, by rw [iterNList_succ_left, hn, hje]⟩

private theorem orbitMap_eq_class_of_nodesWheelB {L : fgraph ℕ} (hL : GoodList L)
    (hB : nodesWheelB L = true) {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    orbitMap (hypermapOfList L hL).nodeMap d = {e | e ∈ listOfDarts L ∧ e.1 = d.1} := by
  have hchk := checkBuckets4_spec (buildBuckets4 L .empty) 8 d.1 hB
  have hbk := buildBuckets4_spec L .empty hchk.1
  have hcw : checkVertWheel (lookup4 8 d.1 (buildBuckets4 L .empty)) = true := hchk.2
  have hmem_iff : ∀ e' : ℕ × ℕ,
      e' ∈ lookup4 8 d.1 (buildBuckets4 L .empty) ↔
        ∃ f ∈ L, (d.1, e'.1, e'.2) ∈ faceTriples f := by
    intro e'
    rw [hbk.2 d.1 e']
    simp [lookup4]
  obtain ⟨fd, hfd, wd, htd⟩ := exists_triple_of_mem_listOfDarts hL hd
  have hd_in_fv : (d.2, wd) ∈ lookup4 8 d.1 (buildBuckets4 L .empty) :=
    (hmem_iff (d.2, wd)).mpr ⟨fd, hfd, htd⟩
  cases hfv : lookup4 8 d.1 (buildBuckets4 L .empty) with
  | nil => rw [hfv] at hd_in_fv; cases hd_in_fv
  | cons p0 rest =>
    rcases p0 with ⟨v0, w0⟩
    rw [hfv] at hcw
    unfold checkVertWheel at hcw
    have hstep_all : ∀ e ∈ (v0, w0) :: rest, nList L (d.1, e.1) = (d.1, e.2) := by
      intro e he
      rw [← hfv] at he
      obtain ⟨f, hf, htf⟩ := (hmem_iff e).mp he
      exact (nList_of_mem_faceTriples hL hf htf).2
    have hstep0 : nList L (d.1, v0) = (d.1, w0) := hstep_all (v0, w0) (List.mem_cons_self ..)
    have hstep_rest : ∀ e ∈ rest, nList L (d.1, e.1) = (d.1, e.2) :=
      fun e he => hstep_all e (List.mem_cons_of_mem _ he)
    obtain ⟨hend, hcov⟩ := walkCycle_spec L d.1 v0 rest.length w0 rest hcw hstep_rest
    let M := rest.length + 1
    have hcyc : iterNList L M (d.1, v0) = (d.1, v0) := by
      change iterNList L (rest.length + 1) (d.1, v0) = (d.1, v0)
      rw [iterNList_succ_left, hstep0, hend]
    have hreach : ∀ e : ℕ × ℕ, e ∈ listOfDarts L → e.1 = d.1 →
        ∃ j < M, iterNList L j (d.1, v0) = e := by
      intro e he he1
      obtain ⟨fe, hfe, we, hte⟩ := exists_triple_of_mem_listOfDarts hL he
      rw [he1] at hte
      have hmem_fv : (e.2, we) ∈ (v0, w0) :: rest := by
        rw [← hfv]; exact (hmem_iff (e.2, we)).mpr ⟨fe, hfe, hte⟩
      rcases List.mem_cons.mp hmem_fv with h0 | hr
      · cases h0
        exact ⟨0, Nat.zero_lt_succ _, Prod.ext he1.symm rfl⟩
      · obtain ⟨j, hj, hje⟩ := hcov (e.2, we) hr
        exact ⟨j + 1, Nat.succ_lt_succ hj, by
          rw [iterNList_succ_left, hstep0, hje]
          exact Prod.ext he1.symm rfl⟩
    ext e
    constructor
    · intro he
      obtain ⟨k, hk⟩ := (mem_orbitMap_iff_iterNList hL hd e).mp he
      rw [← hk]
      exact ⟨iterNList_mem hL hd k, iterNList_fst hL hd k⟩
    · rintro ⟨he, he1⟩
      obtain ⟨jd, hjd, hjd_eq⟩ := hreach d hd rfl
      obtain ⟨je, _, hje_eq⟩ := hreach e he he1
      refine (mem_orbitMap_iff_iterNList hL hd e).mpr ⟨je + (M - jd), ?_⟩
      calc iterNList L (je + (M - jd)) d
          = iterNList L ((M - jd) + je) d := by rw [Nat.add_comm]
        _ = iterNList L je (iterNList L (M - jd) d) := iterNList_add L (M - jd) je d
        _ = iterNList L je (iterNList L (M - jd) (iterNList L jd (d.1, v0))) := by rw [hjd_eq]
        _ = iterNList L je (iterNList L (jd + (M - jd)) (d.1, v0)) := by rw [← iterNList_add L jd (M
          - jd) (d.1, v0)]
        _ = iterNList L je (iterNList L M (d.1, v0)) := by rw [Nat.add_sub_cancel' (Nat.le_of_lt
          hjd)]
        _ = iterNList L je (d.1, v0) := by rw [hcyc]
        _ = e := hje_eq

/-- **Soundness of `nodesWheelB`**: `nodesWheelB L = true → GoodListNodesTl L hL`. -/
theorem goodListNodesTl_of_nodesWheelB {L : fgraph ℕ} (hL : GoodList L)
    (hB : nodesWheelB L = true) :
    GoodListNodesTl L hL := by
  change (hypermapOfList L hL).nodeSet = Kepler.Text.TameLp.nodesOfListSet L
  apply Set.Subset.antisymm
  · intro O hO
    have hO' : O ∈ Kepler.Text.setOfOrbits (hypermapOfList L hL).darts
        (hypermapOfList L hL).nodeMap := hO
    unfold Kepler.Text.setOfOrbits at hO'
    obtain ⟨d, hdF, hOeq⟩ := hO'
    have hdL : d ∈ listOfDarts L := by
      have h1 : d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := Finset.mem_coe.mpr hdF
      rwa [darts_hypermapOfList] at h1
    have horb := orbitMap_eq_class_of_nodesWheelB hL hB hdL
    refine ⟨d.1, fst_mem_listOfElements hdL, ?_⟩
    change ({d' | d' ∈ listOfDarts L ∧ d'.1 = d.1} : Set (ℕ × ℕ)) = O
    rw [← hOeq, ← horb]
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := hO
    obtain ⟨d, hdL, hd1⟩ := Kepler.Text.LP.GeoCore.Cond.lpElementsCoverage hx
    have horb := orbitMap_eq_class_of_nodesWheelB hL hB hdL
    refine ⟨d, Finset.mem_coe.mpr (List.mem_toFinset.mpr hdL), ?_⟩
    change orbitMap (hypermapOfList L hL).nodeMap d
      = ({d' | d' ∈ listOfDarts L ∧ d'.1 = x} : Set (ℕ × ℕ))
    rw [horb, hd1]

/-! ## §6 Master 576-Graph S2b Archive Check (`goodListArchiveS7` + `goodListNodesArchiveS7`) -/

private noncomputable def goodAndNodesB (L : List (List Nat)) : Bool :=
  Kepler.Assembly.goodListBK L && nodesWheelB L

private theorem ok_goodAndNodes_tri :
    (Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux []).all goodAndNodesB = true := by
  decide +kernel

private theorem ok_goodAndNodes_quad :
    (Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux []).all goodAndNodesB = true := by
  decide +kernel

private theorem ok_goodAndNodes_pent :
    (Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux []).all goodAndNodesB = true := by
  decide +kernel

private theorem ok_goodAndNodes_hex :
    (Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux []).all goodAndNodesB = true := by
  decide +kernel

private theorem ok_goodAndNodes_all :
    tameArchiveListsS7.all goodAndNodesB = true := by
  change (Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux [] ++
        Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux [] ++
        Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux [] ++
        Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux []).all goodAndNodesB = true
  simp only [List.all_append, ok_goodAndNodes_tri, ok_goodAndNodes_quad,
    ok_goodAndNodes_pent, ok_goodAndNodes_hex]
  rfl

/-- **All `576` S2b archive graphs satisfy `GoodList` and `GoodListNodesTl`**
(pure kernel `decide +kernel`, zero `sorry`, zero `native_decide`). -/
theorem goodListNodesArchiveS7 :
    ∀ L ∈ tameArchiveListsS7,
      ∃ hL : GoodList L, GoodListNodesTl L hL := by
  intro L hL
  have hGNB : goodAndNodesB L = true := List.all_eq_true.mp ok_goodAndNodes_all L hL
  unfold goodAndNodesB at hGNB
  rw [Bool.and_eq_true] at hGNB
  have hGB : Kepler.Assembly.goodListB L = true := (Kepler.Assembly.goodListBK_eq L).symm.trans
    hGNB.1
  have hGL : GoodList L := Kepler.Assembly.good_of_goodListB hGB
  exact ⟨hGL, goodListNodesTl_of_nodesWheelB hGL hGNB.2⟩

end Kepler.LP.StaticBridge
end

/-! ### Section: `goodListArchiveS7` -/
section
namespace Kepler.Text.LP.DenseCore

open Kepler.Assembly (AllGoodList)

/-- Full `576`-graph S2b archive `AllGoodList` (derived directly from the combined kernel check). -/
theorem goodListArchiveS7 : AllGoodList tameArchiveListsS7 :=
  fun L hL => (Kepler.LP.StaticBridge.goodListNodesArchiveS7 L hL).1

end Kepler.Text.LP.DenseCore
end

/-! ### Section: `AllHlpS7Static` -/
section
namespace Kepler.LP.StaticBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs Contravening FanHypermapIsoList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP.DenseCore (tameArchiveListsS7)
open Kepler.Text.LP.DenseCore.Fleet.S7Partition

/-- **Master Unified DenseCore hLP S7 Theorem (StaticPeel S2b 576-Graph Bridge)**:
Closes ALL `576 / 576` surviving S2b graphs (`151` M3 + `409` M2.5 + `16` Mixed16;
`8,666` leaves) in True Standard Three with ZERO `ArchiveData` / legacy graph imports. -/
theorem lpArchiveCertificatesTightS7Static (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveListsS7 → FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso
  obtain ⟨hL', hnodes⟩ := goodListNodesArchiveS7 L hL
  rcases s7_partition_mem L hL with h | h | h
  · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM3_00Sound.sound hlpineq hmain L h hL' hnodes V hfan
    hiso
  · simp only [m25All, List.mem_append] at h
    rcases h with hw0 | hw1
    · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM25_00Sound.sound hlpineq hmain L hw0 hL' hnodes V
      hfan hiso
    · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM25_01Sound.sound hlpineq hmain L hw1 hL' hnodes V
      hfan hiso
  · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WMx_00Sound.sound hlpineq hmain L h hL' hnodes V hfan
    hiso

end Kepler.LP.StaticBridge
end
