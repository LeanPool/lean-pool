/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Hypermap.Quotient
public import LeanPool.Kepler.Graphs.GoodList.GoodListDefs

/-!
# Fgraph Extract

Kepler 2.0 Route B2 — Stage M3.1: Isolated `Hypermap → Static fgraph ℕ` Extraction
(`Kepler.Text.Tame.Static.FgraphExtract`).

Pure-additive, zero-banned-import isolation of `RXOKSKC` + `JXBJOAB` + `Iso` transport:
- Imports ONLY `Kepler.Text.Hypermap.Part01` and `Kepler.Assembly.GoodListDefs`
  (ZERO imports of `Hypermap.Part02`, `PlaneGraphs`, `TameSpine`, `Reduction*`,
  `Jcajydu*`, `TameList*`, `FaceDivision*`, `InvariantsA/B/C`, or `GoodGraphV4`!).
- Exports `isRestricted_to_staticFgraph`: any restricted hypermap `H` yields
  `L : fgraph ℕ` with `GoodList L`, `AllUniq L`, `GoodListNodesStatic L hL`,
  `H.Iso (hypermapOfListStatic L hL)`, and `StaticIsRestricted (hypermapOfListStatic L hL)`.

True Standard Three: `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.Tame.Static

open Kepler.Text (Hypermap PermutesOn orbitMap setOfOrbits orbit_cyclic card_orbit_le
  mem_orbitMap_self orbitMap_finite orbitMap_subset_of_permutesOn setOfOrbits_finite
  pow_fix_pow)
open Kepler.Graphs (fgraph)
open Kepler.Assembly (listPairs listOfDarts nextEl prevEl findFaceDarts eList fList nList GoodList)

/-! ## §0 Pure-Part01 Restricted Hypermap Predicates -/

/-- No double joins (`hypermap.hl`:10647), stated purely over `Hypermap.Part01`. -/
def StaticIsNoDoubleJoins {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ u v : α, u ∈ H.darts → v ∈ H.node u → H.edgeMap v ∈ H.node (H.edgeMap u) → u = v

/-- Restricted hypermap (`hypermap.hl`:11174), stated purely over `Hypermap.Part01`. -/
def StaticIsRestricted {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  H.darts ≠ ∅ ∧ H.Planar ∧ H.Plain ∧ H.Connected ∧ H.Simple ∧ StaticIsNoDoubleJoins H ∧
    H.EdgeNondegenerate ∧ H.NodeNondegenerate ∧
    ∀ x ∈ H.darts, 3 ≤ (H.face x).ncard

theorem StaticIsRestricted.darts_ne_empty {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.darts ≠ ∅ := h.1
theorem StaticIsRestricted.planar {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.Planar := h.2.1
theorem StaticIsRestricted.plain {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.Plain := h.2.2.1
theorem StaticIsRestricted.connected {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.Connected := h.2.2.2.1
theorem StaticIsRestricted.simple {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.Simple := h.2.2.2.2.1
theorem StaticIsRestricted.noDoubleJoins {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : StaticIsNoDoubleJoins H := h.2.2.2.2.2.1
theorem StaticIsRestricted.edgeNondegenerate {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.EdgeNondegenerate := h.2.2.2.2.2.2.1
theorem StaticIsRestricted.nodeNondegenerate {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) : H.NodeNondegenerate := h.2.2.2.2.2.2.2.1
theorem StaticIsRestricted.three_le_ncard_face {α : Type*} [DecidableEq α] {H : Hypermap α}
    (h : StaticIsRestricted H) {x : α} (hx : x ∈ H.darts) : 3 ≤ (H.face x).ncard :=
  h.2.2.2.2.2.2.2.2 x hx

/-- Every face list in `L` has no duplicate vertices. -/
def AllUniq {α : Type*} (L : List (List α)) : Prop := ∀ l ∈ L, l.Nodup

/-! ## §1 Self-Contained Permutation & List Helpers -/

section Helpers

variable {α β : Type*}

/-- Restrict `f` to `s` (identity outside `s`). -/
def resFn [DecidableEq α] (s : Finset α) (f : α → α) (x : α) : α :=
  if x ∈ s then f x else x

theorem resFn_bijective [DecidableEq α] {s : Finset α} {f : α → α}
    (hbij : Set.BijOn f (↑s : Set α) (↑s : Set α)) : Function.Bijective (resFn s f) := by
  constructor
  · intro x y hxy
    unfold resFn at hxy
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp only [hx, hy, ite_true] at hxy
      exact hbij.2.1 hx hy hxy
    · simp only [hx, hy, ite_true, ite_false] at hxy
      exact absurd (hxy ▸ hbij.1 hx) hy
    · simp only [hx, hy, ite_true, ite_false] at hxy
      exact absurd (hxy.symm ▸ hbij.1 hy) hx
    · simpa [hx, hy] using hxy
  · intro y
    by_cases hy : y ∈ s
    · obtain ⟨x, hx, hxy⟩ := hbij.2.2 hy
      exact ⟨x, by simp [resFn, Finset.mem_coe.mp hx, hxy]⟩
    · exact ⟨y, by simp [resFn, hy]⟩

/-- Extend a `Set.BijOn` on `↑s` to an `Equiv.Perm α` fixing everything outside `s`. -/
noncomputable def extendPerm [DecidableEq α] (s : Finset α) (f : α → α)
    (hbij : Set.BijOn f (↑s : Set α) (↑s : Set α)) : Equiv.Perm α :=
  Equiv.ofBijective (resFn s f) (resFn_bijective hbij)

theorem extendPerm_apply_of_mem [DecidableEq α] {s : Finset α} {f : α → α}
    (hbij : Set.BijOn f (↑s : Set α) (↑s : Set α)) {x : α} (hx : x ∈ s) :
    extendPerm s f hbij x = f x := by
  simp [extendPerm, resFn, hx]

theorem extendPerm_permutes [DecidableEq α] {s : Finset α} {f : α → α}
    (hbij : Set.BijOn f (↑s : Set α) (↑s : Set α)) :
    PermutesOn (extendPerm s f hbij) s := by
  intro x hx
  simp [extendPerm, resFn, hx]

theorem flatten_nodup_mem {L : List (List α)} (h : L.flatten.Nodup) {l : List α} (hl : l ∈ L) :
    l.Nodup :=
  (List.nodup_flatten.mp h).1 l hl

theorem flatten_nodup_inj {L : List (List α)} (h : L.flatten.Nodup) {l₁ l₂ : List α}
    (h1 : l₁ ∈ L) (h2 : l₂ ∈ L) {x : α} (hx1 : x ∈ l₁) (hx2 : x ∈ l₂) : l₁ = l₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp h).2
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hpw i j hi hj hlt hx1 hx2)
  · rfl
  · exact False.elim (hpw j i hj hi hgt hx2 hx1)

private theorem nodup_zip_of_nodup_left {l₁ l₂ : List α} (h : l₁.Nodup) : (l₁.zip l₂).Nodup :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij hEq => by
    simp only [List.length_zip, lt_min_iff] at hi hj
    rw [List.getElem_zip, List.getElem_zip] at hEq
    exact (List.pairwise_iff_getElem.mp h) i j hi.1 hj.1 hij (congrArg Prod.fst hEq)

private theorem mem_zip_ex {l₁ l₂ : List α} {p : α × α} (h : p ∈ l₁.zip l₂) :
    ∃ i : ℕ, i < l₁.length ∧ i < l₂.length ∧ l₁[i]? = some p.1 ∧ l₂[i]? = some p.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hi' : i < l₁.length ∧ i < l₂.length := by simpa [List.length_zip] using hi
  rw [List.getElem_zip]
  exact ⟨i, hi'.1, hi'.2, List.getElem?_eq_getElem hi'.1, List.getElem?_eq_getElem hi'.2⟩

private theorem rot1_length (L : List α) : (L.drop 1 ++ L.take 1).length = L.length := by
  cases L <;> simp

private theorem getElem_rot1 (L : List α) (i : ℕ) (hi : i < L.length) :
    (L.drop 1 ++ L.take 1)[i]? = L[(i + 1) % L.length]? := by
  rcases Nat.lt_or_ge i (L.length - 1) with hlt | hge
  · have h1 : i < (L.drop 1).length := by simp only [List.length_drop]; omega
    rw [List.getElem?_append_left h1, List.getElem?_drop,
      show (i + 1) % L.length = i + 1 from Nat.mod_eq_of_lt (by omega), Nat.add_comm 1 i]
  · have h2 : (L.drop 1).length ≤ i := by simp only [List.length_drop]; omega
    rw [List.getElem?_append_right h2,
      show i - (L.drop 1).length = 0 by simp only [List.length_drop]; omega,
      List.getElem?_take_of_lt (by omega),
      show (i + 1) % L.length = 0 from by rw [show i + 1 = L.length by omega, Nat.mod_self]]

private theorem getElem_rot1' (L : List α) {i : ℕ}
    (hi : i < (L.drop 1 ++ L.take 1).length) :
    (L.drop 1 ++ L.take 1)[i]'hi =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (by rw [rot1_length] at hi; omega)) := by
  have hilen : i < L.length := by rwa [← rot1_length]
  have h3 := getElem_rot1 L i hilen
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at h3
  exact Option.some.inj h3

private theorem getElemListPairs {s : List α} {j : ℕ} (h1 : j < s.length)
    (h2 : j < (s.drop 1 ++ s.take 1).length) :
    (listPairs s)[j]'(by
      change j < (s.zip (s.drop 1 ++ s.take 1)).length
      rw [List.length_zip]; exact lt_min_iff.mpr ⟨h1, h2⟩) =
      (s[j]'h1, (s.drop 1 ++ s.take 1)[j]'h2) :=
  List.getElem_zip

private theorem getElemConN {l : List α} {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (hab : a = b) : l[a]'ha = l[b]'hb := by
  subst hab; rfl

theorem listPairs_length (s : List α) : (listPairs s).length = s.length := by
  change (s.zip (s.drop 1 ++ s.take 1)).length = s.length
  rw [List.length_zip, rot1_length, Nat.min_self]

theorem listPairs_map (φ : α → β) (l : List α) :
    listPairs (l.map φ) = (listPairs l).map (fun d => (φ d.1, φ d.2)) := by
  unfold listPairs
  rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
  rfl

theorem nodup_map_on {f : α → β} {l : List α}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on hinj

private theorem getD_eq_getElem_of_lt {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem li_getLastD_getD {l : List α} (hpos : 0 < l.length) (x : α) :
    l.getLastD x = l.getD (l.length - 1) x := by
  induction l generalizing x with
  | nil => simp at hpos
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.getLastD_cons, ih (by simp) a]
      rw [getD_eq_getElem_of_lt (by simp), getD_eq_getElem_of_lt (by simp)]
      rfl

theorem nextEl_eq_getD [BEq α] [LawfulBEq α] {l : List α} {x : α} (hmem : x ∈ l) :
    nextEl l x = l.getD ((l.idxOf x + 1) % l.length) x := by
  unfold nextEl
  have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hmem
  by_cases hlast : l.idxOf x = l.length - 1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hlast h)]
    have hmod : (l.idxOf x + 1) % l.length = 0 := by
      rw [show l.idxOf x + 1 = l.length by omega, Nat.mod_self]
    rw [hmod]
    cases l with
    | nil => cases hmem
    | cons a t => rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hlast), Nat.mod_eq_of_lt (by omega)]

theorem prevEl_eq_getD_idxOf [DecidableEq α] [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (hmem : x ∈ l) :
    prevEl l x = l.getD ((l.idxOf x + l.length - 1) % l.length) x := by
  have hidxEq : ∀ xs : List α, @List.idxOf α instBEqOfDecidableEq x xs = xs.idxOf x := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.idxOf_cons]
      by_cases h : a = x
      · subst h
        have h1 : (@BEq.beq α instBEqOfDecidableEq a a) = true := decide_eq_true rfl
        have h2 : (a == a) = true := beq_self_eq_true a
        rw [h1, h2]; rfl
      · have h1 : (@BEq.beq α instBEqOfDecidableEq a x) = false := decide_eq_false h
        have h2 : (a == x) = false := beq_false_of_ne h
        rw [h1, h2]; simp [ih]
  unfold prevEl
  simp only [hmem, not_true_eq_false, ↓reduceIte, hidxEq l]
  by_cases h0 : l.idxOf x = 0
  · simp only [h0, ↓reduceIte, li_getLastD_getD (List.length_pos_of_mem hmem) x, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by have := List.length_pos_of_mem hmem; omega)]
  · have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hmem
    simp only [h0, ↓reduceIte,
      show (l.idxOf x + l.length - 1) % l.length = l.idxOf x - 1 from by
        have hz : l.idxOf x + l.length - 1 = (l.idxOf x - 1) + l.length := by omega
        rw [hz, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]

theorem nextEl_mem_of_mem [BEq α] [LawfulBEq α] {l : List α} {x : α} (hmem : x ∈ l) :
    nextEl l x ∈ l := by
  rw [nextEl_eq_getD hmem]
  have hpos : 0 < l.length := List.length_pos_of_mem hmem
  rw [getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

theorem prevEl_mem_of_mem [DecidableEq α] {l : List α} {x : α} (hmem : x ∈ l) :
    prevEl l x ∈ l := by
  rw [@prevEl_eq_getD_idxOf α _ instBEqOfDecidableEq _ l x hmem]
  have hpos : 0 < l.length := List.length_pos_of_mem hmem
  rw [getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

private theorem mod_succ_mod (a n : ℕ) (hn : 0 < n) : (a % n + 1) % n = (a + 1) % n := by
  rcases Nat.lt_or_ge 1 n with h2 | h2
  · rw [Nat.add_mod a 1 n, Nat.mod_eq_of_lt h2]
  · have : n = 1 := by omega
    subst this; simp

private theorem mod_pred_succ (a n : ℕ) (hn : 0 < n) : ((a + n - 1) % n + 1) % n = a % n := by
  rw [mod_succ_mod _ _ hn]
  have hk : a + n - 1 + 1 = a + n := by omega
  rw [hk, Nat.add_mod a n n, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

theorem nextEl_prevEl [DecidableEq α] [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup) {x : α}
    (hmem : x ∈ l) :
    nextEl l (prevEl l x) = x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hmem
  have hpmem : prevEl l x ∈ l := prevEl_mem_of_mem hmem
  rw [nextEl_eq_getD hpmem, prevEl_eq_getD_idxOf hmem]
  have hlt1 : (l.idxOf x + l.length - 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [getD_eq_getElem_of_lt hlt1]
  have hidx : l.idxOf (l[(l.idxOf x + l.length - 1) % l.length]'hlt1) =
      (l.idxOf x + l.length - 1) % l.length := List.Nodup.idxOf_getElem hnd _ hlt1
  rw [hidx, mod_pred_succ _ _ hpos, Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr hmem)]
  rw [getD_eq_getElem_of_lt (List.idxOf_lt_length_iff.mpr hmem)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)

theorem prevEl_nextEl [DecidableEq α] [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup) {x : α}
    (hmem : x ∈ l) :
    prevEl l (nextEl l x) = x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hmem
  have hnmem : nextEl l x ∈ l := nextEl_mem_of_mem hmem
  rw [prevEl_eq_getD_idxOf hnmem, nextEl_eq_getD hmem]
  have hlt1 : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [getD_eq_getElem_of_lt hlt1]
  have hidx : l.idxOf (l[(l.idxOf x + 1) % l.length]'hlt1) = (l.idxOf x + 1) % l.length :=
    List.Nodup.idxOf_getElem hnd _ hlt1
  rw [hidx]
  have hmod : ((l.idxOf x + 1) % l.length + l.length - 1) % l.length = l.idxOf x := by
    have hlt := List.idxOf_lt_length_iff.mpr hmem
    by_cases hlast : l.idxOf x + 1 = l.length
    · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hinner : (l.idxOf x + 1) % l.length = l.idxOf x + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hinner, show l.idxOf x + 1 + l.length - 1 = l.idxOf x + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  rw [hmod, getD_eq_getElem_of_lt (List.idxOf_lt_length_iff.mpr hmem)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)

private theorem idxOf_map_on [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v)
    {x : α} (hx : x ∈ l) : (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hfax : f a ≠ f x := fun h => hax (hinj a (List.mem_cons_self ..) x hx h)
      have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp only [beq_false_of_ne hax, beq_false_of_ne hfax, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (· + 1)
        (ih (fun u hu v hv => hinj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) hxt)

theorem nextEl_map [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} {l : List α}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {x : α} (hx : x ∈ l) :
    nextEl (l.map f) (f x) = f (nextEl l x) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hfx : f x ∈ l.map f := List.mem_map_of_mem hx
  rw [nextEl_eq_getD hfx, nextEl_eq_getD hx, idxOf_map_on hinj hx, List.length_map]
  have hlt : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [getD_eq_getElem_of_lt (by rw [List.length_map]; exact hlt),
      getD_eq_getElem_of_lt hlt, List.getElem_map]

theorem prevEl_map [DecidableEq α] [DecidableEq β] {f : α → β} {l : List α}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {x : α} (hx : x ∈ l) :
    prevEl (l.map f) (f x) = f (prevEl l x) := by
  have hidx := @idxOf_map_on α β instBEqOfDecidableEq inferInstance instBEqOfDecidableEq
    inferInstance f l hinj x hx
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hfx : f x ∈ l.map f := List.mem_map_of_mem hx
  rw [@prevEl_eq_getD_idxOf β _ instBEqOfDecidableEq _ (l.map f) (f x) hfx,
      @prevEl_eq_getD_idxOf α _ instBEqOfDecidableEq _ l x hx, hidx, List.length_map]
  have hlt : (@List.idxOf α instBEqOfDecidableEq x l + l.length - 1) % l.length < l.length :=
    Nat.mod_lt _ hpos
  rw [getD_eq_getElem_of_lt (by rw [List.length_map]; exact hlt),
      getD_eq_getElem_of_lt hlt, List.getElem_map]

theorem injNumExists {s : Set α} (hs : s.Finite) : ∃ φ : α → ℕ, Set.InjOn φ s := by
  classical
  let fs := hs.toFinset
  let e : {x // x ∈ fs} ≃ Fin fs.card := fs.equivFin
  refine ⟨fun x => if h : x ∈ fs then (e ⟨x, h⟩).val else 0, ?_⟩
  intro x hx y hy hxy
  have hxf : x ∈ fs := hs.mem_toFinset.mpr hx
  have hyf : y ∈ fs := hs.mem_toFinset.mpr hy
  simp only [hxf, hyf, dite_eq_left] at hxy
  have hfin : e ⟨x, hxf⟩ = e ⟨y, hyf⟩ := Fin.ext hxy
  exact congrArg Subtype.val (e.injective hfin)

theorem nodeNodeMapEq [DecidableEq α] (H : Hypermap α) (x : α) :
    H.node (H.nodeMap x) = H.node x :=
  (H.node_eq_of_mem ⟨1, by simp⟩).symm

theorem edgeMap_apply_of_plain [DecidableEq α] (H : Hypermap α) (hp : H.Plain) (w : α) :
    H.edgeMap w = H.nodeMap (H.faceMap w) := by
  rw [H.plain_iff_edgeMap_eq.1 hp]; rfl

theorem symListDart [DecidableEq α] (H : Hypermap α) (hr : StaticIsRestricted H) {z z1 : α}
    (hz1 : z1 = H.nodeMap (H.faceMap z)) :
    H.node z1 = H.node (H.faceMap z) ∧ H.node (H.faceMap z1) = H.node z := by
  subst hz1
  refine ⟨nodeNodeMapEq H (H.faceMap z), ?_⟩
  have h1 : H.edgeMap (H.nodeMap (H.faceMap z)) = z := by
    have hcomp := H.comp_eq_one
    have h := congrArg (fun p : Equiv.Perm α => p z) hcomp
    simpa [Equiv.Perm.mul_apply] using h
  have h2 : H.faceMap (H.nodeMap (H.faceMap z)) = H.nodeMap.symm z := by
    have hp := edgeMap_apply_of_plain H hr.plain (H.nodeMap (H.faceMap z))
    rw [h1] at hp
    exact H.nodeMap.injective (by rw [← hp, Equiv.apply_symm_apply])
  rw [h2]
  exact (H.node_eq_of_mem (x := H.nodeMap.symm z) (y := z) ⟨1, by simp⟩)

theorem pow_mod_eq {f : Equiv.Perm α} {x : α} {m : ℕ} (_hm : m ≠ 0)
    (h : (f ^ m) x = x) (k : ℕ) : (f ^ (k % m)) x = (f ^ k) x := by
  have hfix : (f ^ (m * (k / m))) x = x := by
    rw [pow_mul]; exact pow_fix_pow f h (k / m)
  calc (f ^ (k % m)) x = (f ^ (k % m)) ((f ^ (m * (k / m))) x) := by rw [hfix]
    _ = (f ^ (k % m + m * (k / m))) x := by rw [pow_add, Equiv.Perm.mul_apply]
    _ = (f ^ k) x := by rw [Nat.mod_add_div k m]

theorem face_eq_orbit_range [DecidableEq α] (H : Hypermap α) (y : α) :
    H.face y = (fun k : ℕ => (H.faceMap ^ k) y) '' ↑(Finset.range (H.face y).ncard) := by
  have hpos : 0 < (H.face y).ncard := by
    change 0 < (orbitMap H.faceMap y).ncard
    rw [Set.ncard_pos (orbitMap_finite H.faceMap_permutes y)]
    exact ⟨y, mem_orbitMap_self H.faceMap y⟩
  exact orbit_cyclic H.faceMap (by omega) (H.pow_card_face_apply_self y)

theorem nextElListPairsG [DecidableEq α] {s : List α} (hn : s.Nodup) {x y : α}
    (hp : (x, y) ∈ listPairs s) :
    nextEl (listPairs s) (x, y) = (y, nextEl s y) := by
  have hlen : (listPairs s).length = s.length := listPairs_length s
  have hpos : 0 < (listPairs s).length := List.length_pos_of_mem hp
  have hposl : 0 < s.length := by rw [← hlen]; exact hpos
  have hk : (listPairs s).idxOf (x, y) < (listPairs s).length := List.idxOf_lt_length_iff.mpr hp
  have hkL : (listPairs s).idxOf (x, y) < s.length := by rw [← hlen]; exact hk
  have hpfA : ((listPairs s).idxOf (x, y) + 1) % (listPairs s).length < (listPairs s).length :=
    Nat.mod_lt _ hpos
  have hpfB : ((listPairs s).idxOf (x, y) + 1) % (listPairs s).length < s.length :=
    Nat.lt_of_lt_of_eq hpfA hlen
  have hpfC : ((listPairs s).idxOf (x, y) + 1) % (listPairs s).length <
      (s.drop 1 ++ s.take 1).length := Nat.lt_of_lt_of_eq hpfB (Eq.symm (rot1_length s))
  have hxy : (listPairs s)[(listPairs s).idxOf (x, y)] = (x, y) := List.getElem_idxOf hk
  have hpair := getElemListPairs hkL (by rw [rot1_length]; exact hkL)
  have hrot := getElem_rot1' s (by rw [rot1_length]; exact hkL)
  have hy : s[((listPairs s).idxOf (x, y) + 1) % s.length]'(Nat.mod_lt _ hposl) = y :=
    hrot.symm.trans (congrArg Prod.snd (hpair.symm.trans hxy))
  have hmemY : y ∈ s := hy ▸ List.getElem_mem (Nat.mod_lt _ hposl)
  have hidxY : s.idxOf y = ((listPairs s).idxOf (x, y) + 1) % s.length := by
    have h9 := List.Nodup.idxOf_getElem hn
      (i := ((listPairs s).idxOf (x, y) + 1) % s.length) (Nat.mod_lt _ hposl)
    rw [hy] at h9; exact h9
  have hnext : nextEl s y =
      s[(((listPairs s).idxOf (x, y) + 1) % s.length + 1) % s.length]'(Nat.mod_lt _ hposl) := by
    rw [nextEl_eq_getD hmemY, hidxY, getD_eq_getElem_of_lt (Nat.mod_lt _ hposl)]
  have hz := getElemListPairs hpfB hpfC
  have hAB : ((listPairs s).idxOf (x, y) + 1) % (listPairs s).length =
      ((listPairs s).idxOf (x, y) + 1) % s.length := by rw [hlen]
  have hA : s[((listPairs s).idxOf (x, y) + 1) % (listPairs s).length]'hpfB = y :=
    (getElemConN hpfB (Nat.mod_lt _ hposl) hAB).symm ▸ hy
  have hCD0 : (((listPairs s).idxOf (x, y) + 1) % (listPairs s).length + 1) % s.length =
      (((listPairs s).idxOf (x, y) + 1) % s.length + 1) % s.length := by rw [hlen]
  have hB : (s.drop 1 ++ s.take 1)[((listPairs s).idxOf (x, y) + 1) % (listPairs s).length]'hpfC =
      s[(((listPairs s).idxOf (x, y) + 1) % s.length + 1) % s.length]'(Nat.mod_lt _ hposl) :=
    (getElem_rot1' s hpfC).trans (getElemConN (Nat.mod_lt _ hposl) (Nat.mod_lt _ hposl) hCD0)
  rw [nextEl_eq_getD hp, getD_eq_getElem_of_lt hpfA (x, y), hz, hA, hnext, hB]

end Helpers

/-! ## §2 Generic `hypermapOfListG` & `RXOKSKC` -/

section GenericListHypermap

variable {α : Type*} [DecidableEq α]

/-- List the oriented consecutive vertex pairs of all face cycles. -/
def rxListOfDarts (L : List (List α)) : List (α × α) := (L.map listPairs).flatten
/-- Reverse the direction of a dart by exchanging its endpoints. -/
def rxESwap (d : α × α) : α × α := (d.2, d.1)
/-- Return the dart cycle of the first face containing the given dart, or the empty list. -/
def rxFindFace (L : List (List α)) (d : α × α) : List (α × α) :=
  listPairs ((L.find? fun l => decide (d ∈ listPairs l)).getD [])
/-- Advance to the next dart in the incident face cycle. -/
def rxFList (L : List (List α)) (d : α × α) : α × α := nextEl (rxFindFace L d) d
/-- Advance around the node by reversing the preceding dart in the incident face. -/
def rxNList (L : List (List α)) (d : α × α) : α × α := rxESwap (prevEl (rxFindFace L d) d)
/-- Require nonempty face cycles and one occurrence of each dart together with its reverse. -/
def rxGoodList (L : List (List α)) : Prop :=
  (rxListOfDarts L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧
    ∀ d ∈ rxListOfDarts L, (d.2, d.1) ∈ rxListOfDarts L
/-- List the distinct vertices appearing in the face cycles. -/
def rxListOfElements (L : List (List α)) : List α := L.flatten.dedup
/-- Set of vertices appearing in the face cycles. -/
def rxElementsOfList (L : List (List α)) : Set α := {x | x ∈ rxListOfElements L}
/-- Partition the listed darts into sets with the same starting vertex. -/
def rxNodesOfListSet (L : List (List α)) : Set (Set (α × α)) :=
  (fun x : α => {d | d ∈ rxListOfDarts L ∧ d.1 = x}) '' rxElementsOfList L

omit [DecidableEq α] in
theorem rxMemListDarts {L : List (List α)} {d : α × α} :
    d ∈ rxListOfDarts L ↔ ∃ l ∈ L, d ∈ listPairs l := by
  constructor
  · intro hm
    obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hm
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact ⟨l', hl', hdl⟩
  · rintro ⟨l, hl, hdl⟩
    exact List.mem_flatten.mpr ⟨listPairs l, List.mem_map.mpr ⟨l, hl, rfl⟩, hdl⟩

private theorem rxFindFace_none {L : List (List α)} {d : α × α}
    (hval : (L.find? fun l => decide (d ∈ listPairs l)) = none) :
    rxFindFace L d = [] := by
  unfold rxFindFace; rw [hval]; rfl

private theorem rxFindFace_some {L : List (List α)} {d : α × α} {l' : List α}
    (hfeq : (L.find? fun l => decide (d ∈ listPairs l)) = some l') :
    rxFindFace L d = listPairs l' ∧ d ∈ listPairs l' :=
  ⟨by unfold rxFindFace; rw [hfeq]; rfl,
   of_decide_eq_true (List.find?_some (p := fun l => decide (d ∈ listPairs l)) hfeq)⟩

theorem rxDartInFindFace (L : List (List α)) (d : α × α) :
    d ∈ rxFindFace L d ↔ d ∈ rxListOfDarts L := by
  by_cases hval : (L.find? fun l => decide (d ∈ listPairs l)) = none
  · rw [rxFindFace_none hval]
    constructor
    · intro hm; exact absurd hm (by simp)
    · intro hm
      obtain ⟨l, hl, hdl⟩ := rxMemListDarts.mp hm
      exact absurd hdl (by simpa using List.find?_eq_none.mp hval l hl)
  · obtain ⟨l', hfeq⟩ := Option.ne_none_iff_exists.mp hval
    obtain ⟨heq, hd⟩ := rxFindFace_some hfeq.symm
    rw [heq]
    exact ⟨fun hm => rxMemListDarts.mpr ⟨l', List.mem_of_find?_eq_some hfeq.symm, hm⟩, fun _ => hd⟩

theorem rxMemDarts_of_mem_rxFindFace {L : List (List α)} {z d : α × α}
    (hz : z ∈ rxFindFace L d) : z ∈ rxListOfDarts L := by
  unfold rxFindFace at hz
  rcases Option.eq_none_or_eq_some (L.find? fun l => decide (d ∈ listPairs l)) with hval | ⟨l',
    hfeq⟩
  · rw [hval] at hz; simp [listPairs] at hz
  · rw [hfeq] at hz
    exact rxMemListDarts.mpr ⟨l', List.mem_of_find?_eq_some hfeq, hz⟩

theorem rxFindFace_eq_of_mem {L : List (List α)} (hn : (rxListOfDarts L).Nodup)
    {l : List α} (hl : l ∈ L) {d : α × α} (hd : d ∈ listPairs l) :
    rxFindFace L d = listPairs l := by
  by_cases hval : (L.find? fun l => decide (d ∈ listPairs l)) = none
  · rw [List.find?_eq_none] at hval
    exact absurd hd (by simpa using hval l hl)
  · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
    obtain ⟨heq, hdl'⟩ := rxFindFace_some hl''.symm
    rw [heq]
    exact flatten_nodup_inj hn (List.mem_map.mpr ⟨l', List.mem_of_find?_eq_some hl''.symm, rfl⟩)
      (List.mem_map.mpr ⟨l, hl, rfl⟩) hdl' hd

theorem rxFindFace_congr_of_mem {L : List (List α)} (hn : (rxListOfDarts L).Nodup)
    {z d : α × α} (hd : d ∈ rxListOfDarts L) (hz : z ∈ rxFindFace L d) :
    rxFindFace L z = rxFindFace L d := by
  have hz' : z ∈ rxFindFace L z := (rxDartInFindFace L z).mpr (rxMemDarts_of_mem_rxFindFace hz)
  have hd' : d ∈ rxFindFace L d := (rxDartInFindFace L d).mpr hd
  have ex : ∀ {w}, w ∈ rxFindFace L w → ∃ l ∈ L, rxFindFace L w = listPairs l ∧ w ∈ listPairs l :=
    by
    intro w hw
    by_cases hval : (L.find? fun l => decide (w ∈ listPairs l)) = none
    · rw [rxFindFace_none hval] at hw; simp at hw
    · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
      obtain ⟨heq, hwl'⟩ := rxFindFace_some hl''.symm
      exact ⟨l', List.mem_of_find?_eq_some hl''.symm, heq, hwl'⟩
  obtain ⟨l1, hl1, e1, hd1⟩ := ex hz'
  obtain ⟨l0, hl0, e0, _⟩ := ex hd'
  have hz0 : z ∈ listPairs l0 := by rw [← e0]; exact hz
  rw [e1, flatten_nodup_inj hn (List.mem_map.mpr ⟨l1, hl1, rfl⟩)
    (List.mem_map.mpr ⟨l0, hl0, rfl⟩) hd1 hz0, ← e0]

theorem rxFindFace_nodup {L : List (List α)} (hn : (rxListOfDarts L).Nodup) (d : α × α) :
    (rxFindFace L d).Nodup := by
  unfold rxFindFace
  rcases Option.eq_none_or_eq_some (L.find? fun l => decide (d ∈ listPairs l)) with hval | ⟨l',
    hfeq⟩
  · rw [hval]; simp [listPairs]
  · rw [hfeq]; exact flatten_nodup_mem hn (List.mem_map.mpr ⟨l', List.mem_of_find?_eq_some hfeq,
    rfl⟩)

theorem rxFList_mem_darts {L : List (List α)} (_hn : (rxListOfDarts L).Nodup)
    {d : α × α} (hd : d ∈ rxListOfDarts L) : rxFList L d ∈ rxListOfDarts L :=
  rxMemDarts_of_mem_rxFindFace (nextEl_mem_of_mem ((rxDartInFindFace L d).mpr hd))

theorem rxFindFace_rxFList {L : List (List α)} (hn : (rxListOfDarts L).Nodup)
    {d : α × α} (hd : d ∈ rxListOfDarts L) : rxFindFace L (rxFList L d) = rxFindFace L d :=
  rxFindFace_congr_of_mem hn hd (nextEl_mem_of_mem ((rxDartInFindFace L d).mpr hd))

theorem rxFList_rxFindFace_prev_inverse {L : List (List α)} (hn : (rxListOfDarts L).Nodup)
    {d : α × α} (hd : d ∈ rxListOfDarts L) : rxFList L (prevEl (rxFindFace L d) d) = d := by
  have hdn : d ∈ rxFindFace L d := (rxDartInFindFace L d).mpr hd
  change nextEl (rxFindFace L (prevEl (rxFindFace L d) d)) (prevEl (rxFindFace L d) d) = d
  rw [rxFindFace_congr_of_mem hn hd (prevEl_mem_of_mem hdn)]
  exact nextEl_prevEl (rxFindFace_nodup hn d) hdn

theorem prev_rxFindFace_inverse {L : List (List α)} (hn : (rxListOfDarts L).Nodup)
    {d : α × α} (hd : d ∈ rxListOfDarts L) : prevEl (rxFindFace L (rxFList L d)) (rxFList L d) = d
      := by
  rw [rxFindFace_rxFList hn hd]
  exact prevEl_nextEl (rxFindFace_nodup hn d) ((rxDartInFindFace L d).mpr hd)

theorem rxNList_rxFList {L : List (List α)} (hn : (rxListOfDarts L).Nodup)
    {d : α × α} (hd : d ∈ rxListOfDarts L) : rxNList L (rxFList L d) = rxESwap d := by
  change rxESwap (prevEl (rxFindFace L (rxFList L d)) (rxFList L d)) = _
  rw [rxFindFace_rxFList hn hd]
  exact congrArg rxESwap (prevEl_nextEl (rxFindFace_nodup hn d) ((rxDartInFindFace L d).mpr hd))

omit [DecidableEq α] in
private theorem bijOn_rxESwap {L : List (List α)} (hL : rxGoodList L) :
    Set.BijOn rxESwap {d | d ∈ rxListOfDarts L} {d | d ∈ rxListOfDarts L} :=
  ⟨fun d hd => hL.2.2 d hd,
   fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
   fun y hy => ⟨rxESwap y, hL.2.2 y hy, rfl⟩⟩

private theorem bijOn_rxFList {L : List (List α)} (hn : (rxListOfDarts L).Nodup) :
    Set.BijOn (rxFList L) {d | d ∈ rxListOfDarts L} {d | d ∈ rxListOfDarts L} := by
  refine ⟨fun d hd => rxFList_mem_darts hn hd, fun a ha b hb heq => ?_, fun y hy => ?_⟩
  · calc a = prevEl (rxFindFace L (rxFList L a)) (rxFList L a) := (prev_rxFindFace_inverse hn
    ha).symm
      _ = prevEl (rxFindFace L (rxFList L b)) (rxFList L b) :=
            congrArg (fun z => prevEl (rxFindFace L z) z) heq
      _ = b := prev_rxFindFace_inverse hn hb
  · exact ⟨prevEl (rxFindFace L y) y,
      rxMemDarts_of_mem_rxFindFace (prevEl_mem_of_mem ((rxDartInFindFace L y).mpr hy)),
      rxFList_rxFindFace_prev_inverse hn hy⟩

private theorem bijOn_rxNList {L : List (List α)} (hL : rxGoodList L) :
    Set.BijOn (rxNList L) {d | d ∈ rxListOfDarts L} {d | d ∈ rxListOfDarts L} := by
  have hn := hL.1
  refine ⟨fun d hd => hL.2.2 _ (rxMemDarts_of_mem_rxFindFace (prevEl_mem_of_mem ((rxDartInFindFace L
    d).mpr hd))),
    fun a ha b hb heq => ?_, fun y hy => ?_⟩
  · have hprev : prevEl (rxFindFace L a) a = prevEl (rxFindFace L b) b :=
      Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    calc a = rxFList L (prevEl (rxFindFace L a) a) := (rxFList_rxFindFace_prev_inverse hn ha).symm
      _ = rxFList L (prevEl (rxFindFace L b) b) := by rw [hprev]
      _ = b := rxFList_rxFindFace_prev_inverse hn hb
  · refine ⟨rxFList L (rxESwap y), rxFList_mem_darts hn (hL.2.2 y hy), ?_⟩
    change rxNList L (rxFList L (y.2, y.1)) = y
    rw [rxNList_rxFList hn (hL.2.2 y hy)]; rfl

private theorem toFinset_eq_set {L : List (List α)} :
    ((rxListOfDarts L).toFinset : Set (α × α)) = {d | d ∈ rxListOfDarts L} := by
  ext d; exact List.mem_toFinset

/-- Generic hypermap of a good face-list `L : List (List α)`. -/
noncomputable def hypermapOfListG (L : List (List α)) (hL : rxGoodList L) : Hypermap (α × α) :=
  let s := (rxListOfDarts L).toFinset
  have hbe : Set.BijOn rxESwap (↑s : Set (α × α)) (↑s : Set (α × α)) := by
    rw [toFinset_eq_set]; exact bijOn_rxESwap hL
  have hbn : Set.BijOn (rxNList L) (↑s : Set (α × α)) (↑s : Set (α × α)) := by
    rw [toFinset_eq_set]; exact bijOn_rxNList hL
  have hbf : Set.BijOn (rxFList L) (↑s : Set (α × α)) (↑s : Set (α × α)) := by
    rw [toFinset_eq_set]; exact bijOn_rxFList hL.1
  { darts := s
    edgeMap := extendPerm s rxESwap hbe
    nodeMap := extendPerm s (rxNList L) hbn
    faceMap := extendPerm s (rxFList L) hbf
    edgeMap_permutes := extendPerm_permutes hbe
    nodeMap_permutes := extendPerm_permutes hbn
    faceMap_permutes := extendPerm_permutes hbf
    comp_eq_one := by
      refine Equiv.Perm.ext fun d => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hd : d ∈ s
      · have hd' : d ∈ rxListOfDarts L := List.mem_toFinset.mp hd
        have hfd : rxFList L d ∈ s := List.mem_toFinset.mpr (rxFList_mem_darts hL.1 hd')
        have hnd : rxNList L (rxFList L d) ∈ s :=
          List.mem_toFinset.mpr (by rw [rxNList_rxFList hL.1 hd']; exact hL.2.2 d hd')
        rw [extendPerm_apply_of_mem hbf hd, extendPerm_apply_of_mem hbn hfd,
          extendPerm_apply_of_mem hbe hnd, rxNList_rxFList hL.1 hd']; rfl
      · simp [extendPerm, resFn, hd] }

theorem darts_hypermapOfListG (L : List (List α)) (hL : rxGoodList L) :
    (↑(hypermapOfListG L hL).darts : Set (α × α)) = {d | d ∈ rxListOfDarts L} :=
  toFinset_eq_set

theorem edgeMap_hypermapOfListG (L : List (List α)) (hL : rxGoodList L) {d : α × α}
    (hd : d ∈ (hypermapOfListG L hL).darts) :
    (hypermapOfListG L hL).edgeMap d = rxESwap d := by
  dsimp only [hypermapOfListG]; exact extendPerm_apply_of_mem _ hd

theorem nodeMap_hypermapOfListG (L : List (List α)) (hL : rxGoodList L) {d : α × α}
    (hd : d ∈ (hypermapOfListG L hL).darts) :
    (hypermapOfListG L hL).nodeMap d = rxNList L d := by
  dsimp only [hypermapOfListG]; exact extendPerm_apply_of_mem _ hd

theorem faceMap_hypermapOfListG (L : List (List α)) (hL : rxGoodList L) {d : α × α}
    (hd : d ∈ (hypermapOfListG L hL).darts) :
    (hypermapOfListG L hL).faceMap d = rxFList L d := by
  dsimp only [hypermapOfListG]; exact extendPerm_apply_of_mem _ hd

/-- The hypermap nodes reconstructed from the list coincide with the starting-vertex classes. -/
def rxGoodListNodes (L : List (List α)) (hL : rxGoodList L) : Prop :=
  (hypermapOfListG L hL).nodeSet = rxNodesOfListSet L

omit [DecidableEq α] in
/-- `UNIQ_LIST_OF_DARTS` (`RXOKSKC.hl`:25). -/
theorem rxUniqListOfDarts {L : List (List α)} (h1 : L.Nodup) (h2 : ∀ l ∈ L, l.Nodup)
    (h3 : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → List.Disjoint (listPairs x) (listPairs y)) :
    (rxListOfDarts L).Nodup := by
  simp only [rxListOfDarts, List.nodup_flatten, List.pairwise_map]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact nodup_zip_of_nodup_left (h2 x hx)
  revert h1 h2 h3
  induction L with
  | nil => intro _ _ _; exact .nil
  | cons a t ih =>
    intro h1 h2 h3
    refine List.Pairwise.cons ?_ (ih (List.nodup_cons.mp h1).2
      (fun l hl => h2 l (List.mem_cons_of_mem _ hl))
      (fun x hx y hy hne => h3 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne))
    intro b hb
    exact h3 a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)
      fun h => (List.nodup_cons.mp h1).1 (h ▸ hb)

private theorem faceNode_core (H : Hypermap α) (hr : StaticIsRestricted H) {x : α}
    (hx : x ∈ H.darts) {i j : ℕ} (hlt : i < j)
    (heq : H.node ((H.faceMap ^ i) x) = H.node ((H.faceMap ^ j) x))
    (hjC : j < (H.face x).ncard) : False := by
  have hjd : (H.faceMap ^ j) x ∈ H.darts := H.faceMap_permutes.pow_apply_mem j hx
  have hid : (H.faceMap ^ i) x ∈ H.node ((H.faceMap ^ j) x) := by
    have h0 : (H.faceMap ^ i) x ∈ H.node ((H.faceMap ^ i) x) := H.mem_node_self _
    rwa [heq] at h0
  have hfj : H.face x = H.face ((H.faceMap ^ j) x) :=
    H.face_eq_of_mem (H.pow_faceMap_mem_face x j)
  have hif : (H.faceMap ^ i) x ∈ H.face ((H.faceMap ^ j) x) := by
    rw [← hfj]; exact H.pow_faceMap_mem_face x i
  have hin : (H.faceMap ^ i) x ∈ H.node ((H.faceMap ^ j) x) ∩ H.face ((H.faceMap ^ j) x) :=
    ⟨hid, hif⟩
  rw [hr.simple _ hjd] at hin
  have heij : (H.faceMap ^ i) x = (H.faceMap ^ j) x := Set.mem_singleton_iff.mp hin
  have h1 : (H.faceMap ^ i) ((H.faceMap ^ (j - i)) x) = (H.faceMap ^ j) x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
  have hfix : x = (H.faceMap ^ (j - i)) x := (H.faceMap ^ i).injective (heij.trans h1.symm)
  have hcard : (H.face x).ncard ≤ j - i := card_orbit_le H.faceMap (by omega) hfix.symm
  omega

private theorem faceNode_inj (H : Hypermap α) (hr : StaticIsRestricted H) {x : α}
    (hx : x ∈ H.darts) {n i j : ℕ} (hi : i < n) (hj : j < n)
    (hn : n ≤ (H.face x).ncard)
    (heq : H.node ((H.faceMap ^ i) x) = H.node ((H.faceMap ^ j) x)) : i = j := by
  by_cases hlt : i < j
  · exact (faceNode_core H hr hx hlt heq (by omega)).elim
  · rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hlt) with hji | hij
    · exact (faceNode_core H hr hx hji heq.symm (by omega)).elim
    · exact hij.symm

private theorem existsListFaceNodeFunc (H : Hypermap α) (hr : StaticIsRestricted H) :
    ∃ f : α → List (Set α), ∀ x ∈ H.darts,
      (∀ i < (H.face x).ncard, (f x)[i]? = some (H.node ((H.faceMap ^ i) x))) ∧
      (f x).length = (H.face x).ncard ∧ (f x).Nodup ∧ (f x ≠ []) ∧
      (∀ e ∈ listPairs (f x), ∃ i < (H.face x).ncard,
        e = (H.node ((H.faceMap ^ i) x), H.node ((H.faceMap ^ (i + 1)) x))) := by
  classical
  let f : α → List (Set α) := fun x =>
    if x ∈ H.darts then List.ofFn fun i : Fin (H.face x).ncard => H.node ((H.faceMap ^ (i : ℕ)) x)
    else []
  refine ⟨f, fun x hx => ?_⟩
  have hfx : f x = List.ofFn fun i : Fin (H.face x).ncard => H.node ((H.faceMap ^ (i : ℕ)) x) :=
    ite_eq_left_iff.mpr (fun h => absurd hx h)
  have hEL : ∀ i < (H.face x).ncard, (f x)[i]? = some (H.node ((H.faceMap ^ i) x)) := by
    intro i hi; rw [hfx, List.getElem?_eq_some_iff]
    exact ⟨by rw [List.length_ofFn]; exact hi, by rw [List.getElem_ofFn]⟩
  have hlen : (f x).length = (H.face x).ncard := by rw [hfx, List.length_ofFn]
  have hnod : (f x).Nodup := by
    rw [hfx, List.nodup_ofFn]
    intro i j hij; exact Fin.ext (faceNode_inj H hr hx i.isLt j.isLt le_rfl hij)
  have h3le := hr.three_le_ncard_face hx
  refine ⟨hEL, hlen, hnod, fun h0 => by rw [h0, List.length_nil] at hlen; omega, ?_⟩
  intro e he
  obtain ⟨i, hi1, _, he1, he2⟩ := mem_zip_ex he
  rw [getElem_rot1 (f x) i hi1, hlen] at he2
  have w1 : e.1 = H.node ((H.faceMap ^ i) x) :=
    Option.some.inj (he1.symm.trans (hEL i (by omega)))
  rcases Nat.lt_or_ge (i + 1) (H.face x).ncard with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at he2
    exact ⟨i, by omega, Prod.ext w1 (Option.some.inj (he2.symm.trans (hEL (i + 1) hlt)))⟩
  · have hiC : i + 1 = (H.face x).ncard := by omega
    rw [hiC, Nat.mod_self] at he2
    have h0 : e.2 = H.node x := Option.some.inj (he2.symm.trans (hEL 0 (by omega)))
    have w2 : e.2 = H.node ((H.faceMap ^ (H.face x).ncard) x) := by
      rw [h0, H.pow_card_face_apply_self x]
    have hi' : i = (H.face x).ncard - 1 := by omega
    refine ⟨(H.face x).ncard - 1, by omega, ?_⟩
    subst hi'; rw [show (H.face x).ncard - 1 + 1 = (H.face x).ncard by omega]
    exact Prod.ext w1 w2

private theorem listCorFaceSet1 (H : Hypermap α) :
    ∃ S : Finset α, (∀ x ∈ S, x ∈ H.darts) ∧
      (∀ x ∈ H.darts, ∃ y ∈ S, x ∈ H.face y) ∧
      (∀ x ∈ S, ∀ y ∈ S, H.face x = H.face y → x = y) := by
  have aux : ∀ n : ℕ, n ≤ H.faceSet.ncard →
      ∃ S : Finset α, (∀ x ∈ S, x ∈ H.darts) ∧
        (∀ x ∈ S, ∀ y ∈ S, H.face x = H.face y → x = y) ∧ S.card = n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨∅, by simp, by simp, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, hSd, hSinj, hScard⟩ := ih (by omega)
      have hinj : Set.InjOn (fun y : α => H.face y) (↑S) := hSinj
      have himg_sub : (fun y : α => H.face y) '' (↑S) ⊆ H.faceSet := by
        rintro F ⟨y, hy, rfl⟩
        exact (Hypermap.PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.faceMap_permutes y).mp (hSd y
          hy)
      by_cases himg : (fun y : α => H.face y) '' (↑S) = H.faceSet
      · exfalso
        have h1 : ((fun y : α => H.face y) '' (↑S)).ncard = S.card := by
          rw [hinj.ncard_image, Set.ncard_coe_finset]
        rw [himg] at h1; omega
      · have hget : ∃ a ∈ H.faceSet, a ∉ (fun y : α => H.face y) '' (↑S) := by
          by_contra hall
          exact himg (Set.Subset.antisymm himg_sub fun a ha =>
            not_not.mp fun hm => hall ⟨a, ha, hm⟩)
        obtain ⟨a, ⟨x₀, hx₀d, rfl⟩, hane⟩ := hget
        have hx₀nS : x₀ ∉ S := fun hm => hane ⟨x₀, hm, rfl⟩
        refine ⟨S ∪ {x₀}, fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
        · rcases Finset.mem_union.mp hz with hz | hz
          · exact hSd z hz
          · rw [Finset.mem_singleton.mp hz]; exact hx₀d
        · rcases Finset.mem_union.mp hz with hz | hz <;> rcases Finset.mem_union.mp hw with hw | hw
          · exact hSinj z hz w hw hzw
          · rw [Finset.mem_singleton.mp hw] at hzw; exact absurd ⟨z, hz, hzw⟩ hane
          · rw [Finset.mem_singleton.mp hz] at hzw; exact absurd ⟨w, hw, hzw.symm⟩ hane
          · exact (Finset.mem_singleton.mp hz).trans (Finset.mem_singleton.mp hw).symm
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hx₀nS),
            Finset.card_singleton, hScard]
  obtain ⟨S, hSd, hSinj, hScard⟩ := aux _ le_rfl
  have himg_sub : (fun y : α => H.face y) '' (↑S) ⊆ H.faceSet := by
    rintro F ⟨y, hy, rfl⟩
    exact (Hypermap.PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.faceMap_permutes y).mp (hSd y hy)
  have himg : (fun y : α => H.face y) '' (↑S) = H.faceSet :=
    Set.eq_of_subset_of_ncard_le himg_sub
      (by
        have hinjS : Set.InjOn (fun y : α => H.face y) (↑S) := hSinj
        rw [hinjS.ncard_image, Set.ncard_coe_finset]; exact hScard.ge)
      (setOfOrbits_finite H.darts H.faceMap)
  refine ⟨S, hSd, fun x hx => ?_, hSinj⟩
  have hmem : H.face x ∈ (fun y : α => H.face y) '' (↑S) := by
    rw [himg]; exact (Hypermap.PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.faceMap_permutes x).mp
      hx
  obtain ⟨y, hyS, hfy⟩ := hmem
  exact ⟨y, Finset.mem_coe.mp hyS, by dsimp only at hfy; rw [hfy]; exact H.mem_face_self x⟩

private theorem oneToOneDart (H : Hypermap α) (hr : StaticIsRestricted H) {x y : α}
    (hx : x ∈ H.darts) (_hy : y ∈ H.darts)
    (h1 : H.node x = H.node y) (h2 : H.node (H.faceMap x) = H.node (H.faceMap y)) : x = y := by
  refine hr.noDoubleJoins x y hx (h1 ▸ H.mem_node_self y) ?_
  rw [edgeMap_apply_of_plain H hr.plain y, edgeMap_apply_of_plain H hr.plain x,
    nodeNodeMapEq H (H.faceMap x)]
  have m : H.nodeMap (H.faceMap y) ∈ H.node (H.nodeMap (H.faceMap y)) := H.mem_node_self _
  rwa [nodeNodeMapEq H (H.faceMap y), ← h2] at m

/-- Face-cycle enumeration of a restricted hypermap with exactly one representative dart per
face. -/
structure RxOkData (H : Hypermap α) where
  hr : StaticIsRestricted H
  /-- Cyclic list of incident nodes along the face of each dart. -/
  f : α → List (Set α)
  /-- Finite set of representative darts, one for each face. -/
  S : Finset α
  hf : ∀ x ∈ H.darts,
    (∀ i < (H.face x).ncard, (f x)[i]? = some (H.node ((H.faceMap ^ i) x))) ∧
    (f x).length = (H.face x).ncard ∧ (f x).Nodup ∧ (f x) ≠ [] ∧
    (∀ e ∈ listPairs (f x), ∃ i < (H.face x).ncard,
      e = (H.node ((H.faceMap ^ i) x), H.node ((H.faceMap ^ (i + 1)) x)))
  hSd : ∀ x ∈ S, x ∈ H.darts
  hScov : ∀ x ∈ H.darts, ∃ y ∈ S, x ∈ H.face y
  hSinj : ∀ x ∈ S, ∀ y ∈ S, H.face x = H.face y → x = y

namespace RxOkData
variable {H : Hypermap α}

/-- List of face cycles obtained by enumerating the chosen face representatives. -/
noncomputable def L (D : RxOkData H) : List (List (Set α)) := by
  classical exact (D.S.image D.f).toList

theorem mem_L (D : RxOkData H) {l : List (Set α)} : l ∈ D.L ↔ ∃ x ∈ D.S, D.f x = l := by
  classical simp [L, Finset.mem_image]

theorem L_nodup (D : RxOkData H) : D.L.Nodup := by
  classical exact Finset.nodup_toList _

theorem f_len (D : RxOkData H) {x : α} (hx : x ∈ H.darts) : (D.f x).length = (H.face x).ncard :=
  (D.hf x hx).2.1
theorem f_nodup (D : RxOkData H) {x : α} (hx : x ∈ H.darts) : (D.f x).Nodup := (D.hf x hx).2.2.1
theorem f_ne_nil (D : RxOkData H) {x : α} (hx : x ∈ H.darts) : D.f x ≠ [] := (D.hf x hx).2.2.2.1
theorem f_pair (D : RxOkData H) {x : α} (hx : x ∈ H.darts) {e : Set α × Set α}
    (he : e ∈ listPairs (D.f x)) :
    ∃ i < (H.face x).ncard, e = (H.node ((H.faceMap ^ i) x), H.node ((H.faceMap ^ (i + 1)) x)) :=
  (D.hf x hx).2.2.2.2 e he

theorem f_card_pos (D : RxOkData H) {x : α} (hx : x ∈ H.darts) : 0 < (H.face x).ncard := by
  have := D.hr.three_le_ncard_face hx; omega

theorem f_getElem (D : RxOkData H) {x : α} (hx : x ∈ H.darts) {i : ℕ}
    (hi : i < (H.face x).ncard) (hlt : i < (D.f x).length) :
    (D.f x)[i]'hlt = H.node ((H.faceMap ^ i) x) :=
  (List.getElem?_eq_some_iff.mp ((D.hf x hx).1 i hi)).2

theorem f_mem_iff (D : RxOkData H) {x : α} (hx : x ∈ H.darts) {a : Set α} :
    a ∈ D.f x ↔ ∃ i < (H.face x).ncard, a = H.node ((H.faceMap ^ i) x) := by
  constructor
  · intro ha
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨i, by rwa [D.f_len hx] at hi, he ▸ D.f_getElem hx (by rwa [D.f_len hx] at hi) hi⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp ((D.hf x hx).1 i hi)
    exact he ▸ List.getElem_mem hlt

theorem f_pair_getElem? (D : RxOkData H) {x : α} (hx : x ∈ H.darts) {i : ℕ}
    (hi : i < (H.face x).ncard) :
    (listPairs (D.f x))[i]? =
      some (H.node ((H.faceMap ^ i) x), H.node ((H.faceMap ^ (i + 1)) x)) := by
  have hlen := D.f_len hx
  have hlt : i < (listPairs (D.f x)).length := by rw [listPairs_length, hlen]; exact hi
  rw [List.getElem?_eq_getElem hlt]
  have h1 : i < (D.f x).length := by rw [hlen]; exact hi
  have h2 : i < ((D.f x).drop 1 ++ (D.f x).take 1).length := by rw [rot1_length, hlen]; exact hi
  rw [getElemListPairs h1 h2, D.f_getElem hx hi h1, getElem_rot1' (D.f x) h2]
  congr 1
  have hCpos := D.f_card_pos hx
  have hnew : (i + 1) % (H.face x).ncard < (D.f x).length := by rw [hlen]; exact Nat.mod_lt _ hCpos
  rw [getElemConN (Nat.mod_lt _ (by omega)) hnew (by rw [hlen]),
    D.f_getElem hx (Nat.mod_lt _ hCpos) hnew,
    pow_mod_eq (Nat.ne_of_gt hCpos) (H.pow_card_face_apply_self x) (i + 1)]

theorem f_pair_mem (D : RxOkData H) {x : α} (hx : x ∈ H.darts) (k : ℕ) :
    (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) ∈ listPairs (D.f x) := by
  have hCpos := D.f_card_pos hx
  have hC0 := Nat.ne_of_gt hCpos
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (D.f_pair_getElem? hx (Nat.mod_lt k hCpos))
  have hval : (H.node ((H.faceMap ^ (k % (H.face x).ncard)) x),
      H.node ((H.faceMap ^ (k % (H.face x).ncard + 1)) x)) =
      (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) := by
    rw [pow_mod_eq hC0 (H.pow_card_face_apply_self x) k]
    congr 1
    rw [← pow_mod_eq hC0 (H.pow_card_face_apply_self x) (k % (H.face x).ncard + 1),
      mod_succ_mod k (H.face x).ncard hCpos,
      ← pow_mod_eq hC0 (H.pow_card_face_apply_self x) (k + 1)]
  rw [hval] at he
  exact he ▸ List.getElem_mem hlt

theorem f_next (D : RxOkData H) {x : α} (hx : x ∈ H.darts) (k : ℕ) :
    nextEl (D.f x) (H.node ((H.faceMap ^ k) x)) = H.node ((H.faceMap ^ (k + 1)) x) := by
  have hlen := D.f_len hx
  have hCpos := D.f_card_pos hx
  have hC0 := Nat.ne_of_gt hCpos
  have hi : k % (H.face x).ncard < (H.face x).ncard := Nat.mod_lt _ hCpos
  have hmem : H.node ((H.faceMap ^ k) x) ∈ D.f x :=
    (D.f_mem_iff hx).mpr ⟨k % (H.face x).ncard, hi, by rw [pow_mod_eq hC0
      (H.pow_card_face_apply_self x) k]⟩
  rw [nextEl_eq_getD hmem, getD_eq_getElem_of_lt (Nat.mod_lt _ (by rw [hlen]; exact hCpos))]
  have h1 : k % (H.face x).ncard < (D.f x).length := by rw [hlen]; exact hi
  have hget : (D.f x)[k % (H.face x).ncard]'h1 = H.node ((H.faceMap ^ k) x) := by
    rw [D.f_getElem hx hi h1, pow_mod_eq hC0 (H.pow_card_face_apply_self x) k]
  have hidx : (D.f x).idxOf (H.node ((H.faceMap ^ k) x)) = k % (H.face x).ncard := by
    rw [← hget]; exact List.Nodup.idxOf_getElem (D.f_nodup hx) _ h1
  have hidxEq : ((D.f x).idxOf (H.node ((H.faceMap ^ k) x)) + 1) % (D.f x).length =
      (k + 1) % (H.face x).ncard := by rw [hidx, hlen, mod_succ_mod _ _ hCpos]
  have hnew : (k + 1) % (H.face x).ncard < (D.f x).length := by rw [hlen]; exact Nat.mod_lt _ hCpos
  rw [getElemConN (Nat.mod_lt _ (by omega)) hnew hidxEq,
    D.f_getElem hx (Nat.mod_lt _ hCpos) hnew,
    pow_mod_eq hC0 (H.pow_card_face_apply_self x) (k + 1)]

theorem f_prev_pair (D : RxOkData H) {x : α} (hx : x ∈ H.darts) (k : ℕ) :
    prevEl (listPairs (D.f x))
      (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) =
      (H.node ((H.faceMap ^ ((k + (H.face x).ncard - 1) % (H.face x).ncard)) x),
        H.node ((H.faceMap ^ k) x)) := by
  have hCpos := D.f_card_pos hx
  have hC0 := Nat.ne_of_gt hCpos
  have hlenP : (listPairs (D.f x)).length = (H.face x).ncard := by rw [listPairs_length, D.f_len hx]
  have hmem := D.f_pair_mem hx k
  rw [prevEl_eq_getD_idxOf hmem]
  have hmodlt : ((listPairs (D.f x)).idxOf
      (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) +
      (listPairs (D.f x)).length - 1) % (listPairs (D.f x)).length < (listPairs (D.f x)).length :=
    Nat.mod_lt _ (by rw [hlenP]; exact hCpos)
  rw [getD_eq_getElem_of_lt hmodlt]
  have hnodP : (listPairs (D.f x)).Nodup := nodup_zip_of_nodup_left (D.f_nodup hx)
  have hi : k % (H.face x).ncard < (H.face x).ncard := Nat.mod_lt _ hCpos
  have hltp : k % (H.face x).ncard < (listPairs (D.f x)).length := by rw [hlenP]; exact hi
  have hget : (listPairs (D.f x))[k % (H.face x).ncard]'hltp =
      (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) := by
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp (D.f_pair_getElem? hx hi)
    rw [he]; congr 1
    · rw [pow_mod_eq hC0 (H.pow_card_face_apply_self x) k]
    · rw [← pow_mod_eq hC0 (H.pow_card_face_apply_self x) (k % (H.face x).ncard + 1),
        mod_succ_mod k (H.face x).ncard hCpos,
        ← pow_mod_eq hC0 (H.pow_card_face_apply_self x) (k + 1)]
  have hidx : (listPairs (D.f x)).idxOf
      (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) = k % (H.face x).ncard := by
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnodP _ hltp
  have hpidx : (k % (H.face x).ncard + (H.face x).ncard - 1) % (H.face x).ncard =
      (k + (H.face x).ncard - 1) % (H.face x).ncard := by
    have hb : (H.face x).ncard - 1 < (H.face x).ncard := by omega
    rw [show k % (H.face x).ncard + (H.face x).ncard - 1 = k % (H.face x).ncard + ((H.face x).ncard
      - 1) by omega,
        show k + (H.face x).ncard - 1 = k + ((H.face x).ncard - 1) by omega]
    conv_rhs => rw [Nat.add_mod]
    rw [Nat.mod_eq_of_lt hb]
  have hfinal : ((listPairs (D.f x)).idxOf
      (H.node ((H.faceMap ^ k) x), H.node ((H.faceMap ^ (k + 1)) x)) +
      (listPairs (D.f x)).length - 1) % (listPairs (D.f x)).length =
      (k + (H.face x).ncard - 1) % (H.face x).ncard := by
    rw [hidx, hlenP, hpidx]
  have hp_lt : (k + (H.face x).ncard - 1) % (H.face x).ncard < (H.face x).ncard := Nat.mod_lt _
    hCpos
  rw [getElemConN hmodlt (by rw [hlenP]; exact hp_lt) hfinal]
  obtain ⟨_, he2⟩ := List.getElem?_eq_some_iff.mp (D.f_pair_getElem? hx hp_lt)
  rw [he2]; congr 1
  rw [← pow_mod_eq hC0 (H.pow_card_face_apply_self x)
      (((k + (H.face x).ncard - 1) % (H.face x).ncard) + 1),
    mod_pred_succ k (H.face x).ncard hCpos,
    pow_mod_eq hC0 (H.pow_card_face_apply_self x) k]

theorem allUniq_L (D : RxOkData H) : AllUniq D.L := by
  intro l hl; obtain ⟨x, hx, rfl⟩ := D.mem_L.mp hl; exact D.f_nodup (D.hSd x hx)

theorem uniqDarts_L (D : RxOkData H) : (rxListOfDarts D.L).Nodup := by
  refine rxUniqListOfDarts D.L_nodup D.allUniq_L fun x hx y hy hxy e hea heb => ?_
  obtain ⟨a, ha, rfl⟩ := D.mem_L.mp hx
  obtain ⟨b, hb, rfl⟩ := D.mem_L.mp hy
  obtain ⟨i, _, heqa⟩ := D.f_pair (D.hSd a ha) hea
  obtain ⟨j, _, heqb⟩ := D.f_pair (D.hSd b hb) heb
  have hpair := heqa.symm.trans heqb
  have h1 := congrArg Prod.fst hpair
  have h2 : H.node (H.faceMap ((H.faceMap ^ i) a)) = H.node (H.faceMap ((H.faceMap ^ j) b)) := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using congrArg Prod.snd hpair
  have heqij := oneToOneDart H D.hr (H.faceMap_permutes.pow_apply_mem i (D.hSd a ha))
    (H.faceMap_permutes.pow_apply_mem j (D.hSd b hb)) h1 h2
  have hface : H.face a = H.face b :=
    (H.face_eq_of_mem (H.pow_faceMap_mem_face a i)).trans
      (heqij ▸ (H.face_eq_of_mem (H.pow_faceMap_mem_face b j)).symm)
  exact hxy (congrArg D.f (D.hSinj a ha b hb hface))

theorem swapDart_mem (D : RxOkData H) {d : Set α × Set α}
    (hd : d ∈ rxListOfDarts D.L) : (d.2, d.1) ∈ rxListOfDarts D.L := by
  obtain ⟨l, hl, hdl⟩ := rxMemListDarts.mp hd
  obtain ⟨a, haS, rfl⟩ := D.mem_L.mp hl
  obtain ⟨i, _, heq⟩ := D.f_pair (D.hSd a haS) hdl
  rw [heq]
  have hzD := H.faceMap_permutes.pow_apply_mem i (D.hSd a haS)
  have hz1D := H.nodeMap_permutes.apply_mem (H.faceMap_permutes.apply_mem hzD)
  obtain ⟨y, hyS, hzy⟩ := D.hScov _ hz1D
  rw [face_eq_orbit_range] at hzy
  obtain ⟨j, _, hjy⟩ := hzy; simp only [] at hjy
  have hsym := symListDart H D.hr (z := (H.faceMap ^ i) a)
    (z1 := H.nodeMap (H.faceMap ((H.faceMap ^ i) a))) rfl
  refine rxMemListDarts.mpr ⟨D.f y, D.mem_L.mpr ⟨y, hyS, rfl⟩, ?_⟩
  have hp : (H.node ((H.faceMap ^ (i + 1)) a), H.node ((H.faceMap ^ i) a)) =
      (H.node ((H.faceMap ^ j) y), H.node ((H.faceMap ^ (j + 1)) y)) := by
    refine Prod.ext ?_ ?_
    · rw [show (H.faceMap ^ (i + 1)) a = H.faceMap ((H.faceMap ^ i) a) by rw [pow_succ',
      Equiv.Perm.mul_apply],
        ← hsym.1, hjy]
    · rw [show (H.faceMap ^ (j + 1)) y = H.faceMap ((H.faceMap ^ j) y) by rw [pow_succ',
      Equiv.Perm.mul_apply],
        hjy]; exact hsym.2.symm
  rw [hp]; exact D.f_pair_mem (D.hSd y hyS) j

theorem goodList_L (D : RxOkData H) : rxGoodList D.L :=
  ⟨D.uniqDarts_L, fun l hl => by obtain ⟨a, ha, rfl⟩ := D.mem_L.mp hl; exact D.f_ne_nil (D.hSd a
    ha),
   fun _ hd => D.swapDart_mem hd⟩

/-- Represent a hypermap dart by its node and the node of its face successor. -/
def isoMap (_D : RxOkData H) (x : α) : Set α × Set α := (H.node x, H.node (H.faceMap x))

theorem isoMap_pow (D : RxOkData H) (y : α) (i : ℕ) :
    D.isoMap ((H.faceMap ^ i) y) = (H.node ((H.faceMap ^ i) y), H.node ((H.faceMap ^ (i + 1)) y)) :=
      by
  simp [isoMap, pow_succ', Equiv.Perm.mul_apply]

theorem isoMap_mem (D : RxOkData H) {x : α} (hx : x ∈ H.darts) :
    D.isoMap x ∈ rxListOfDarts D.L := by
  obtain ⟨y, hyS, hxy⟩ := D.hScov x hx
  rw [face_eq_orbit_range] at hxy
  obtain ⟨i, _, hiy⟩ := hxy; simp only [] at hiy
  rw [← hiy, D.isoMap_pow]
  exact rxMemListDarts.mpr ⟨D.f y, D.mem_L.mpr ⟨y, hyS, rfl⟩, D.f_pair_mem (D.hSd y hyS) i⟩

theorem isoMap_surjOn (D : RxOkData H) :
    Set.SurjOn D.isoMap ↑H.darts {d | d ∈ rxListOfDarts D.L} := by
  intro d hd
  obtain ⟨l, hl, hdl⟩ := rxMemListDarts.mp hd
  obtain ⟨y, hyS, rfl⟩ := D.mem_L.mp hl
  obtain ⟨i, _, heq⟩ := D.f_pair (D.hSd y hyS) hdl
  exact ⟨(H.faceMap ^ i) y, Finset.mem_coe.mpr (H.faceMap_permutes.pow_apply_mem i (D.hSd y hyS)),
    heq ▸ D.isoMap_pow y i⟩

theorem isoMap_bijOn (D : RxOkData H) (hL : rxGoodList D.L) :
    Set.BijOn D.isoMap ↑H.darts ↑(hypermapOfListG D.L hL).darts := by
  rw [darts_hypermapOfListG]
  exact ⟨fun _ hx => D.isoMap_mem (Finset.mem_coe.mp hx),
    fun x hx y hy hxy => oneToOneDart H D.hr (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy)
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy),
    D.isoMap_surjOn⟩

theorem isoMap_mem_hypermap (D : RxOkData H) (hL : rxGoodList D.L) {x : α} (hx : x ∈ H.darts) :
    D.isoMap x ∈ (hypermapOfListG D.L hL).darts := (D.isoMap_bijOn hL).1 hx

theorem isoMap_edge (D : RxOkData H) (hL : rxGoodList D.L) {x : α} (hx : x ∈ H.darts) :
    (hypermapOfListG D.L hL).edgeMap (D.isoMap x) = D.isoMap (H.edgeMap x) := by
  rw [edgeMap_hypermapOfListG D.L hL (D.isoMap_mem_hypermap hL hx),
    edgeMap_apply_of_plain H D.hr.plain x]
  have hsym := symListDart H D.hr (z := x) (z1 := H.nodeMap (H.faceMap x)) rfl
  change (H.node (H.faceMap x), H.node x) =
    (H.node (H.nodeMap (H.faceMap x)), H.node (H.faceMap (H.nodeMap (H.faceMap x))))
  rw [hsym.1, hsym.2]

theorem isoMap_node (D : RxOkData H) (hL : rxGoodList D.L) {x : α} (hx : x ∈ H.darts) :
    (hypermapOfListG D.L hL).nodeMap (D.isoMap x) = D.isoMap (H.nodeMap x) := by
  obtain ⟨y, hyS, hxy⟩ := D.hScov x hx
  rw [face_eq_orbit_range] at hxy
  obtain ⟨i, hiRange, hiy⟩ := hxy; simp only [] at hiy
  have hiC : i < (H.face y).ncard := Finset.mem_range.mp hiRange
  have hyD := D.hSd y hyS
  subst x
  have hfaceEq : rxFindFace D.L (D.isoMap ((H.faceMap ^ i) y)) = listPairs (D.f y) :=
    rxFindFace_eq_of_mem D.uniqDarts_L (D.mem_L.mpr ⟨y, hyS, rfl⟩)
      (by rw [D.isoMap_pow]; exact D.f_pair_mem hyD i)
  rw [nodeMap_hypermapOfListG D.L hL (D.isoMap_mem_hypermap hL hx)]
  change rxESwap (prevEl (rxFindFace D.L (D.isoMap ((H.faceMap ^ i) y)))
      (D.isoMap ((H.faceMap ^ i) y))) = D.isoMap (H.nodeMap ((H.faceMap ^ i) y))
  rw [hfaceEq, D.isoMap_pow y i, D.f_prev_pair hyD i]
  have hCpos := D.f_card_pos hyD
  have hzp : H.faceMap ((H.faceMap ^ ((i + (H.face y).ncard - 1) % (H.face y).ncard)) y) =
      (H.faceMap ^ i) y := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ',
      ← pow_mod_eq (Nat.ne_of_gt hCpos) (H.pow_card_face_apply_self y),
      mod_pred_succ i (H.face y).ncard hCpos, Nat.mod_eq_of_lt hiC]
  have hsym := symListDart H D.hr
    (z := (H.faceMap ^ ((i + (H.face y).ncard - 1) % (H.face y).ncard)) y)
    (z1 := H.nodeMap (H.faceMap ((H.faceMap ^ ((i + (H.face y).ncard - 1) % (H.face y).ncard)) y)))
      rfl
  change (H.node ((H.faceMap ^ i) y),
      H.node ((H.faceMap ^ ((i + (H.face y).ncard - 1) % (H.face y).ncard)) y)) =
    (H.node (H.nodeMap ((H.faceMap ^ i) y)), H.node (H.faceMap (H.nodeMap ((H.faceMap ^ i) y))))
  conv_rhs => rw [← hzp]
  rw [hsym.1, hsym.2, hzp]

theorem isoMap_face (D : RxOkData H) (hL : rxGoodList D.L) {x : α} (hx : x ∈ H.darts) :
    (hypermapOfListG D.L hL).faceMap (D.isoMap x) = D.isoMap (H.faceMap x) := by
  obtain ⟨y, hyS, hxy⟩ := D.hScov x hx
  rw [face_eq_orbit_range] at hxy
  obtain ⟨i, _, hiy⟩ := hxy; simp only [] at hiy
  have hyD := D.hSd y hyS
  subst x
  have hfaceEq : rxFindFace D.L (D.isoMap ((H.faceMap ^ i) y)) = listPairs (D.f y) :=
    rxFindFace_eq_of_mem D.uniqDarts_L (D.mem_L.mpr ⟨y, hyS, rfl⟩)
      (by rw [D.isoMap_pow]; exact D.f_pair_mem hyD i)
  rw [faceMap_hypermapOfListG D.L hL (D.isoMap_mem_hypermap hL hx)]
  change nextEl (rxFindFace D.L (D.isoMap ((H.faceMap ^ i) y))) (D.isoMap ((H.faceMap ^ i) y)) =
    D.isoMap (H.faceMap ((H.faceMap ^ i) y))
  rw [hfaceEq, D.isoMap_pow y i, nextElListPairsG (D.f_nodup hyD) (D.f_pair_mem hyD i), D.f_next hyD
    (i + 1)]
  simp [isoMap, pow_succ', Equiv.Perm.mul_apply]

theorem iso_hypermapOfListG (D : RxOkData H) (hL : rxGoodList D.L) :
    H.Iso (hypermapOfListG D.L hL) :=
  ⟨D.isoMap, D.isoMap_bijOn hL, fun _ hx => ⟨D.isoMap_edge hL hx, D.isoMap_node hL hx, D.isoMap_face
    hL hx⟩⟩

theorem isoMap_node_pow (D : RxOkData H) (hL : rxGoodList D.L) (k : ℕ) {z : α} (hz : z ∈ H.darts) :
    ((hypermapOfListG D.L hL).nodeMap ^ k) (D.isoMap z) = D.isoMap ((H.nodeMap ^ k) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, D.isoMap_node hL (H.nodeMap_permutes.pow_apply_mem k
      hz),
      pow_succ', Equiv.Perm.mul_apply]

theorem goodListNodes_L (D : RxOkData H) (hL : rxGoodList D.L) : rxGoodListNodes D.L hL := by
  have horb : ∀ z ∈ H.darts,
      orbitMap (hypermapOfListG D.L hL).nodeMap (D.isoMap z) = D.isoMap '' H.node z := by
    intro z hz; ext w; constructor
    · rintro ⟨k, hk⟩; exact ⟨(H.nodeMap ^ k) z, ⟨k, rfl⟩, (D.isoMap_node_pow hL k hz).symm.trans hk⟩
    · rintro ⟨v, ⟨k, rfl⟩, rfl⟩; exact ⟨k, D.isoMap_node_pow hL k hz⟩
  have himg_node : ∀ z ∈ H.darts,
      D.isoMap '' H.node z = {d | d ∈ rxListOfDarts D.L ∧ d.1 = H.node z} := by
    intro z hz; ext d; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨D.isoMap_mem (Finset.mem_coe.mp (H.node_subset_darts hz hw)), (H.node_eq_of_mem
        hw).symm⟩
    · rintro ⟨hd, hd1⟩
      obtain ⟨w, _, hwd⟩ := D.isoMap_surjOn hd
      have hnd : H.node w = H.node z := (congrArg Prod.fst hwd).trans hd1
      exact ⟨w, hnd ▸ H.mem_node_self w, hwd⟩
  have hel : ∀ x : Set α, x ∈ rxElementsOfList D.L ↔ ∃ z ∈ H.darts, H.node z = x := by
    intro x; constructor
    · intro hx
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp (by simpa [rxElementsOfList, rxListOfElements]
        using hx)
      obtain ⟨y, hyS, rfl⟩ := D.mem_L.mp hl
      obtain ⟨i, _, hxi⟩ := (D.f_mem_iff (D.hSd y hyS)).mp hxl
      exact ⟨(H.faceMap ^ i) y, H.faceMap_permutes.pow_apply_mem i (D.hSd y hyS), hxi.symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hyS, hzy⟩ := D.hScov z hz
      rw [face_eq_orbit_range] at hzy
      obtain ⟨i, hiR, hiz⟩ := hzy; simp only [] at hiz
      change H.node z ∈ D.L.flatten.dedup
      rw [List.mem_dedup, List.mem_flatten]
      exact ⟨D.f y, D.mem_L.mpr ⟨y, hyS, rfl⟩,
        hiz ▸ (D.f_mem_iff (D.hSd y hyS)).mpr ⟨i, Finset.mem_range.mp hiR, rfl⟩⟩
  unfold rxGoodListNodes rxNodesOfListSet
  ext S; constructor
  · rintro ⟨d, hd, rfl⟩
    have hd' : d ∈ rxListOfDarts D.L := by
      have h : d ∈ (↑(hypermapOfListG D.L hL).darts : Set _) := hd
      rwa [darts_hypermapOfListG] at h
    obtain ⟨z, hz, hzd⟩ := D.isoMap_surjOn hd'
    refine ⟨H.node z, (hel _).mpr ⟨z, hz, rfl⟩, ?_⟩
    rw [← hzd, horb z hz, himg_node z hz]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (hel x).mp hx
    exact ⟨D.isoMap z, D.isoMap_mem_hypermap hL hz, (horb z hz).trans (himg_node z hz)⟩

end RxOkData

/-- `RXOKSKC` (`RXOKSKC.hl`:523), isolated with zero banned imports. -/
theorem RXOKSKC (H : Hypermap α) (hr : StaticIsRestricted H) :
    ∃ L : List (List (Set α)), ∃ hL : rxGoodList L,
      AllUniq L ∧ rxGoodListNodes L hL ∧ H.Iso (hypermapOfListG L hL) := by
  obtain ⟨f, hf⟩ := existsListFaceNodeFunc H hr
  obtain ⟨S, hSd, hScov, hSinj⟩ := listCorFaceSet1 H
  let D : RxOkData H := { hr, f, S, hf, hSd, hScov, hSinj }
  exact ⟨D.L, D.goodList_L, D.allUniq_L, D.goodListNodes_L D.goodList_L, D.iso_hypermapOfListG
    D.goodList_L⟩

end GenericListHypermap

/-! ## §3 `ℕ`-Encoding Transport (`JXBJOAB`) -/

section NumTransport

variable {α β : Type*}

/-- `hypermapOfListStatic` is `hypermapOfListG` specialized to `fgraph ℕ`. -/
noncomputable abbrev hypermapOfListStatic (L : fgraph ℕ) (hL : GoodList L) : Hypermap (ℕ × ℕ) :=
  hypermapOfListG L hL

/-- `GoodListNodesStatic` on `fgraph ℕ`. -/
abbrev GoodListNodesStatic (L : fgraph ℕ) (hL : GoodList L) : Prop :=
  rxGoodListNodes L hL

private theorem rxListOfDartsMap (φ : α → β) (L : List (List α)) :
    rxListOfDarts (L.map (List.map φ)) = (rxListOfDarts L).map (fun d => (φ d.1, φ d.2)) := by
  change ((L.map (List.map φ)).map listPairs).flatten =
    ((L.map listPairs).flatten).map (fun d => (φ d.1, φ d.2))
  rw [List.map_map,
    List.map_congr_left (f := listPairs ∘ List.map φ)
      (g := fun l => (listPairs l).map (fun d : α × α => (φ d.1, φ d.2)))
      (fun l _ => listPairs_map φ l)]
  exact (List.map_flatMap ..).symm

private theorem mem_flatten_of_mem_listPairs {L : List (List α)} {l : List α} {d : α × α}
    (hl : l ∈ L) (hd : d ∈ listPairs l) : d.1 ∈ L.flatten ∧ d.2 ∈ L.flatten := by
  have h1 := List.of_mem_zip (show (d.1, d.2) ∈ l.zip (l.drop 1 ++ l.take 1) from hd)
  refine ⟨List.mem_flatten.mpr ⟨l, hl, h1.1⟩, ?_⟩
  rcases List.mem_append.mp h1.2 with h | h
  · exact List.mem_flatten.mpr ⟨l, hl, List.drop_subset 1 l h⟩
  · exact List.mem_flatten.mpr ⟨l, hl, List.take_subset 1 l h⟩

private theorem rxInjOnListOfDarts {L : List (List α)} {φ : α → β}
    (hinj : ∀ u ∈ L.flatten, ∀ v ∈ L.flatten, φ u = φ v → u = v)
    (d e : α × α) (hd : d ∈ rxListOfDarts L) (he : e ∈ rxListOfDarts L)
    (h : (φ d.1, φ d.2) = (φ e.1, φ e.2)) : d = e := by
  obtain ⟨l, hl, hdl⟩ := rxMemListDarts.mp hd
  obtain ⟨m, hm, hem⟩ := rxMemListDarts.mp he
  have hdm := mem_flatten_of_mem_listPairs hl hdl
  have hem' := mem_flatten_of_mem_listPairs hm hem
  exact Prod.ext (hinj d.1 hdm.1 e.1 hem'.1 (congrArg Prod.fst h))
    (hinj d.2 hdm.2 e.2 hem'.2 (congrArg Prod.snd h))

private theorem rxMapGoodList {L : List (List α)} {φ : α → β}
    (hinj : ∀ u ∈ L.flatten, ∀ v ∈ L.flatten, φ u = φ v → u = v)
    (hgood : rxGoodList L) : rxGoodList (L.map (List.map φ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rxListOfDartsMap]
    exact nodup_map_on (fun u hu v hv => rxInjOnListOfDarts hinj u v hu hv) hgood.1
  · intro l hl; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact fun hc => hgood.2.1 m hm (List.map_eq_nil_iff.mp hc)
  · intro d hd; rw [rxListOfDartsMap, List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    rw [rxListOfDartsMap, List.mem_map]
    exact ⟨(c.2, c.1), hgood.2.2 c hc, rfl⟩

private theorem rxFindFaceMap [DecidableEq α] [DecidableEq β] {L : List (List α)} {φ : α → β}
    (hinj : ∀ u ∈ L.flatten, ∀ v ∈ L.flatten, φ u = φ v → u = v)
    (d : α × α) (hd : d ∈ rxListOfDarts L) :
    rxFindFace (L.map (List.map φ)) (φ d.1, φ d.2) =
      (rxFindFace L d).map (fun x => (φ x.1, φ x.2)) := by
  obtain ⟨l0, hl0, hdl0⟩ := rxMemListDarts.mp hd
  have hdm := mem_flatten_of_mem_listPairs hl0 hdl0
  unfold rxFindFace
  rw [List.find?_map]
  have hpred : ∀ l ∈ L, decide ((φ d.1, φ d.2) ∈ listPairs (l.map φ)) = decide (d ∈ listPairs l) :=
    by
    intro l hl
    refine Bool.decide_congr ⟨?_, ?_⟩
    · intro hm
      rw [listPairs_map, List.mem_map] at hm
      obtain ⟨c, hc, hcd⟩ := hm
      have hcm := mem_flatten_of_mem_listPairs hl hc
      have hce : c = d := Prod.ext (hinj c.1 hcm.1 d.1 hdm.1 (congrArg Prod.fst hcd))
        (hinj c.2 hcm.2 d.2 hdm.2 (congrArg Prod.snd hcd))
      exact hce ▸ hc
    · intro hm
      rw [listPairs_map]
      exact List.mem_map.mpr ⟨d, hm, rfl⟩
  have hfind_congr : ∀ (xs : List (List α)) (p q : List α → Bool),
      (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q := by
    intro xs p q h
    induction xs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.find?_cons, h a (List.mem_cons_self ..)]
      cases q a <;> simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  have hfind_eq := hfind_congr L (fun l => decide ((φ d.1, φ d.2) ∈ listPairs (l.map φ)))
    (fun l => decide (d ∈ listPairs l)) hpred
  change listPairs ((Option.map (List.map φ)
    (L.find? (fun l => decide ((φ d.1, φ d.2) ∈ listPairs (l.map φ))))).getD []) = _
  rw [hfind_eq]
  cases hf : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none =>
    exact absurd hdl0 (by simpa using List.find?_eq_none.mp hf l0 hl0)
  | some m =>
    exact listPairs_map φ m

private theorem rxMapTransport [DecidableEq α] [DecidableEq β] {L : List (List α)} {φ : α → β}
    (hinj : ∀ u ∈ L.flatten, ∀ v ∈ L.flatten, φ u = φ v → u = v)
    (hL : rxGoodList L) (huniq : AllUniq L) (hgn : rxGoodListNodes L hL) :
    ∃ hL' : rxGoodList (L.map (List.map φ)),
      AllUniq (L.map (List.map φ)) ∧
      rxGoodListNodes (L.map (List.map φ)) hL' ∧
      (hypermapOfListG L hL).Iso (hypermapOfListG (L.map (List.map φ)) hL') := by
  have hL' := rxMapGoodList hinj hL
  have huniq' : AllUniq (L.map (List.map φ)) := by
    intro l hl; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact nodup_map_on (fun u hu v hv => hinj u (List.mem_flatten.mpr ⟨m, hm, hu⟩)
      v (List.mem_flatten.mpr ⟨m, hm, hv⟩)) (huniq m hm)
  let g : α × α → β × β := fun d => (φ d.1, φ d.2)
  have hbij : Set.BijOn g ↑(hypermapOfListG L hL).darts ↑(hypermapOfListG (L.map (List.map φ))
    hL').darts := by
    rw [darts_hypermapOfListG, darts_hypermapOfListG]
    refine ⟨fun x hx => by rw [rxListOfDartsMap]; exact List.mem_map.mpr ⟨x, hx, rfl⟩,
      fun x hx y hy => rxInjOnListOfDarts hinj x y hx hy, fun y hy => ?_⟩
    have hy' : y ∈ rxListOfDarts (L.map (List.map φ)) := hy
    rw [rxListOfDartsMap, List.mem_map] at hy'
    obtain ⟨c, hc, rfl⟩ := hy'; exact ⟨c, hc, rfl⟩
  have hcomm : ∀ d ∈ (hypermapOfListG L hL).darts,
      (hypermapOfListG (L.map (List.map φ)) hL').edgeMap (g d) = g ((hypermapOfListG L hL).edgeMap
        d) ∧
      (hypermapOfListG (L.map (List.map φ)) hL').nodeMap (g d) = g ((hypermapOfListG L hL).nodeMap
        d) ∧
      (hypermapOfListG (L.map (List.map φ)) hL').faceMap (g d) = g ((hypermapOfListG L hL).faceMap
        d) := by
    intro d hd
    have hd2 := hbij.1 hd
    have hds : d ∈ rxListOfDarts L := by
      have h : d ∈ (↑(hypermapOfListG L hL).darts : Set _) := hd
      rwa [darts_hypermapOfListG] at h
    have hFF := rxFindFaceMap hinj d hds
    have hinjF : ∀ u ∈ rxFindFace L d, ∀ v ∈ rxFindFace L d, g u = g v → u = v :=
      fun u hu v hv => rxInjOnListOfDarts hinj u v (rxMemDarts_of_mem_rxFindFace hu)
        (rxMemDarts_of_mem_rxFindFace hv)
    have hFd : d ∈ rxFindFace L d := (rxDartInFindFace L d).mpr hds
    refine ⟨?_, ?_, ?_⟩
    · rw [edgeMap_hypermapOfListG _ _ hd2, edgeMap_hypermapOfListG _ _ hd]; rfl
    · rw [nodeMap_hypermapOfListG _ _ hd2, nodeMap_hypermapOfListG _ _ hd]
      change rxESwap (prevEl (rxFindFace (L.map (List.map φ)) (g d)) (g d)) = g (rxESwap (prevEl
        (rxFindFace L d) d))
      rw [hFF, prevEl_map hinjF hFd]; rfl
    · rw [faceMap_hypermapOfListG _ _ hd2, faceMap_hypermapOfListG _ _ hd]
      change nextEl (rxFindFace (L.map (List.map φ)) (g d)) (g d) = g (nextEl (rxFindFace L d) d)
      rw [show rxFindFace (L.map (List.map φ)) (g d) = (rxFindFace L d).map g from hFF,
        nextEl_map hinjF hFd]
  have hgn' : rxGoodListNodes (L.map (List.map φ)) hL' := by
    have hnpow : ∀ k z, z ∈ (hypermapOfListG L hL).darts →
        ((hypermapOfListG (L.map (List.map φ)) hL').nodeMap ^ k) (g z) =
          g (((hypermapOfListG L hL).nodeMap ^ k) z) := by
      intro k; induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro z hz
        rw [pow_succ', Equiv.Perm.mul_apply, ih z hz,
          (hcomm _ ((hypermapOfListG L hL).nodeMap_permutes.pow_apply_mem k hz)).2.1,
          pow_succ', Equiv.Perm.mul_apply]
    have hns : (hypermapOfListG (L.map (List.map φ)) hL').nodeSet =
        (fun S : Set (α × α) => g '' S) '' (hypermapOfListG L hL).nodeSet := by
      ext N; constructor
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨z, hz, hzd⟩ := hbij.2.2 hd
        refine ⟨orbitMap (hypermapOfListG L hL).nodeMap z, ⟨z, hz, rfl⟩, ?_⟩
        rw [← hzd]; ext w; constructor
        · rintro ⟨v, ⟨k, rfl⟩, rfl⟩; exact ⟨k, hnpow k z hz⟩
        · rintro ⟨k, hk⟩; exact ⟨((hypermapOfListG L hL).nodeMap ^ k) z, ⟨k, rfl⟩, (hnpow k z
          hz).symm.trans hk⟩
      · rintro ⟨S, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨g z, hbij.1 hz, ?_⟩
        ext w; constructor
        · rintro ⟨k, hk⟩; exact ⟨((hypermapOfListG L hL).nodeMap ^ k) z, ⟨k, rfl⟩, (hnpow k z
          hz).symm.trans hk⟩
        · rintro ⟨v, ⟨k, rfl⟩, rfl⟩; exact ⟨k, hnpow k z hz⟩
    have hfib : ∀ x ∈ rxElementsOfList L,
        {d : β × β | d ∈ rxListOfDarts (L.map (List.map φ)) ∧ d.1 = φ x} =
          g '' {d : α × α | d ∈ rxListOfDarts L ∧ d.1 = x} := by
      intro x hx; ext d'; constructor
      · rintro ⟨hd', h1⟩
        rw [rxListOfDartsMap, List.mem_map] at hd'
        obtain ⟨d, hdmem, rfl⟩ := hd'
        obtain ⟨l, hl, hdl⟩ := rxMemListDarts.mp hdmem
        have hxf : x ∈ L.flatten := List.mem_dedup.mp hx
        exact ⟨d, ⟨hdmem, hinj d.1 (mem_flatten_of_mem_listPairs hl hdl).1 x hxf h1⟩, rfl⟩
      · rintro ⟨d, ⟨hdmem, hd1⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [rxListOfDartsMap]
          exact List.mem_map.mpr ⟨d, hdmem, rfl⟩
        · simpa [g] using congrArg φ hd1
    have hE : rxElementsOfList (L.map (List.map φ)) = φ '' rxElementsOfList L := by
      ext y; constructor
      · intro hy
        obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp (List.mem_dedup.mp hy)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hyl
        exact ⟨v, List.mem_dedup.mpr (List.mem_flatten.mpr ⟨a, ha, hv⟩), rfl⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp (List.mem_dedup.mp hu)
        exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨l.map φ, List.mem_map_of_mem hl,
          List.mem_map_of_mem hul⟩)
    unfold rxGoodListNodes at hgn ⊢
    rw [hns, hgn]; unfold rxNodesOfListSet
    rw [hE, ← Set.image_comp, Set.image_image]
    exact (Set.image_congr (fun x hx => hfib x hx)).symm
  exact ⟨hL', huniq', hgn', ⟨g, hbij, hcomm⟩⟩

end NumTransport

/-! ## §4 `Hypermap.Iso` Transport of `StaticIsRestricted` -/

section IsoTransport

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem iso_pow_comm {H : Hypermap α} {f : α → β}
    {p : Equiv.Perm α} {q : Equiv.Perm β} (hp : PermutesOn p H.darts)
    (hcomm : ∀ x ∈ H.darts, q (f x) = f (p x)) (k : ℕ) {z : α} (hz : z ∈ H.darts) :
    (q ^ k) (f z) = f ((p ^ k) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hcomm _ (hp.pow_apply_mem k hz),
      pow_succ', Equiv.Perm.mul_apply]

omit [DecidableEq β] in
theorem iso_orbit_image {H : Hypermap α} {f : α → β}
    {p : Equiv.Perm α} {q : Equiv.Perm β} (hp : PermutesOn p H.darts)
    (hcomm : ∀ x ∈ H.darts, q (f x) = f (p x)) {z : α} (hz : z ∈ H.darts) :
    orbitMap q (f z) = f '' orbitMap p z := by
  ext w; constructor
  · rintro ⟨k, hk⟩; exact ⟨(p ^ k) z, ⟨k, rfl⟩, (iso_pow_comm hp hcomm k hz).symm.trans hk⟩
  · rintro ⟨v, ⟨k, rfl⟩, rfl⟩; exact ⟨k, iso_pow_comm hp hcomm k hz⟩

private theorem iso_setOfOrbits_image {H : Hypermap α} {G : Hypermap β} {f : α → β}
    {p : Equiv.Perm α} {q : Equiv.Perm β} (hp : PermutesOn p H.darts)
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hcomm : ∀ x ∈ H.darts, q (f x) = f (p x)) :
    setOfOrbits G.darts q = (fun s => f '' s) '' setOfOrbits H.darts p := by
  ext S; constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨z, hz, hzd⟩ := hbij.2.2 hd
    exact ⟨orbitMap p z, ⟨z, hz, rfl⟩, hzd ▸ (iso_orbit_image hp hcomm hz).symm⟩
  · rintro ⟨S, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f z, hbij.1 hz, iso_orbit_image hp hcomm hz⟩

private theorem image_injOn_of_subset {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts) {𝒯 : Set (Set α)}
    (hsub : ∀ S ∈ 𝒯, S ⊆ ↑H.darts) : Set.InjOn (fun S : Set α => f '' S) 𝒯 := by
  intro S1 h1 S2 h2 heq
  dsimp only at heq
  ext x; constructor
  · intro hx
    have hfx : f x ∈ f '' S2 := by rw [← heq]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hfy⟩ := hfx
    exact (hbij.2.1 (hsub S2 h2 hy) (hsub S1 h1 hx) hfy) ▸ hy
  · intro hx
    have hfx : f x ∈ f '' S1 := by rw [heq]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hfy⟩ := hfx
    exact (hbij.2.1 (hsub S1 h1 hy) (hsub S2 h2 hx) hfy) ▸ hy

private theorem iso_ncard_orbits {H : Hypermap α} {G : Hypermap β} {f : α → β}
    {p : Equiv.Perm α} {q : Equiv.Perm β} (hp : PermutesOn p H.darts)
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hcomm : ∀ x ∈ H.darts, q (f x) = f (p x)) :
    (setOfOrbits G.darts q).ncard = (setOfOrbits H.darts p).ncard := by
  rw [iso_setOfOrbits_image hp hbij hcomm]
  exact (image_injOn_of_subset hbij fun S hS => by
    obtain ⟨z, hz, rfl⟩ := hS; exact orbitMap_subset_of_permutesOn hp hz).ncard_image

private theorem iso_goOneStep_iff {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hcomm : ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) ∧
      G.nodeMap (f x) = f (H.nodeMap x) ∧ G.faceMap (f x) = f (H.faceMap x))
    {x y : α} (hx : x ∈ H.darts) (hy : y ∈ H.darts) :
    G.goOneStep (f x) (f y) ↔ H.goOneStep x y := by
  unfold Hypermap.goOneStep
  obtain ⟨he, hn, hf⟩ := hcomm x hx
  rw [he, hn, hf]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (hbij.2.1 hy (H.edgeMap_permutes.apply_mem hx) h)
    · exact Or.inr (Or.inl (hbij.2.1 hy (H.nodeMap_permutes.apply_mem hx) h))
    · exact Or.inr (Or.inr (hbij.2.1 hy (H.faceMap_permutes.apply_mem hx) h))
  · rintro (h | h | h) <;> simp [h]

private theorem iso_combComponent_image {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hcomm : ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) ∧
      G.nodeMap (f x) = f (H.nodeMap x) ∧ G.faceMap (f x) = f (H.faceMap x))
    {x : α} (hx : x ∈ H.darts) :
    G.combComponent (f x) = f '' H.combComponent x := by
  have hstep_mem : ∀ {H' : Hypermap α} {u v : α}, u ∈ H'.darts → H'.goOneStep u v → v ∈ H'.darts :=
    by
    intro H' u v hu h
    rcases h with rfl | rfl | rfl
    · exact H'.edgeMap_permutes.apply_mem hu
    · exact H'.nodeMap_permutes.apply_mem hu
    · exact H'.faceMap_permutes.apply_mem hu
  have hstep_memG : ∀ {u v : β}, u ∈ G.darts → G.goOneStep u v → v ∈ G.darts := by
    intro u v hu h
    rcases h with rfl | rfl | rfl
    · exact G.edgeMap_permutes.apply_mem hu
    · exact G.nodeMap_permutes.apply_mem hu
    · exact G.faceMap_permutes.apply_mem hu
  ext w; constructor
  · rintro ⟨p, n, hp0, hpn, hp⟩
    have hbuild : ∀ k ≤ n, ∃ q : ℕ → α, H.isPath q k ∧ q 0 = x ∧
        (∀ i ≤ k, q i ∈ H.darts ∧ f (q i) = p i) := by
      intro k; induction k with
      | zero =>
        intro _; exact ⟨fun _ => x, trivial, rfl, fun i hi => by
          obtain rfl : i = 0 := by omega
          exact ⟨hx, hp0.symm⟩⟩
      | succ k ih =>
        intro hk
        obtain ⟨q, hq, hq0, hqf⟩ := ih (by omega)
        have hpkD : p k ∈ G.darts := by rw [← (hqf k le_rfl).2]; exact hbij.1 (hqf k le_rfl).1
        have hstep : G.goOneStep (p k) (p (k + 1)) := ((G.isPath_succ p k).mp (G.isPath_mono hp
          hk)).2
        have hpk1D : p (k + 1) ∈ G.darts := hstep_memG hpkD hstep
        obtain ⟨z, hz, hfz⟩ := hbij.2.2 hpk1D
        have hqstep : H.goOneStep (q k) z :=
          (iso_goOneStep_iff hbij hcomm (hqf k le_rfl).1 hz).mp (by
            rw [(hqf k le_rfl).2, hfz]
            exact hstep)
        refine ⟨fun i => if i ≤ k then q i else z, ?_, by simp [hq0], fun i hi => ?_⟩
        · rw [H.isPath_iff]; intro i hi'
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
          · simp only [Nat.le_of_lt hlt, show i + 1 ≤ k by omega, ite_true]
            exact (H.isPath_iff q k).mp hq i hlt
          · rw [heq, ite_eq_left le_rfl, ite_eq_right (by omega)]
            exact hqstep
        · by_cases hik : i ≤ k
          · simp only [hik, ite_true]; exact hqf i hik
          · have hiEq : i = k + 1 := by omega
            dsimp only; rw [ite_eq_right_iff.mpr (fun h => absurd h hik), hiEq]; exact ⟨hz, hfz⟩
    obtain ⟨q, hq, hq0, hqf⟩ := hbuild n le_rfl
    exact ⟨q n, ⟨q, n, hq0, rfl, hq⟩, (hqf n le_rfl).2.trans hpn⟩
  · rintro ⟨y, ⟨q, n, hq0, hqn, hq⟩, rfl⟩
    have hqD : ∀ i ≤ n, q i ∈ H.darts := by
      intro i; induction i with
      | zero => intro _; rw [hq0]; exact hx
      | succ i ih =>
        intro hi
        have hst := ((H.isPath_succ q i).mp (H.isPath_mono hq hi)).2
        exact hstep_mem (ih (by omega)) hst
    refine ⟨f ∘ q, n, by simp [hq0], by simp [hqn],
      (G.isPath_iff (f ∘ q) n).mpr fun i hi => ?_⟩
    exact (iso_goOneStep_iff hbij hcomm (hqD i (by omega)) (hqD (i + 1) hi)).mpr
      ((H.isPath_iff q n).mp hq i hi)

/-- Transport `StaticIsRestricted` along `Hypermap.Iso`. -/
theorem iso_preserves_staticIsRestricted {H : Hypermap α} {G : Hypermap β}
    (hiso : H.Iso G) (hr : StaticIsRestricted H) : StaticIsRestricted G := by
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have he : ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) := fun x hx => (hcomm x hx).1
  have hn : ∀ x ∈ H.darts, G.nodeMap (f x) = f (H.nodeMap x) := fun x hx => (hcomm x hx).2.1
  have hf : ∀ x ∈ H.darts, G.faceMap (f x) = f (H.faceMap x) := fun x hx => (hcomm x hx).2.2
  have hcomp_img : G.setOfComponents = (fun s => f '' s) '' H.setOfComponents := by
    ext C; constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hbij.2.2 hd
      exact ⟨H.combComponent z, ⟨z, hz, rfl⟩, (iso_combComponent_image hbij hcomm hz).symm⟩
    · rintro ⟨S, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨f z, hbij.1 hz, iso_combComponent_image hbij hcomm hz⟩
  have hnc_comp : G.numberOfComponents = H.numberOfComponents := by
    unfold Hypermap.numberOfComponents
    rw [hcomp_img]
    exact (image_injOn_of_subset hbij fun S hS => by
      obtain ⟨z, hz, rfl⟩ := hS; exact H.combComponent_subset_darts hz).ncard_image
  have hcard_d : G.darts.card = H.darts.card := by
    have h1 : (↑G.darts : Set β).ncard = (↑H.darts : Set α).ncard := by
      rw [← hbij.image_eq]; exact hbij.2.1.ncard_image
    simpa [Set.ncard_coe_finset] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hempty
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hr.darts_ne_empty
    have hfx : f x ∈ G.darts := hbij.1 hx
    rw [hempty] at hfx; simp at hfx
  · unfold Hypermap.Planar Hypermap.numberOfNodes Hypermap.numberOfEdges Hypermap.numberOfFaces
      Hypermap.nodeSet Hypermap.edgeSet Hypermap.faceSet
    rw [iso_ncard_orbits H.nodeMap_permutes hbij hn,
      iso_ncard_orbits H.edgeMap_permutes hbij he,
      iso_ncard_orbits H.faceMap_permutes hbij hf, hcard_d, hnc_comp]
    exact hr.planar
  · refine Equiv.Perm.ext fun y => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hy : y ∈ G.darts
    · obtain ⟨x, hx, rfl⟩ := hbij.2.2 hy
      rw [he x hx, he _ (H.edgeMap_permutes.apply_mem hx)]
      have hsq := congrArg (fun p : Equiv.Perm α => p x) hr.plain
      simpa [Equiv.Perm.mul_apply] using congrArg f hsq
    · rw [G.edgeMap_permutes y hy, G.edgeMap_permutes y hy]
  · unfold Hypermap.Connected; rw [hnc_comp]; exact hr.connected
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.2.2 hy
    have hni := iso_orbit_image H.nodeMap_permutes hn hx
    have hfi := iso_orbit_image H.faceMap_permutes hf hx
    change orbitMap G.nodeMap (f x) ∩ orbitMap G.faceMap (f x) = {f x}
    rw [hni, hfi]
    ext w; constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      have hab : a = b := hbij.2.1 (H.node_subset_darts hx ha) (H.face_subset_darts hx hb) hba.symm
      subst hab
      have hax : a ∈ H.node x ∩ H.face x := ⟨ha, hb⟩
      rw [hr.simple x hx] at hax
      rw [Set.mem_singleton_iff.mp hax]; rfl
    · intro hw; rw [Set.mem_singleton_iff.mp hw]
      exact ⟨⟨x, H.mem_node_self x, rfl⟩, ⟨x, H.mem_face_self x, rfl⟩⟩
  · intro u v hu hvu hevu
    obtain ⟨a, ha, rfl⟩ := hbij.2.2 hu
    have hv : v ∈ G.darts := G.node_subset_darts hu hvu
    obtain ⟨b, hb, rfl⟩ := hbij.2.2 hv
    have hba : b ∈ H.node a := by
      have hni := iso_orbit_image H.nodeMap_permutes hn ha
      rw [show G.node (f a) = f '' H.node a from hni] at hvu
      obtain ⟨c, hc, hcb⟩ := hvu
      exact (hbij.2.1 (H.node_subset_darts ha hc) hb hcb) ▸ hc
    have heb : H.edgeMap b ∈ H.node (H.edgeMap a) := by
      rw [he b hb, he a ha] at hevu
      have hni := iso_orbit_image H.nodeMap_permutes hn (H.edgeMap_permutes.apply_mem ha)
      rw [show G.node (f (H.edgeMap a)) = f '' H.node (H.edgeMap a) from hni] at hevu
      obtain ⟨c, hc, hcb⟩ := hevu
      exact (hbij.2.1 (H.node_subset_darts (H.edgeMap_permutes.apply_mem ha) hc)
        (H.edgeMap_permutes.apply_mem hb) hcb) ▸ hc
    rw [hr.noDoubleJoins a b ha hba heb]
  · intro y hy hfix
    obtain ⟨x, hx, rfl⟩ := hbij.2.2 hy
    rw [he x hx] at hfix
    exact hr.edgeNondegenerate x hx (hbij.2.1 (H.edgeMap_permutes.apply_mem hx) hx hfix)
  · intro y hy hfix
    obtain ⟨x, hx, rfl⟩ := hbij.2.2 hy
    rw [hn x hx] at hfix
    exact hr.nodeNondegenerate x hx (hbij.2.1 (H.nodeMap_permutes.apply_mem hx) hx hfix)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.2.2 hy
    have hfi : G.face (f x) = f '' H.face x := iso_orbit_image H.faceMap_permutes hf hx
    rw [hfi, (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image]
    exact hr.three_le_ncard_face hx

end IsoTransport

/-! ## §5 Master Export: `isRestricted_to_staticFgraph` -/

/-- **Stage M3.1 Master Theorem (`isRestricted_to_staticFgraph`)**:
Every restricted hypermap `H` is isomorphic to `hypermapOfListStatic L hL` for a
concrete `L : fgraph ℕ` satisfying `GoodList L`, `AllUniq L`, `GoodListNodesStatic L hL`,
and `StaticIsRestricted (hypermapOfListStatic L hL)`, with **ZERO** imports of
`PlaneGraphs`, `TameSpine`, `Reduction*`, `Jcajydu*`, `TameList*`, `Hypermap.Part02`,
`FaceDivision*`, `InvariantsA/B/C`, or `GoodGraphV4`. -/
theorem isRestricted_to_staticFgraph {α : Type*} [DecidableEq α]
    (H : Hypermap α) (hr : StaticIsRestricted H) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      AllUniq L ∧ GoodListNodesStatic L hL ∧
      H.Iso (hypermapOfListStatic L hL) ∧
      StaticIsRestricted (hypermapOfListStatic L hL) := by
  obtain ⟨L0, hL0, huniq0, hgn0, hiso0⟩ := RXOKSKC H hr
  have hfin : (rxElementsOfList L0).Finite :=
    Set.Finite.ofFinset L0.flatten.dedup.toFinset (fun _ => List.mem_toFinset.trans Iff.rfl)
  obtain ⟨φ, hinj⟩ := injNumExists hfin
  have hinj' : ∀ u ∈ L0.flatten, ∀ v ∈ L0.flatten, φ u = φ v → u = v :=
    fun u hu v hv => hinj (List.mem_dedup.mpr hu) (List.mem_dedup.mpr hv)
  obtain ⟨hLn, huniqN, hgnN, hiso1⟩ := rxMapTransport hinj' hL0 huniq0 hgn0
  have hiso : H.Iso (hypermapOfListStatic (L0.map (List.map φ)) hLn) := hiso0.trans hiso1
  exact ⟨L0.map (List.map φ), hLn, huniqN, hgnN, hiso,
    iso_preserves_staticIsRestricted hiso hr⟩

end Kepler.Text.Tame.Static
