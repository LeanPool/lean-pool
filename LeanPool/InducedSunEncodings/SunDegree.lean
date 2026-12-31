/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunCycle
public import LeanPool.InducedSunEncodings.SunCut

/-!
# Degrees and cuts of the selected cycle

The selected objects are labels occurring in the cyclic enumeration.
Other labels between two visited vertices need not be selected. All
degree statements concern this selection, with no induced-cycle premise.
Local tables can use arbitrary names for their selected labels.
-/

@[expose] public section
namespace SunDegree
open SunCycle

universe u v w

variable {A : Type u} {B : Type v} {R : Type w} {k : Nat}
  {inc : A → B → Prop} {conf : A → A → Prop}
  {x : Fin k → B} {e : Fin k → A}

theorem step_agrees (i : Fin k) : SunCut.step i = step i := rfl

theorem step_injective (i j : Fin k) (he : step i = step j) : i = j := by
  have hi := step_cases i
  have hj := step_cases j
  have hv := congrArg Fin.val he
  apply Fin.ext
  omega

theorem admissible (hc : AtMostTwo inc) (h : Compatible inc conf x e) :
    SunCut.Admissible conf e :=
  ⟨labels_injective hc h, h.avoids⟩

/-- The label a occurs at some position of the cyclic sequence e. -/
def Used (e : Fin k → A) (a : A) : Prop := ∃ i, e i = a

/-- The label a occurs in e and is incident to the base vertex b. -/
def SelectedAt (inc : A → B → Prop) (e : Fin k → A) (b : B) (a : A) : Prop :=
  Used e a ∧ inc a b

/-- Exact endpoints in the ambient graph, including unvisited vertices. -/
theorem endpoints (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (i : Fin k) (b : B) : inc (e i) b ↔ b = x i ∨ b = x (step i) := by
  obtain ⟨_, _, _, _, hne⟩ := around h.size i
  have hxy : x i ≠ x (step i) := fun he => hne (h.vertices i (step i) he)
  obtain ⟨hl, hr⟩ := h.ends i
  constructor
  · exact hc (e i) (x i) (x (step i)) b hl hr hxy
  · rintro (rfl | rfl)
    · exact hl
    · exact hr

theorem selected_off (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    {b : B} (off : ¬ ∃ i, x i = b) : ∀ a, ¬ SelectedAt inc e b a := by
  rintro a ⟨⟨i, rfl⟩, hi⟩
  rcases (endpoints hc h i b).mp hi with he | he
  · exact off ⟨i, he.symm⟩
  · exact off ⟨step i, he.symm⟩

/-- At a visited vertex the only selected labels are the entering and
leaving ones. The predecessor argument includes the last-to-first edge. -/
theorem selected_on (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (j : Fin k) :
    ∃ p : Fin k, step p = j ∧ e p ≠ e j ∧
      ∀ a, SelectedAt inc e (x j) a ↔ a = e p ∨ a = e j := by
  obtain ⟨p, hp, hne, _, _⟩ := around h.size j
  refine ⟨p, hp, fun he => hne (labels_injective hc h p j he), ?_⟩
  intro a
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    rcases (exact_inc hc h i j).mp hi with he | he
    · exact Or.inr (congrArg e he.symm)
    · exact Or.inl (congrArg e (step_injective i p (he.symm.trans hp.symm)))
  · rintro (rfl | rfl)
    · have hi := (h.ends p).2
      rw [hp] at hi
      exact ⟨⟨p, rfl⟩, hi⟩
    · exact ⟨⟨j, rfl⟩, (h.ends j).1⟩

/-- Cardinality-free selected degree interface for an arbitrary base point. -/
theorem selectedStar (hc : AtMostTwo inc) (h : Compatible inc conf x e) (b : B) :
    (∀ a, ¬ SelectedAt inc e b a) ∨
      ∃ a d, a ≠ d ∧ ∀ r, SelectedAt inc e b r ↔ r = a ∨ r = d := by
  by_cases hit : ∃ i, x i = b
  · obtain ⟨j, rfl⟩ := hit
    obtain ⟨p, _, hne, hall⟩ := selected_on hc h j
    exact Or.inr ⟨e p, e j, hne, hall⟩
  · exact Or.inl (selected_off hc h hit)

private theorem empty_length {L : List A} (h : ∀ a, a ∉ L) : L.length = 0 := by
  cases L with
  | nil => rfl
  | cons a L => exact False.elim (h a (by simp))

private theorem singleton_length {L : List A} {a : A} (nd : L.Nodup)
    (mem : ∀ r, r ∈ L ↔ r = a) : L.length = 1 := by
  cases L with
  | nil => exact False.elim (List.not_mem_nil ((mem a).mpr rfl))
  | cons b L =>
    have he : b = a := (mem b).mp (by simp)
    have hz : L.length = 0 := by
      apply empty_length
      intro r hr
      have hrb : r = b := ((mem r).mp (List.mem_cons.mpr (Or.inr hr))).trans he.symm
      exact (List.nodup_cons.mp nd).1 (hrb ▸ hr)
    rw [List.length_cons, hz]

private theorem pair_tail {a d : A} {L : List A} (ne : a ≠ d)
    (nd : (a :: L).Nodup) (mem : ∀ r, r ∈ a :: L ↔ r = a ∨ r = d) :
    (a :: L).length = 2 := by
  obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
  have single : ∀ r, r ∈ L ↔ r = d := by
    intro r
    constructor
    · intro hr
      rcases (mem r).mp (List.mem_cons.mpr (Or.inr hr)) with he | he
      · exact False.elim (absent (he ▸ hr))
      · exact he
    · intro he
      rcases List.mem_cons.mp ((mem r).mpr (Or.inr he)) with ha | ht
      · exact False.elim (ne (ha.symm.trans he))
      · exact ht
  rw [List.length_cons, singleton_length tail single]

theorem pair_length {L : List A} {a d : A} (nd : L.Nodup) (ne : a ≠ d)
    (mem : ∀ r, r ∈ L ↔ r = a ∨ r = d) : L.length = 2 := by
  cases L with
  | nil => exact False.elim (List.not_mem_nil ((mem a).mpr (Or.inl rfl)))
  | cons r L =>
    rcases (mem r).mp (by simp) with he | he
    · subst r
      exact pair_tail ne nd mem
    · subst r
      exact pair_tail (Ne.symm ne) nd (fun s => (mem s).trans or_comm)

/-- The numeric degree result works for any faithful enumeration of the
selected star. There is no need to enumerate all labels in the graph. -/
theorem degree_of_list (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (b : B) {L : List A} (nd : L.Nodup)
    (mem : ∀ r, r ∈ L ↔ SelectedAt inc e b r) : L.length = 0 ∨ L.length = 2 := by
  rcases selectedStar hc h b with none | ⟨a, d, ne, both⟩
  · exact Or.inl (empty_length (fun r hr => none r ((mem r).mp hr)))
  · exact Or.inr (pair_length nd ne (fun r => (mem r).trans (both r)))

/-- Injectivity is required only on the list of actual local entries. -/
private theorem map_nodup_on (f : R → A) {L : List R} (nd : L.Nodup)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      have eq := inj b (List.mem_cons.mpr (Or.inr hb)) a (by simp) he
      exact absent (eq ▸ hb)
    · exact ih tail (fun b hb d hd => inj b (List.mem_cons.mpr (Or.inr hb))
        d (List.mem_cons.mpr (Or.inr hd)))

/-- Filter the actual cyclic list of labels, not all edges on its vertices. -/
noncomputable def selectedList (inc : A → B → Prop) (e : Fin k → A) (b : B) :
    List A := by
  classical
  exact ((List.finRange k).map e).filter (fun a => decide (inc a b))

/-- The number of positions of e whose labels are incident to b, counting repeated occurrences. -/
noncomputable def degree (inc : A → B → Prop) (e : Fin k → A) (b : B) : Nat :=
  (selectedList inc e b).length

theorem selectedList_mem (inc : A → B → Prop) (e : Fin k → A) (b : B) (a : A) :
    a ∈ selectedList inc e b ↔ SelectedAt inc e b a := by
  classical
  simp [selectedList, SelectedAt, Used, List.mem_finRange]

theorem selectedList_nodup (hc : AtMostTwo inc) (h : Compatible inc conf x e) (b : B) :
    (selectedList inc e b).Nodup := by
  unfold selectedList
  exact List.filter_sublist.nodup (map_nodup_on e (List.nodup_finRange k)
    (fun i _ j _ => labels_injective hc h i j))

theorem degree_zero_or_two (hc : AtMostTwo inc) (h : Compatible inc conf x e) (b : B) :
    degree inc e b = 0 ∨ degree inc e b = 2 :=
  degree_of_list hc h b (selectedList_nodup hc h b) (selectedList_mem inc e b)

theorem degree_on (hc : AtMostTwo inc) (h : Compatible inc conf x e) (j : Fin k) :
    degree inc e (x j) = 2 := by
  obtain ⟨p, _, ne, both⟩ := selected_on hc h j
  exact pair_length (selectedList_nodup hc h (x j)) ne
    (fun a => (selectedList_mem inc e (x j) a).trans (both a))

theorem degree_off (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    {b : B} (off : ¬ ∃ i, x i = b) : degree inc e b = 0 :=
  empty_length (L := selectedList inc e b)
    (fun a ha => selected_off hc h off a ((selectedList_mem inc e b a).mp ha))

/-- A local table may filter its own incident-edge list and count that
list directly. Completeness is needed only at the vertex being counted.
The last premise specifies which global cycle supplies the selection. -/
theorem pullback_degree (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (b : B) (L : List R) (f : R → A) (pick : R → Bool)
    (nd : L.Nodup) (inj : ∀ r ∈ L, ∀ s ∈ L, f r = f s → r = s)
    (star : ∀ a, inc a b ↔ ∃ r ∈ L, f r = a)
    (selection : ∀ r ∈ L, pick r = true ↔ Used e (f r)) :
    (L.filter pick).length = 0 ∨ (L.filter pick).length = 2 := by
  have nonrep : ((L.filter pick).map f).Nodup := by
    apply map_nodup_on f (List.filter_sublist.nodup nd)
    intro r hr s hs
    exact inj r (List.mem_filter.mp hr).1 s (List.mem_filter.mp hs).1
  have mem : ∀ a, a ∈ (L.filter pick).map f ↔ SelectedAt inc e b a := by
    intro a
    constructor
    · intro ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hl, hp⟩ := List.mem_filter.mp hr
      exact ⟨(selection r hl).mp hp, (star (f r)).mpr ⟨r, hl, rfl⟩⟩
    · rintro ⟨ha, hi⟩
      obtain ⟨r, hl, rfl⟩ := (star a).mp hi
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hl, (selection r hl).mpr ha⟩, rfl⟩
  simpa only [List.length_map] using degree_of_list hc h b nonrep mem

/-- A label belongs to the boundary if its endpoints are on different sides. -/
def Boundary (inc : A → B → Prop) (side : B → Bool) (a : A) : Prop :=
  ∃ u v, inc a u ∧ inc a v ∧ side u ≠ side v

/-- The Boolean side of the cut containing the base vertex at position i. -/
def mark (side : B → Bool) (x : Fin k → B) (i : Fin k) : Bool := side (x i)

theorem cross_iff (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (side : B → Bool) (i : Fin k) :
    SunCut.Cross (mark side x) i ↔ Boundary inc side (e i) := by
  change (side (x i) ≠ side (x (step i))) ↔ _
  constructor
  · intro hi
    exact ⟨x i, x (step i), (h.ends i).1, (h.ends i).2, hi⟩
  · rintro ⟨s, t, hs, ht, hne⟩
    rcases (endpoints hc h i s).mp hs with rfl | rfl <;>
      rcases (endpoints hc h i t).mp ht with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hne
    · exact Ne.symm hne
    · exact False.elim (hne rfl)

/-- This version applies inside a piece whose half can have further
exits in the ambient graph. Only crossings internal to the piece matter. -/
theorem boundary_inside (h : Compatible inc conf x e) {a d : A}
    (whole half : B → Bool) (pair : conf a d)
    (inside : SunCut.Inside (mark whole x))
    (ports : ∀ r s t, inc r s → inc r t → whole s = true → whole t = true →
      half s ≠ half t → r = a ∨ r = d) :
    SunCut.PairedBoundary conf e (mark half x) := by
  refine ⟨a, d, pair, ?_⟩
  intro i hi
  exact ports (e i) (x i) (x (step i)) (h.ends i).1 (h.ends i).2
    (inside i) (inside (step i)) hi

/-- Forward closure on a finite cyclic order propagates across the wrap. -/
theorem cyclic_closure (P : Fin k → Prop) (closed : ∀ j, P j → P (step j))
    (i : Fin k) (hi : P i) : ∀ j, P j := by
  have advance (s : Fin k) (hs : P s) :
      ∀ n : Nat, ∀ t : Fin k, t.val = s.val + n → P t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have he : t = s := Fin.ext (by omega)
      rw [he]
      exact hs
    | succ n ih =>
      intro t ht
      let r : Fin k := ⟨s.val + n, by omega⟩
      have hr : r.val = s.val + n := rfl
      have he : step r = t := by
        have hcase := step_cases r
        apply Fin.ext
        omega
      rw [← he]
      exact closed r (ih r hr)
  have pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin k := ⟨k - 1, by omega⟩
  let first : Fin k := ⟨0, pos⟩
  have hl : last.val = k - 1 := rfl
  have hf : first.val = 0 := rfl
  have atLast := advance i hi (k - 1 - i.val) last (by omega)
  have wrap : step last = first := by
    have hcase := step_cases last
    apply Fin.ext
    omega
  have atFirst : P first := by
    rw [← wrap]
    exact closed last atLast
  intro j
  exact advance first atFirst j.val j (by omega)

private theorem bool_return {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Each exit in a cyclic word has a return, with the two marks reversed. -/
theorem reverse_crossing {m : Fin k → Bool} (i : Fin k) (hi : SunCut.Cross m i) :
    ∃ j, SunCut.Cross m j ∧ m j = m (step i) ∧ m (step j) = m i := by
  apply Classical.byContradiction
  intro no
  have closed (j : Fin k) (hj : m j = m (step i)) : m (step j) = m (step i) := by
    by_cases same : m j = m (step j)
    · exact same.symm.trans hj
    have diff : m (step i) ≠ m (step j) := fun he => same (hj.trans he)
    exact False.elim (no ⟨j, same, hj, bool_return hi diff⟩)
  exact hi (cyclic_closure (fun j => m j = m (step i)) closed (step i) rfl i)

/-- A two-edge cut in the selected context. No conflict is required
between its two labels. The context may already exclude other edges. -/
def TwoPorts (e : Fin k → A) (m : Fin k → Bool) (a d : A) : Prop :=
  ∀ i, SunCut.Cross m i ↔ e i = a ∨ e i = d

variable {a d : A} {m : Fin k → Bool}

theorem opposite_port (ok : SunCut.Admissible conf e) (ports : TwoPorts e m a d)
    (i : Fin k) (hi : e i = a) :
    ∃ j, e j = d ∧ m j = m (step i) ∧ m (step j) = m i := by
  have here := (ports i).mpr (Or.inl hi)
  obtain ⟨j, hj, hin, hout⟩ := reverse_crossing i here
  rcases (ports j).mp hj with ha | hd
  · have he := ok.once i j (hi.trans ha.symm)
    exact False.elim (here ((congrArg m he).trans hin))
  · exact ⟨j, hd, hin, hout⟩

theorem crossingTogether (ok : SunCut.Admissible conf e) (ports : TwoPorts e m a d) :
    Used e a ↔ Used e d := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, _, _⟩ := opposite_port ok ports i hi
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    have rev : TwoPorts e m d a := fun i => (ports i).trans or_comm
    obtain ⟨i, hi, _, _⟩ := opposite_port ok rev j hj
    exact ⟨i, hi⟩

theorem two_ports_of_boundary (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (side : B → Bool) (cut : ∀ r, Boundary inc side r ↔ r = a ∨ r = d) :
    TwoPorts e (mark side x) a d :=
  fun i => (cross_iff hc h side i).trans (cut (e i))

/-- On a graph cut with exactly the two indicated boundary labels, the
cycle uses both or neither. If traversed, one enters and the other leaves. -/
theorem two_edge_cut (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (side : B → Bool) (cut : ∀ r, Boundary inc side r ↔ r = a ∨ r = d) :
    (Used e a ↔ Used e d) ∧
      ∀ i, e i = a → ∃ j, e j = d ∧ side (x j) = side (x (step i)) ∧
        side (x (step j)) = side (x i) := by
  have ports := two_ports_of_boundary hc h side cut
  have ok := admissible hc h
  exact ⟨crossingTogether ok ports, opposite_port ok ports⟩

/-- A paired two-edge cut closes both ports. The derivation uses the
cut-parity result independently of the direction-of-crossing proof. -/
theorem paired_absent (ok : SunCut.Admissible conf e) (ports : TwoPorts e m a d)
    (pair : conf a d) : ¬ Used e a ∧ ¬ Used e d := by
  have boundary : SunCut.PairedBoundary conf e m :=
    ⟨a, d, pair, fun i hi => (ports i).mp hi⟩
  have same := SunCut.paired_constant ok boundary
  constructor
  · rintro ⟨i, hi⟩
    exact ((ports i).mpr (Or.inl hi)) (same i (SunCut.step i))
  · rintro ⟨i, hi⟩
    exact ((ports i).mpr (Or.inr hi)) (same i (SunCut.step i))

end SunDegree
