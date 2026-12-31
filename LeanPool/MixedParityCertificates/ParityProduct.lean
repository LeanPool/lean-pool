/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParitySubsets
public import LeanPool.MixedParityCertificates.ParitySplitMinimum

/-!
# Products of disjoint classes of identities

Each row concatenates the selected sublists in key order. Within a
class the identities follow the order of the source. Filtering a row
recovers every component, including an empty component. This gives a
unique row for each represented unordered set of identities.
-/

@[expose] public section
namespace ParityProduct

open ParitySubsets

variable {K E : Type} {keys : List K} {source row other : List E}
    {test : K → E → Bool} {need : K → Nat} {pick : K → List E}

/-- Products use one factor per key, including factors equal to zero. -/
def product (factor : K → Nat) : List K → Nat
  | [] => 1
  | i :: ks => factor i * product factor ks

/-- The empty product has exactly one row, the empty list. -/
def table (source : List E) (test : K → E → Bool) (need : K → Nat) :
    List K → List (List E)
  | [] => [[]]
  | i :: ks => (choices (source.filter (test i)) (need i)).flatMap
      (fun ys => (table source test need ks).map (fun zs => ys ++ zs))

/-- No two distinct listed keys accept the same entry. -/
def Separated (test : K → E → Bool) (keys : List K) : Prop :=
  ∀ i, i ∈ keys → ∀ j, j ∈ keys → ∀ e, test i e = true → test j e = true → i = j

/-- Each listed key selects a sublist of its accepted source entries of the required size. -/
def Selected (source : List E) (test : K → E → Bool) (need : K → Nat)
    (keys : List K) (pick : K → List E) : Prop :=
  ∀ i, i ∈ keys → pick i ∈ choices (source.filter (test i)) (need i)

theorem table_length (source : List E) (test : K → E → Bool) (need : K → Nat)
    (keys : List K) :
    (table source test need keys).length =
      product (fun i => binom (source.filter (test i)).length (need i)) keys := by
  induction keys with
  | nil => rfl
  | cons i ks ih =>
    rw [table, blocks_length (source.filter (test i)) (need i)
      (table source test need ks) (fun ys zs => ys ++ zs), ih, product]

private theorem split_at_length {a b c d : List E} (size : a.length = c.length)
    (eq : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, eq⟩
    | cons => simp at size
  | cons e es ih =>
    cases c with
    | nil => simp at size
    | cons u us =>
      rw [List.length_cons, List.length_cons] at size
      rw [List.cons_append, List.cons_append] at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      obtain ⟨left, right⟩ := ih (c := us) (by omega) tail
      exact ⟨by rw [head, left], right⟩

/-- Fixed component lengths suffice for distinct ordered rows. Class
separation will also ensure distinctness as sets. -/
theorem table_nodup (nd : source.Nodup) (test : K → E → Bool)
    (need : K → Nat) (keys : List K) : (table source test need keys).Nodup := by
  induction keys with
  | nil => simp [table]
  | cons i ks ih =>
    rw [table]
    have unique : (source.filter (test i)).Nodup := List.filter_sublist.nodup nd
    apply blocks_nodup unique (need i) ih (fun ys zs => ys ++ zs)
    intro ys hy u _ zs hz v _ eq
    exact split_at_length ((sound hy).2.trans (sound hz).2.symm) eq

private theorem flat_eq {p q : K → List E} (eq : ∀ i, i ∈ keys → p i = q i) :
    keys.flatMap p = keys.flatMap q := by
  induction keys with
  | nil => rfl
  | cons i ks ih =>
    have tail := ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons, List.flatMap_cons, eq i (by simp), tail]

/-- Any family of local choices produces a row. -/
theorem Selected.member (valid : Selected source test need keys pick) :
    keys.flatMap pick ∈ table source test need keys := by
  induction keys with
  | nil => exact List.mem_singleton.mpr rfl
  | cons i ks ih =>
    have tail : Selected source test need ks pick :=
      fun j hj => valid j (List.mem_cons_of_mem _ hj)
    rw [List.flatMap_cons, table]
    exact List.mem_flatMap.mpr ⟨pick i, valid i (by simp),
      List.mem_map.mpr ⟨ks.flatMap pick, ih tail, rfl⟩⟩

/-- Each row comes from a family indexed by the original keys. -/
theorem mem_table (nk : keys.Nodup) :
    row ∈ table source test need keys ↔
      ∃ pick : K → List E, Selected source test need keys pick ∧ keys.flatMap pick = row := by
  classical
  constructor
  · intro h
    induction keys generalizing row with
    | nil =>
      rw [table, List.mem_singleton] at h
      exact ⟨fun _ => [], by simp [Selected], h.symm⟩
    | cons i ks ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nk
      rw [table] at h
      obtain ⟨ys, hy, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hm
      obtain ⟨p, ok, eq⟩ := ih tail hz
      let pick (j : K) := if j = i then ys else p j
      have first : pick i = ys := by simp [pick]
      have rest (j : K) (hj : j ∈ ks) : pick j = p j := by
        have ne : j ≠ i := fun h => fresh (h ▸ hj)
        simp [pick, ne]
      refine ⟨pick, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with same | old
        · subst j
          rw [first]
          exact hy
        · rw [rest j old]
          exact ok j old
      · rw [List.flatMap_cons, first, flat_eq rest, eq]
  · rintro ⟨pick, ok, rfl⟩
    exact ok.member

/-! ## Filtering a concatenated row -/

theorem Selected.hit (valid : Selected source test need keys pick)
    (i : K) (hi : i ∈ keys) (e : E) (he : e ∈ pick i) :
    e ∈ source ∧ test i e = true :=
  List.mem_filter.mp ((sound (valid i hi)).1.subset he)

private theorem filter_none {p : E → Bool} {xs : List E}
    (miss : ∀ e, e ∈ xs → p e = true → False) : xs.filter p = [] := by
  have absent (e : E) (he : e ∈ xs.filter p) : False :=
    miss e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2
  cases eq : xs.filter p with
  | nil => rfl
  | cons e es => exact False.elim (absent e (by rw [eq]; simp))

theorem Selected.recover (valid : Selected source test need keys pick)
    (nk : keys.Nodup) (sep : Separated test keys) (i : K) (hi : i ∈ keys) :
    (keys.flatMap pick).filter (test i) = pick i := by
  induction keys with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons j ks ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nk
    have rest : Selected source test need ks pick :=
      fun k hk => valid k (List.mem_cons_of_mem _ hk)
    have splitRest : Separated test ks := fun a ha b hb =>
      sep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.mp hi with first | old
    · subst i
      have yes : (pick j).filter (test j) = pick j :=
        List.filter_eq_self.mpr (fun e he => (valid.hit j (by simp) e he).2)
      have no : (ks.flatMap pick).filter (test j) = [] := by
        apply filter_none
        intro e he hit
        obtain ⟨k, hk, held⟩ := List.mem_flatMap.mp he
        have same := sep j (by simp) k (List.mem_cons_of_mem _ hk) e hit
          (rest.hit k hk e held).2
        exact fresh (same.symm ▸ hk)
      rw [yes, no, List.append_nil]
    · have no : (pick j).filter (test i) = [] := by
        apply filter_none
        intro e he hit
        have same := sep i (List.mem_cons_of_mem _ old) j (by simp) e hit
          (valid.hit j (by simp) e he).2
        exact fresh (same ▸ old)
      rw [no, List.nil_append]
      exact ih rest tail splitRest old

/-- Filtering is an inverse on a concrete product row. No additional
choice of the component family is needed to compute this inverse. -/
theorem reconstruct (nk : keys.Nodup) (sep : Separated test keys)
    (h : row ∈ table source test need keys) :
    Selected source test need keys (fun i => row.filter (test i)) ∧
      keys.flatMap (fun i => row.filter (test i)) = row := by
  obtain ⟨p, ok, rfl⟩ := (mem_table nk).mp h
  constructor
  · intro i hi
    change (keys.flatMap p).filter (test i) ∈ choices (source.filter (test i)) (need i)
    rw [ok.recover nk sep i hi]
    exact ok i hi
  · exact flat_eq (fun i hi => ok.recover nk sep i hi)

theorem Selected.nodup (valid : Selected source test need keys pick)
    (nd : source.Nodup) (nk : keys.Nodup) (sep : Separated test keys) :
    (keys.flatMap pick).Nodup := by
  induction keys with
  | nil => exact List.nodup_nil
  | cons i ks ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nk
    have rest : Selected source test need ks pick :=
      fun k hk => valid k (List.mem_cons_of_mem _ hk)
    have splitRest : Separated test ks := fun a ha b hb =>
      sep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have ni : (pick i).Nodup := row_nodup (List.filter_sublist.nodup nd) (valid i (by simp))
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨ni, ih rest tail splitRest, ?_⟩
    intro e he u hu eq
    subst u
    obtain ⟨j, hj, held⟩ := List.mem_flatMap.mp hu
    have same := sep i (by simp) j (List.mem_cons_of_mem _ hj) e
      (valid.hit i (by simp) e he).2 (rest.hit j hj e held).2
    exact fresh (same.symm ▸ hj)

/-! ## Completeness and uniqueness for unordered identity sets -/

/-- A row of distinct source entries covered by the listed keys and meeting each quota. -/
structure Admissible (source : List E) (test : K → E → Bool) (need : K → Nat)
    (keys : List K) (row : List E) : Prop where
  /-- No entry occurs twice in the row. -/
  unique : row.Nodup
  /-- Every entry in the row occurs in the source list. -/
  inside : row ⊆ source
  /-- Each entry in the row is accepted by at least one listed key. -/
  covered : ∀ e, e ∈ row → ∃ i, i ∈ keys ∧ test i e = true
  /-- Each listed key accepts exactly its required number of entries in the row. -/
  counts : ∀ i, i ∈ keys → (row.filter (test i)).length = need i

theorem row_admissible (nd : source.Nodup) (nk : keys.Nodup)
    (sep : Separated test keys) (h : row ∈ table source test need keys) :
    Admissible source test need keys row := by
  obtain ⟨pick, ok, rfl⟩ := (mem_table nk).mp h
  refine ⟨ok.nodup nd nk sep, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, mem⟩ := List.mem_flatMap.mp he
    exact (ok.hit i hi e mem).1
  · intro e he
    obtain ⟨i, hi, mem⟩ := List.mem_flatMap.mp he
    exact ⟨i, hi, (ok.hit i hi e mem).2⟩
  · intro i hi
    rw [ok.recover nk sep i hi]
    exact (sound (ok i hi)).2

/-- Equal membership on all identities forces equality of ordered
rows, because each recovered class is already in reference order. -/
theorem row_ext (nd : source.Nodup) (nk : keys.Nodup) (sep : Separated test keys)
    (left : row ∈ table source test need keys) (right : other ∈ table source test need keys)
    (same : ∀ e, e ∈ row ↔ e ∈ other) : row = other := by
  obtain ⟨p, hp, rfl⟩ := (mem_table nk).mp left
  obtain ⟨q, hq, rfl⟩ := (mem_table nk).mp right
  apply flat_eq
  intro i hi
  have filtered (e : E) :
      e ∈ (keys.flatMap p).filter (test i) ↔ e ∈ (keys.flatMap q).filter (test i) := by
    rw [List.mem_filter, List.mem_filter, same e]
  apply choices_ext (List.filter_sublist.nodup nd) (hp i hi) (hq i hi)
  intro e
  have h := filtered e
  rw [hp.recover nk sep i hi, hq.recover nk sep i hi] at h
  exact h

/-- A solution listed in arbitrary order has a representative in the
product table. Each component uses the order of the original source. -/
theorem Admissible.represent (h : Admissible source test need keys row)
    (nd : source.Nodup) :
    ∃ ys, ys ∈ table source test need keys ∧ ∀ e, e ∈ ys ↔ e ∈ row := by
  have localRow (i : K) : ∃ ys : List E, i ∈ keys →
      ys ∈ choices (source.filter (test i)) (need i) ∧
        ∀ e, e ∈ ys ↔ e ∈ row.filter (test i) := by
    by_cases hi : i ∈ keys
    · have sub : row.filter (test i) ⊆ source.filter (test i) := by
        intro e he
        obtain ⟨inside, hit⟩ := List.mem_filter.mp he
        exact List.mem_filter.mpr ⟨h.inside inside, hit⟩
      obtain ⟨ys, hy, mem, _⟩ := representative (List.filter_sublist.nodup nd)
        (List.filter_sublist.nodup h.unique) sub (h.counts i hi)
      exact ⟨ys, fun _ => ⟨hy, mem⟩⟩
    · exact ⟨[], fun hit => False.elim (hi hit)⟩
  let pick (i : K) := Classical.choose (localRow i)
  have valid : Selected source test need keys pick :=
    fun i hi => (Classical.choose_spec (localRow i) hi).1
  have mem (i : K) (hi : i ∈ keys) (e : E) :
      e ∈ pick i ↔ e ∈ row.filter (test i) :=
    (Classical.choose_spec (localRow i) hi).2 e
  refine ⟨keys.flatMap pick, valid.member, ?_⟩
  intro e
  constructor
  · intro he
    obtain ⟨i, hi, held⟩ := List.mem_flatMap.mp he
    exact (List.mem_filter.mp ((mem i hi e).mp held)).1
  · intro he
    obtain ⟨i, hi, hit⟩ := h.covered e he
    exact List.mem_flatMap.mpr ⟨i, hi, (mem i hi e).mpr (List.mem_filter.mpr ⟨he, hit⟩)⟩

theorem Admissible.transfer (h : Admissible source test need keys row)
    (no : other.Nodup) (same : ∀ e, e ∈ row ↔ e ∈ other) :
    Admissible source test need keys other := by
  refine ⟨no, ?_, fun e he => h.covered e ((same e).mpr he), ?_⟩
  · intro e he
    exact h.inside ((same e).mpr he)
  · intro i hi
    have mem (e : E) : e ∈ row.filter (test i) ↔ e ∈ other.filter (test i) := by
      rw [List.mem_filter, List.mem_filter, same e]
    have fwd : row.filter (test i) ⊆ other.filter (test i) := by
      intro e he
      exact (mem e).mp he
    have rev : other.filter (test i) ⊆ row.filter (test i) := by
      intro e he
      exact (mem e).mpr he
    have nr : (row.filter (test i)).Nodup := List.filter_sublist.nodup h.unique
    have ns : (other.filter (test i)).Nodup := List.filter_sublist.nodup no
    exact (Nat.le_antisymm (ns.length_le_of_subset rev)
      (nr.length_le_of_subset fwd)).trans (h.counts i hi)

/-- The right side requires uniqueness among table rows representing
the same unordered set. A repeated identity in an external listing
must be removed before treating that list as a solution. -/
theorem admissible_iff (nd : source.Nodup) (nk : keys.Nodup) (sep : Separated test keys) :
    Admissible source test need keys row ↔
      row.Nodup ∧ ∃ ys, ys ∈ table source test need keys ∧
        (∀ e, e ∈ ys ↔ e ∈ row) ∧
        ∀ zs, zs ∈ table source test need keys → (∀ e, e ∈ zs ↔ e ∈ row) → zs = ys := by
  constructor
  · intro h
    obtain ⟨ys, hy, mem⟩ := h.represent nd
    refine ⟨h.unique, ys, hy, mem, ?_⟩
    intro zs hz same
    exact row_ext nd nk sep hz hy (fun e => (same e).trans (mem e).symm)
  · rintro ⟨no, ys, hy, mem, _⟩
    exact (row_admissible nd nk sep hy).transfer no mem

/-! ## Minimum certificates on a complete split support -/

namespace Split

open ParityForcing ParityQuota ParitySplitMinimum

variable {V : Type} {num : V → Nat} {src dst : E → V} {r d f : Nat}
    {es out : List E} {c : Copy} {e : E}

/-- This test is definitionally the test in ParityQuota.kept. -/
def accepts (num : V → Nat) (src dst : E → V) (c : Copy) (e : E) : Bool :=
  decide ((num (src e) = c.lo ∧ num (dst e) = c.hi) ∨
    (num (src e) = c.hi ∧ num (dst e) = c.lo))

theorem accepts_iff :
    accepts num src dst c e = true ↔ Hit num src dst e c.lo c.hi := by
  simp [accepts, Hit]

/-- The quota for the pair of endpoints specified by c. -/
def demand (num : V → Nat) (src dst : E → V) (es : List E)
    (d f : Nat) (c : Copy) : Nat :=
  quota num src dst es d f c.lo c.hi

/-- One representative per unordered set of identities. The order
is by support key first and source order within each key. -/
def rows (num : V → Nat) (src dst : E → V) (es : List E)
    (r d f : Nat) : List (List E) :=
  table es (accepts num src dst) (demand num src dst es d f) (identities r 1 d)

/-- The product of binomial choice counts over the split support keys. -/
def count (num : V → Nat) (src dst : E → V) (es : List E) (r d f : Nat) : Nat :=
  product (fun c : Copy => binom (kept num src dst es c.lo c.hi).length
    (min (kept num src dst es c.lo c.hi).length (f+3-d))) (identities r 1 d)

theorem rows_length (num : V → Nat) (src dst : E → V) (es : List E) (r d f : Nat) :
    (rows num src dst es r d f).length = count num src dst es r d f :=
  table_length es (accepts num src dst) (demand num src dst es d f) (identities r 1 d)

theorem rows_nodup (nd : es.Nodup) (num : V → Nat) (src dst : E → V) (r d f : Nat) :
    (rows num src dst es r d f).Nodup :=
  table_nodup nd (accepts num src dst) (demand num src dst es d f) (identities r 1 d)

theorem separated (num : V → Nat) (src dst : E → V) (r d : Nat) :
    Separated (accepts num src dst) (identities r 1 d) := by
  intro c hc z hz e first second
  have ends (i : Copy) (hit : accepts num src dst i e = true) :
      Ends i (num (src e)) (num (dst e)) := by
    rcases accepts_iff.mp hit with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b.symm, a.symm⟩
  have goodC := mem_identities.mp hc
  have goodZ := mem_identities.mp hz
  have tc := goodC.2.2.2
  have tz := goodZ.2.2.2
  exact copy_unique goodC goodZ (ends c first) (ends z second) (by omega)

/-- Cover by the tagged support keys is precisely the exclusion of
loops on the given graph. Every key used here has tag zero. -/
theorem admissible_exact (A : Expansion num src dst r d 1) (full : ∀ e, e ∈ es) :
    Admissible es (accepts num src dst) (demand num src dst es d f)
      (identities r 1 d) out ↔ Exact num src dst es r d f out := by
  constructor
  · intro h
    refine ⟨h.unique, ?_, ?_⟩
    · intro e he loop
      obtain ⟨c, hc, hit⟩ := h.covered e he
      have lt := (mem_identities.mp hc).2.1
      have ends := accepts_iff.mp hit
      unfold Hit at ends
      rw [loop] at ends
      omega
    · intro a b pair
      have mem : (⟨a,b,0⟩ : Copy) ∈ identities r 1 d :=
        mem_identities.mpr ⟨pair.1, pair.2.1, pair.2.2, Nat.zero_lt_succ 0⟩
      exact h.counts _ mem
  · intro h
    refine ⟨h.1, ?_, ?_, ?_⟩
    · intro e _
      exact full e
    · intro e he
      have ne := h.2.1 e he
      have diff : num (src e) ≠ num (dst e) := fun eq => ne (A.inj _ _ eq)
      have pair := ParitySplit.sorted_pair A ne (A.support e diff)
      let c : Copy := ⟨min (num (src e)) (num (dst e)), max (num (src e)) (num (dst e)), 0⟩
      have mem : c ∈ identities r 1 d :=
        mem_identities.mpr ⟨pair.1, pair.2.1, pair.2.2, Nat.zero_lt_succ 0⟩
      refine ⟨c, mem, accepts_iff.mpr ?_⟩
      exact (ParitySplit.sorted_hit (e := e) (x := src e) (y := dst e) A).mpr
        (Or.inl ⟨rfl, rfl⟩)
    · intro c hc
      have p := mem_identities.mp hc
      exact h.2.2 c.lo c.hi ⟨p.1, p.2.1, p.2.2.1⟩

theorem row_minimum (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (nd : es.Nodup) (full : ∀ e, e ∈ es) (h : out ∈ rows num src dst es r d f) :
    Minimum src dst f out := by
  apply (ParitySplitMinimum.minimum_iff A outside legal nd full).mpr
  apply (admissible_exact A full).mp
  exact row_admissible (need := demand num src dst es d f)
    nd (identities_nodup r 1 d) (separated num src dst r d) h

theorem rows_ext {ys zs : List E} (nd : es.Nodup)
    (left : ys ∈ rows num src dst es r d f) (right : zs ∈ rows num src dst es r d f)
    (same : ∀ e, e ∈ ys ↔ e ∈ zs) : ys = zs :=
  row_ext (need := demand num src dst es d f) nd (identities_nodup r 1 d)
    (separated num src dst r d) left right same

theorem recover_kept (h : out ∈ rows num src dst es r d f) :
    (identities r 1 d).flatMap (fun i => kept num src dst out i.lo i.hi) = out :=
  (reconstruct (need := demand num src dst es d f) (source := es)
    (identities_nodup r 1 d) (separated num src dst r d) h).2

theorem minimum_iff_row (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2) (nd : es.Nodup) (full : ∀ e, e ∈ es) :
    Minimum src dst f out ↔
      out.Nodup ∧ ∃ ys, ys ∈ rows num src dst es r d f ∧
        (∀ e, e ∈ ys ↔ e ∈ out) ∧
        ∀ zs, zs ∈ rows num src dst es r d f → (∀ e, e ∈ zs ↔ e ∈ out) → zs = ys := by
  rw [ParitySplitMinimum.minimum_iff A outside legal nd full,
    ← admissible_exact A full]
  exact admissible_iff nd (identities_nodup r 1 d) (separated num src dst r d)

/-- The product is the number of different minimum identity sets.
Each set has one representative edge list. This formulation requires
neither a quotient type nor a finite-type instance. -/
theorem count_minima (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2) (nd : es.Nodup) (full : ∀ e, e ∈ es) :
    ∃ rs : List (List E), rs.Nodup ∧ rs.length = count num src dst es r d f ∧
      (∀ ys, ys ∈ rs → Minimum src dst f ys) ∧
      (∀ ys, ys ∈ rs → ∀ zs, zs ∈ rs → (∀ e, e ∈ ys ↔ e ∈ zs) → ys = zs) ∧
      ∀ out, Minimum src dst f out → ∃ ys, ys ∈ rs ∧ ∀ e, e ∈ ys ↔ e ∈ out := by
  refine ⟨rows num src dst es r d f, rows_nodup nd num src dst r d f,
    rows_length num src dst es r d f, ?_, ?_, ?_⟩
  · intro ys hy
    exact row_minimum A outside legal nd full hy
  · intro ys hy zs hz same
    exact rows_ext nd hy hz same
  · intro out h
    obtain ⟨_, ys, hy, mem, _⟩ := (minimum_iff_row A outside legal nd full).mp h
    exact ⟨ys, hy, mem⟩

/-- The same enumeration directly as predicates on the identity type.
The predicate has no memory of the order used to list its elements. -/
theorem unordered_count (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2) (nd : es.Nodup) (full : ∀ e, e ∈ es) :
    ∃ sets : List (E → Prop), sets.Nodup ∧ sets.length = count num src dst es r d f ∧
      ∀ P, P ∈ sets ↔ ∃ ys, Minimum src dst f ys ∧ ∀ e, P e ↔ e ∈ ys := by
  obtain ⟨rs, nr, size, minimal, unique, completeRows⟩ :=
    count_minima A outside legal nd full
  let asSet (ys : List E) (e : E) : Prop := e ∈ ys
  have distinct (ls : List (List E)) (nl : ls.Nodup) (sub : ls ⊆ rs) :
      (ls.map asSet).Nodup := by
    induction ls with
    | nil => exact List.nodup_nil
    | cons ys ls ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nl
      have old : ls ⊆ rs := by
        intro zs hz
        exact sub (List.mem_cons_of_mem _ hz)
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih tail old⟩
      intro hit
      obtain ⟨zs, hz, eq⟩ := List.mem_map.mp hit
      have same : zs = ys := by
        apply unique zs (old hz) ys (sub (by simp))
        intro e
        change asSet zs e ↔ asSet ys e
        rw [eq]
      exact fresh (same ▸ hz)
  refine ⟨rs.map asSet, distinct rs nr (by intro ys hy; exact hy),
    by rw [List.length_map, size], ?_⟩
  intro P
  constructor
  · intro h
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨ys, minimal ys hy, fun _ => Iff.rfl⟩
  · rintro ⟨ys, h, mem⟩
    obtain ⟨zs, hz, same⟩ := completeRows ys h
    refine List.mem_map.mpr ⟨zs, hz, ?_⟩
    funext e
    exact propext ((same e).trans (mem e).symm)

end Split

end ParityProduct
end
