/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityExactSplit

/-!
# Minimum certificates for complete split graphs with unequal multiplicities

The selected list is an order-preserving sublist of the candidate.
Each unordered support pair contributes its own truncated multiplicity.
Summing over one key per pair gives the minimum number of identities.
-/

@[expose] public section
namespace ParitySplitMinimum

open ParityForcing ParityRaw ParityQuota ParityExactSplit

variable {V E : Type} {num : V → Nat} {src dst : E → V}
  {r d f k a b i j : Nat} {e : E} {es out xs ys : List E}

/-- The number of entries in the pair's bundle capped at the required threshold. -/
def quota (num : V → Nat) (src dst : E → V) (es : List E)
    (d f a b : Nat) : Nat :=
  min (kept num src dst es a b).length (f+3-d)

/-- A repetition-free loopless selection using exactly the quota for every support pair. -/
def Exact (num : V → Nat) (src dst : E → V) (es : List E)
    (r d f : Nat) (out : List E) : Prop :=
  out.Nodup ∧ (∀ e, e ∈ out → src e ≠ dst e) ∧
    ∀ a b, Pair r d a b →
      (kept num src dst out a b).length = quota num src dst es d f a b

/-- The sum runs over one key per sorted nonloop support pair. -/
def value (num : V → Nat) (src dst : E → V) (es : List E)
    (r d f : Nat) : Nat :=
  ((identities r 1 d).map (fun c => quota num src dst es d f c.lo c.hi)).sum

/-! ## Subsequence extraction -/

private theorem distinct_sublist (out : List E) :
    ∃ ys : List E, ys.Sublist out ∧ ys.Nodup ∧ ∀ e, e ∈ ys ↔ e ∈ out := by
  induction out with
  | nil => exact ⟨[], .slnil, List.nodup_nil, fun _ => Iff.rfl⟩
  | cons e tail ih =>
    obtain ⟨ys, sub, nd, mem⟩ := ih
    by_cases seen : e ∈ ys
    · refine ⟨ys, sub.cons e, nd, ?_⟩
      intro u
      rw [List.mem_cons]
      refine ⟨fun h => Or.inr ((mem u).mp h), ?_⟩
      rintro (eq | h)
      · exact eq.symm ▸ seen
      · exact (mem u).mpr h
    · refine ⟨e :: ys, sub.cons_cons e, List.nodup_cons.mpr ⟨seen, nd⟩, ?_⟩
      intro u
      rw [List.mem_cons, List.mem_cons, mem u]

private theorem kept_yes (hit : Hit num src dst e a b) (xs : List E) :
    kept num src dst (e :: xs) a b = e :: kept num src dst xs a b := by
  unfold kept
  rw [List.filter_cons]
  split
  · rfl
  · rename_i h
    unfold Hit at hit
    exact False.elim (h (decide_eq_true hit))

private theorem kept_no (miss : ¬ Hit num src dst e a b) (xs : List E) :
    kept num src dst (e :: xs) a b = kept num src dst xs a b := by
  unfold kept
  rw [List.filter_cons]
  split
  · rename_i h
    unfold Hit at miss
    exact False.elim (miss (of_decide_eq_true h))
  · rfl

private theorem same_pair (one : Pair r d i j) (two : Pair r d a b)
    (left : Hit num src dst e i j) (right : Hit num src dst e a b) :
    i = a ∧ j = b := by
  have ij := one.2.1
  have ab := two.2.1
  unfold Hit at left right
  omega

/-- Scan the list from the right. A new edge is selected exactly when
its support pair has not yet met its prescribed quota. -/
theorem trim (num : V → Nat) (src dst : E → V) (r d : Nat)
    (need : Nat → Nat → Nat) (xs : List E) :
    ∃ ys : List E, ys.Sublist xs ∧ (∀ e, e ∈ ys → src e ≠ dst e) ∧
      ∀ a b, Pair r d a b →
        (kept num src dst ys a b).length =
          min (kept num src dst xs a b).length (need a b) := by
  induction xs with
  | nil =>
    refine ⟨[], .slnil, by simp, ?_⟩
    intro a b _
    change 0 = min 0 (need a b)
    omega
  | cons e tail ih =>
    obtain ⟨ys, sub, clean, count⟩ := ih
    by_cases useful : ∃ i j, Pair r d i j ∧ Hit num src dst e i j ∧
        (kept num src dst ys i j).length < need i j
    · obtain ⟨i, j, pair, hit, short⟩ := useful
      refine ⟨e :: ys, sub.cons_cons e, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with eq | old
        · subst u
          intro loop
          have lt := pair.2.1
          unfold Hit at hit
          rw [loop] at hit
          omega
        · exact clean u old
      · intro a b valid
        by_cases matchesPair : Hit num src dst e a b
        · obtain ⟨first, second⟩ := same_pair pair valid hit matchesPair
          subst i
          subst j
          rw [kept_yes matchesPair, kept_yes matchesPair, List.length_cons, List.length_cons]
          have h := count a b valid
          omega
        · rw [kept_no matchesPair, kept_no matchesPair]
          exact count a b valid
    · refine ⟨ys, sub.cons e, clean, ?_⟩
      intro a b valid
      by_cases hit : Hit num src dst e a b
      · have full : ¬ (kept num src dst ys a b).length < need a b :=
          fun short => useful ⟨a, b, valid, hit, short⟩
        rw [kept_yes hit, List.length_cons]
        have h := count a b valid
        omega
      · rw [kept_no hit]
        exact count a b valid

/-- The starting list may repeat identities and contain loops. -/
theorem extract (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) (good : Good src dst f out) :
    ∃ ys : List E, ys.Sublist out ∧ Exact num src dst es r d f ys := by
  obtain ⟨xs, sub, nd, mem⟩ := distinct_sublist out
  have eq : (fun e => e ∈ xs) = (fun e => e ∈ out) := funext fun e => propext (mem e)
  have cert : Good src dst f xs := by
    unfold Good
    rw [eq]
    exact good
  have enough := (good_iff_packets A outside legal unique full nd).mp cert
  obtain ⟨ys, inside, clean, counts⟩ :=
    trim num src dst r d (quota num src dst es d f) xs
  refine ⟨ys, inside.trans sub, inside.nodup nd, clean, ?_⟩
  intro a b pair
  rw [counts a b pair]
  exact Nat.min_eq_right (enough a b pair)

/-! ## Accounting for the disjoint support pairs -/

private theorem key_unique {c z : Copy}
    (hc : splitGraph r d 1 c) (hz : splitGraph r d 1 z)
    (one : Hit num src dst e c.lo c.hi) (two : Hit num src dst e z.lo z.hi) :
    c = z := by
  have ends (p : Copy) (h : Hit num src dst e p.lo p.hi) :
      Ends p (num (src e)) (num (dst e)) := by
    rcases h with ⟨l, h⟩ | ⟨l, h⟩
    · exact Or.inl ⟨l.symm, h.symm⟩
    · exact Or.inr ⟨h.symm, l.symm⟩
  have tc := hc.2.2.2
  have tz := hz.2.2.2
  exact copy_unique hc hz (ends c one) (ends z two) (by omega)

private theorem collect {cs : List Copy} (num : V → Nat) (src dst : E → V)
    (nd : out.Nodup) (distinct : cs.Nodup)
    (valid : ∀ c, c ∈ cs → splitGraph r d 1 c) :
    ∃ zs : List E, zs.Nodup ∧
      zs.length = (cs.map (fun c => (kept num src dst out c.lo c.hi).length)).sum ∧
      ∀ e, e ∈ zs ↔ e ∈ out ∧ ∃ c : Copy, c ∈ cs ∧ Hit num src dst e c.lo c.hi := by
  induction cs with
  | nil => exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have hc := valid c (by simp)
    have old (z : Copy) (hz : z ∈ cs) := valid z (List.mem_cons_of_mem _ hz)
    obtain ⟨ys, ny, len, mem⟩ := ih rest old
    let packet := kept num src dst out c.lo c.hi
    refine ⟨packet ++ ys, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨kept_nodup nd, ny, ?_⟩
      intro e he u hu eq
      subst u
      obtain ⟨_, z, hz, hit⟩ := (mem e).mp hu
      have same := key_unique hc (old z hz) (mem_kept.mp he).2 hit
      exact fresh (same.symm ▸ hz)
    · rw [List.length_append, len, List.map_cons, List.sum_cons]
    · intro e
      rw [List.mem_append, mem e]
      constructor
      · rintro (h | ⟨h, z, hz, hit⟩)
        · obtain ⟨here, hit⟩ := mem_kept.mp h
          exact ⟨here, c, by simp, hit⟩
        · exact ⟨h, z, List.mem_cons_of_mem _ hz, hit⟩
      · rintro ⟨here, z, hz, hit⟩
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          exact Or.inl (mem_kept.mpr ⟨here, hit⟩)
        · exact Or.inr ⟨here, z, tail, hit⟩

private theorem sum_mono {p q : Copy → Nat} {cs : List Copy}
    (le : ∀ c, c ∈ cs → p c ≤ q c) : (cs.map p).sum ≤ (cs.map q).sum := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have tail := ih (fun z hz => le z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le c (by simp)) tail

private theorem key_pair {c : Copy} (mem : c ∈ identities r 1 d) :
    Pair r d c.lo c.hi := by
  have h := mem_identities.mp mem
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private def total (num : V → Nat) (src dst : E → V) (r d : Nat) (out : List E) :=
  ((identities r 1 d).map (fun c => (kept num src dst out c.lo c.hi).length)).sum

private theorem account (A : Expansion num src dst r d 1) (nd : out.Nodup) :
    total num src dst r d out ≤ out.length ∧
      ((∀ e, e ∈ out → src e ≠ dst e) → out.length ≤ total num src dst r d out) := by
  have valid (c : Copy) (hc : c ∈ identities r 1 d) : splitGraph r d 1 c :=
    mem_identities.mp hc
  obtain ⟨zs, nz, len, mem⟩ := collect num src dst nd (identities_nodup r 1 d) valid
  change zs.length = total num src dst r d out at len
  rw [← len]
  constructor
  · have sub : zs ⊆ out := by
      intro e he
      exact ((mem e).mp he).1
    exact nz.length_le_of_subset sub
  · intro clean
    have sub : out ⊆ zs := by
      intro e he
      have ne := clean e he
      have diff : num (src e) ≠ num (dst e) := fun eq => ne (A.inj _ _ eq)
      have pair := ParitySplit.sorted_pair A ne (A.support e diff)
      let c : Copy := ⟨min (num (src e)) (num (dst e)), max (num (src e)) (num (dst e)), 0⟩
      have present : c ∈ identities r 1 d :=
        mem_identities.mpr ⟨pair.1, pair.2.1, pair.2.2, Nat.zero_lt_succ 0⟩
      have hit : Hit num src dst e c.lo c.hi :=
        (ParitySplit.sorted_hit (e := e) (x := src e) (y := dst e) A).mpr
          (Or.inl ⟨rfl, rfl⟩)
      exact (mem e).mpr ⟨he, c, present, hit⟩
    exact nd.length_le_of_subset sub

theorem lower (A : Expansion num src dst r d 1) (unique : es.Nodup)
    (nd : out.Nodup) (good : Good src dst f out) :
    value num src dst es r d f ≤ out.length := by
  refine Nat.le_trans ?_ (account A nd).1
  unfold value total
  apply sum_mono
  intro c hc
  exact packets_of_good A unique good c.lo c.hi (key_pair hc)

theorem Exact.good (h : Exact num src dst es r d f out)
    (A : Expansion num src dst r d 1) (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Good src dst f out := by
  apply (good_iff_packets A outside legal unique full h.1).mpr
  intro a b pair
  exact Nat.le_of_eq (h.2.2 a b pair).symm

theorem Exact.length (h : Exact num src dst es r d f out)
    (A : Expansion num src dst r d 1) :
    out.length = value num src dst es r d f := by
  have bounds := account A h.1
  apply Nat.le_antisymm
  · refine Nat.le_trans (bounds.2 h.2.1) ?_
    unfold total value
    apply sum_mono
    intro c hc
    exact Nat.le_of_eq (h.2.2 c.lo c.hi (key_pair hc))
  · refine Nat.le_trans ?_ bounds.1
    unfold value total
    apply sum_mono
    intro c hc
    exact Nat.le_of_eq (h.2.2 c.lo c.hi (key_pair hc)).symm

/-! ## Sharp threshold, classification and containment -/

theorem Exact.minimum (h : Exact num src dst es r d f out)
    (A : Expansion num src dst r d 1) (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Minimum src dst f out := by
  refine ⟨h.1, h.good A outside legal unique full, ?_⟩
  intro k fits
  obtain ⟨ys, nd, cert, small⟩ := fits
  rw [h.length A]
  exact Nat.le_trans (lower A unique nd cert) small

private theorem sublist_eq (sub : xs.Sublist ys) (bound : ys.length ≤ xs.length) :
    xs = ys := by
  induction sub with
  | slnil => rfl
  | cons _ tail _ =>
    have le := tail.length_le
    rw [List.length_cons] at bound
    omega
  | cons_cons e _ ih =>
    rw [List.length_cons, List.length_cons] at bound
    exact congrArg (List.cons e) (ih (by omega))

/-- A feasible list may repeat identities. Its extracted list preserves
the original order and attains the global minimum among all certificates. -/
theorem contains_minimum (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) (good : Good src dst f out) :
    ∃ ys : List E, ys.Sublist out ∧ Exact num src dst es r d f ys ∧
      Minimum src dst f ys ∧ ys.length = value num src dst es r d f := by
  obtain ⟨ys, sub, h⟩ := extract A outside legal unique full good
  exact ⟨ys, sub, h, h.minimum A outside legal unique full, h.length A⟩

/-- Global minimum cardinality is equivalent to exact quotas and
the absence of loops and repeated identities. -/
theorem minimum_iff (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Minimum src dst f out ↔ Exact num src dst es r d f out := by
  refine ⟨?_, fun h => h.minimum A outside legal unique full⟩
  intro h
  obtain ⟨ys, sub, exactCounts, small, _⟩ :=
    contains_minimum A outside legal unique full h.2.1
  have le := h.2.2 ys.length ⟨ys, small.1, small.2.1, Nat.le_refl _⟩
  exact sublist_eq sub le ▸ exactCounts

/-- In particular the length test for an arbitrary candidate must be
accompanied by feasibility. Distinctness then follows automatically. -/
theorem exact_iff_good_length (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Exact num src dst es r d f out ↔
      Good src dst f out ∧ out.length = value num src dst es r d f := by
  refine ⟨fun h => ⟨h.good A outside legal unique full, h.length A⟩, ?_⟩
  rintro ⟨good, len⟩
  obtain ⟨ys, sub, h, _, size⟩ := contains_minimum A outside legal unique full good
  have le : out.length ≤ ys.length := Nat.le_of_eq (len.trans size.symm)
  exact sublist_eq sub le ▸ h

/-- No proper sublist is feasible exactly when a feasible list is
globally minimum. This also excludes repeated entries. -/
theorem minimum_iff_irredundant (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Minimum src dst f out ↔ Good src dst f out ∧
      ∀ ys : List E, ys.Sublist out → Good src dst f ys → ys = out := by
  constructor
  · intro h
    refine ⟨h.2.1, ?_⟩
    intro ys sub good
    exact sublist_eq sub (h.2.2 ys.length ⟨ys, sub.nodup h.1, good, Nat.le_refl _⟩)
  · rintro ⟨good, rigid⟩
    obtain ⟨ys, sub, _, h, _⟩ := contains_minimum A outside legal unique full good
    exact rigid ys sub h.2.1 ▸ h

/-- A size budget works on this particular graph exactly at or above
the sum of the pairwise truncated multiplicities. -/
theorem fits_iff (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Fits src dst f k ↔ value num src dst es r d f ≤ k := by
  constructor
  · rintro ⟨out, nd, cert, size⟩
    exact Nat.le_trans (lower A unique nd cert) size
  · intro bound
    have good : Good src dst f es := by
      apply (good_iff_packets A outside legal unique full unique).mpr
      intro a b _
      omega
    obtain ⟨ys, _, _, h, len⟩ := contains_minimum A outside legal unique full good
    exact ⟨ys, h.1, h.2.1, Nat.le_trans (Nat.le_of_eq len) bound⟩

/-- The candidate and the extracted list may differ in order only
through deleting entries. No feasibility assumption is made on the
candidate in the reverse direction. -/
theorem contains_iff (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) :
    Good src dst f out ↔ ∃ ys : List E, ys.Sublist out ∧ Exact num src dst es r d f ys := by
  refine ⟨extract A outside legal unique full, ?_⟩
  rintro ⟨ys, sub, h⟩
  apply (good_iff_reserve A outside legal).mpr
  have cert := h.good A outside legal unique full
  have reserve := (good_iff_reserve A outside legal).mp cert
  intro x y ne
  rcases reserve x y ne with all | ⟨zs, nd, size, keep⟩
  · exact Or.inl (fun e hit => sub.subset (all e hit))
  · refine Or.inr ⟨zs, nd, size, ?_⟩
    intro e he
    obtain ⟨mem, hit⟩ := keep e he
    exact ⟨sub.subset mem, hit⟩

end ParitySplitMinimum
end
