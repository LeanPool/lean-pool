/-
Copyright (c) 2026 Multipass AI, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Nelson
-/

module

public import LeanPool.Gdd28.Defs

/-!
# Pure-kernel verifier for `4-GDD`s of type `2^t 8^s` with `v ≤ 256`

Certifies raw lists of strictly increasing 4-tuples `(a, b, c, d)` against the
canonical partition of `Fin (2 * t + 8 * s)` into `t` groups of size `2`
followed by `s` groups of size `8`, using a fixed-depth binary trie of depth `8`
(256 leaves) storing one `Nat` adjacency bitmask per lower endpoint `x`.
Each block `(a, b, c, d)` updates three leaves (`a`, `b`, `c`) while checking
disjointness via bitwise `&&&` and merging via bitwise `|||`. Uses only Lean
core reduction (no `native_decide`, no external imports, no custom axioms).

Adapted from `Gdd25/Verifier.lean` of
https://github.com/cbnnexus/gdd-block-size-four-2-5-lean (commit
d3eb35a8188d9ef9e0a3f3164da164e3dc739d16, MIT) by replacing the group size `5`
with `8` and the trie depth `7` with `8`.
-/

@[expose] public section

namespace Gdd28

/-! ### Canonical group map and algebraic fiber-size proof -/

/-- The group index of a vertex in the partition into pairs followed by groups of eight. -/
def groupNat (t x : Nat) : Nat :=
  if x < 2 * t then x / 2 else t + (x - 2 * t) / 8

theorem groupNat_lt (t s x : Nat) (hx : x < 2 * t + 8 * s) :
    groupNat t x < t + s := by
  unfold groupNat
  split <;> omega

/-- The canonical partition, with vertices and group indices bounded by their sizes. -/
def canonicalGroup (t s : Nat) (x : Fin (2 * t + 8 * s)) : Fin (t + s) :=
  ⟨groupNat t x.val, groupNat_lt t s x.val x.isLt⟩

private theorem filter_range_add (a b : Nat) (p : Nat → Bool) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length +
      ((List.range b).filter (fun y => p (a + y))).length := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append, ih]
    simp only [List.filter]
    cases p (a + b) <;> simp <;> omega

private theorem filter_congr_range {n : Nat} {p q : Nat → Bool}
    (h : ∀ x, x < n → p x = q x) :
    (List.range n).filter p = (List.range n).filter q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append]
    rw [ih (fun x hx => h x (by omega))]
    simp only [List.filter, h n (by omega)]

private theorem filter_div2_range (t g : Nat) :
    ((List.range (2 * t)).filter (fun x => x / 2 == g)).length =
      if g < t then 2 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h1, filter_range_add (2 * t) 2, ih]
    have hr2 : List.range 2 = [0, 1] := rfl
    rw [hr2]
    have hd0 : (2 * t + 0) / 2 = t := by omega
    have hd1 : (2 * t + 1) / 2 = t := by omega
    simp only [List.filter, hd0, hd1]
    by_cases hlt : g < t
    · have hne : (t == g) = false := by simp; omega
      have hlt' : g < t + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : g = t
      · subst heq
        have hlt' : g < g + 1 := by omega
        simp [hlt, hlt']
      · have hne : (t == g) = false := by simp; omega
        have hlt' : ¬ (g < t + 1) := by omega
        simp [hlt, hlt', hne]

private theorem filter_div8_range (s k : Nat) :
    ((List.range (8 * s)).filter (fun y => y / 8 == k)).length =
      if k < s then 8 else 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 8 * (s + 1) = 8 * s + 8 := by omega
    rw [h1, filter_range_add (8 * s) 8, ih]
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr8]
    have hd0 : (8 * s + 0) / 8 = s := by omega
    have hd1 : (8 * s + 1) / 8 = s := by omega
    have hd2 : (8 * s + 2) / 8 = s := by omega
    have hd3 : (8 * s + 3) / 8 = s := by omega
    have hd4 : (8 * s + 4) / 8 = s := by omega
    have hd5 : (8 * s + 5) / 8 = s := by omega
    have hd6 : (8 * s + 6) / 8 = s := by omega
    have hd7 : (8 * s + 7) / 8 = s := by omega
    simp only [List.filter, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    by_cases hlt : k < s
    · have hne : (s == k) = false := by simp; omega
      have hlt' : k < s + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : k = s
      · subst heq
        have hlt' : k < k + 1 := by omega
        simp [hlt, hlt']
      · have hne : (s == k) = false := by simp; omega
        have hlt' : ¬ (k < s + 1) := by omega
        simp [hlt, hlt', hne]

private theorem filter_finRange_length (n : Nat) (p : Nat → Bool) :
    ((List.finRange n).filter (fun x => p x.val)).length =
      ((List.range n).filter p).length := by
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [← hmap, List.filter_map, List.length_map]
  rfl

theorem canonicalGroup_fiber_length (t s : Nat) (g : Fin (t + s)) :
    ((List.finRange (2 * t + 8 * s)).filter (fun x => canonicalGroup t s x == g)).length =
      if g.val < t then 2 else 8 := by
  have hpred : (fun x : Fin (2 * t + 8 * s) => canonicalGroup t s x == g) =
      (fun x : Fin (2 * t + 8 * s) => groupNat t x.val == g.val) := by
    funext x
    cases h : (groupNat t x.val == g.val) with
    | true =>
      have heq : groupNat t x.val = g.val := by simpa using h
      have hfeq : canonicalGroup t s x = g := Fin.ext heq
      simp [hfeq]
    | false =>
      have hne : groupNat t x.val ≠ g.val := by simpa using h
      have hfne : canonicalGroup t s x ≠ g := fun hfeq => hne (congrArg Fin.val hfeq)
      simp [hfne]
  rw [hpred, filter_finRange_length (2 * t + 8 * s) (fun x => groupNat t x == g.val), filter_range_add (2 * t) (8 * s)]
  have hleft : (List.range (2 * t)).filter (fun x => groupNat t x == g.val) =
      (List.range (2 * t)).filter (fun x => x / 2 == g.val) := by
    apply filter_congr_range
    intro x hx
    simp [groupNat, hx]
  have hright : (List.range (8 * s)).filter (fun y => groupNat t (2 * t + y) == g.val) =
      (List.range (8 * s)).filter (fun y => t + y / 8 == g.val) := by
    apply filter_congr_range
    intro y _
    have hnot : ¬ (2 * t + y < 2 * t) := by omega
    have hsub : 2 * t + y - 2 * t = y := by omega
    simp [groupNat, hnot, hsub]
  rw [hleft, hright, filter_div2_range]
  by_cases hgt : g.val < t
  · have hzero : (List.range (8 * s)).filter (fun y => t + y / 8 == g.val) =
        (List.range (8 * s)).filter (fun _ => false) := by
      apply filter_congr_range
      intro y _
      simp; omega
    rw [hzero]
    simp [hgt]
  · have hsub : (List.range (8 * s)).filter (fun y => t + y / 8 == g.val) =
        (List.range (8 * s)).filter (fun y => y / 8 == g.val - t) := by
      apply filter_congr_range
      intro y _
      cases h1 : (t + y / 8 == g.val) <;> cases h2 : (y / 8 == g.val - t) <;> simp_all <;> omega
    rw [hsub, filter_div8_range]
    have hg_lt := g.isLt
    have hgs : g.val - t < s := by omega
    simp [hgt, hgs]

/-! ### Fixed-depth binary trie of `Nat` adjacency bitmasks (depth 8, 256 leaves) -/

/-- Binary trie with a natural-number adjacency mask at each leaf. -/
inductive NTree where
  | leaf : Nat → NTree
  | node : NTree → NTree → NTree

/-- A full trie of the given depth recording an empty set of pairs. -/
def NTree.allZero : Nat → NTree
  | 0 => .leaf 0
  | d + 1 =>
    let sub := NTree.allZero d
    .node sub sub

/-- Read the mask at a leaf, following the bits of its vertex index. -/
def NTree.get : Nat → NTree → Nat → Nat
  | 0, .leaf m, _ => m
  | d + 1, .node l r, i =>
    if i % 2 == 0 then NTree.get d l (i / 2) else NTree.get d r (i / 2)
  | _, _, _ => 0

theorem NTree.get_allZero (d i : Nat) :
    NTree.get d (NTree.allZero d) i = 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [NTree.allZero, NTree.get]
    split <;> exact ih (i / 2)

/-- Insert previously unseen partners at a leaf, or fail if any bit is already set. -/
def NTree.addFresh : Nat → NTree → Nat → Nat → Option NTree
  | 0, .leaf old, _, mask =>
    if (old &&& mask) == 0 then some (.leaf (old ||| mask)) else none
  | d + 1, .node l r, i, mask =>
    if i % 2 == 0 then
      match NTree.addFresh d l (i / 2) mask with
      | some l' => some (.node l' r)
      | none => none
    else
      match NTree.addFresh d r (i / 2) mask with
      | some r' => some (.node l r')
      | none => none
  | _, _, _, _ => none

theorem NTree.get_addFresh : ∀ {d : Nat} {t t' : NTree} {i mask : Nat},
    NTree.addFresh d t i mask = some t' → i < 2 ^ d →
    (NTree.get d t i &&& mask) = 0 ∧
    NTree.get d t' i = (NTree.get d t i ||| mask) ∧
    ∀ j, j < 2 ^ d → j ≠ i → NTree.get d t' j = NTree.get d t j
  | 0, .leaf old, t', i, mask, hadd, hi => by
    simp only [NTree.addFresh] at hadd
    by_cases hdisj : (old &&& mask) = 0
    · have hbeq : ((old &&& mask) == 0) = true := by simp [hdisj]
      simp only [hbeq, ↓reduceIte, Option.some.injEq] at hadd
      subst hadd
      refine ⟨hdisj, rfl, fun j hj hne => ?_⟩
      omega
    · have hbeq : ((old &&& mask) == 0) = false := by simp [hdisj]
      simp [hbeq] at hadd
  | 0, .node _ _, _, _, _, hadd, _ => by
    simp [NTree.addFresh] at hadd
  | d + 1, .leaf _, _, _, _, hadd, _ => by
    simp [NTree.addFresh] at hadd
  | d + 1, .node l r, t', i, mask, hadd, hi => by
    simp only [NTree.addFresh] at hadd
    have hi2 : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    by_cases hpar : i % 2 = 0
    · have hbeq : (i % 2 == 0) = true := by simp [hpar]
      simp only [hbeq, ↓reduceIte] at hadd
      cases hl : NTree.addFresh d l (i / 2) mask with
      | none => simp [hl] at hadd
      | some l' =>
        simp only [hl, Option.some.injEq] at hadd
        subst hadd
        obtain ⟨hdisj, hor, hother⟩ := NTree.get_addFresh hl hi2
        refine ⟨?_, ?_, ?_⟩
        · simp only [NTree.get, hbeq, ↓reduceIte]; exact hdisj
        · simp only [NTree.get, hbeq, ↓reduceIte]; exact hor
        · intro j hj hne
          simp only [NTree.get]
          by_cases hjpar : j % 2 = 0
          · have hjbeq : (j % 2 == 0) = true := by simp [hjpar]
            simp only [hjbeq, ↓reduceIte]
            have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
            exact hother (j / 2) hj2 (by omega)
          · have hjbeq : (j % 2 == 0) = false := by simp [hjpar]
            simp only [hjbeq, Bool.false_eq_true, ↓reduceIte]
    · have hbeq : (i % 2 == 0) = false := by simp [hpar]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hadd
      cases hr : NTree.addFresh d r (i / 2) mask with
      | none => simp [hr] at hadd
      | some r' =>
        simp only [hr, Option.some.injEq] at hadd
        subst hadd
        obtain ⟨hdisj, hor, hother⟩ := NTree.get_addFresh hr hi2
        refine ⟨?_, ?_, ?_⟩
        · simp only [NTree.get, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hdisj
        · simp only [NTree.get, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hor
        · intro j hj hne
          simp only [NTree.get]
          by_cases hjpar : j % 2 = 0
          · have hjbeq : (j % 2 == 0) = true := by simp [hjpar]
            simp only [hjbeq, ↓reduceIte]
          · have hjbeq : (j % 2 == 0) = false := by simp [hjpar]
            simp only [hjbeq, Bool.false_eq_true, ↓reduceIte]
            have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
            exact hother (j / 2) hj2 (by omega)

/-- Compare every leaf of the trie against its expected mask. -/
def NTree.matchesFn : Nat → NTree → (Nat → Nat) → Nat → Nat → Bool
  | 0, .leaf m, f, base, _ => m == f base
  | d + 1, .node l r, f, base, step =>
    NTree.matchesFn d l f base (2 * step) &&
    NTree.matchesFn d r f (base + step) (2 * step)
  | _, _, _, _, _ => false

theorem NTree.get_of_matchesFn : ∀ {d : Nat} {tr : NTree} {f : Nat → Nat} {base step i : Nat},
    NTree.matchesFn d tr f base step = true → i < 2 ^ d →
    NTree.get d tr i = f (base + step * i)
  | 0, .leaf m, f, base, step, i, hm, hi => by
    have : i = 0 := by omega
    subst this
    simp only [NTree.matchesFn, beq_iff_eq] at hm
    simp [NTree.get, hm]
  | 0, .node _ _, _, _, _, _, hm, _ => by simp [NTree.matchesFn] at hm
  | d + 1, .leaf _, _, _, _, _, hm, _ => by simp [NTree.matchesFn] at hm
  | d + 1, .node l r, f, base, step, i, hm, hi => by
    simp only [NTree.matchesFn, Bool.and_eq_true] at hm
    simp only [NTree.get]
    have hi2 : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    by_cases hpar : i % 2 = 0
    · have hbeq : (i % 2 == 0) = true := by simp [hpar]
      simp only [hbeq, ↓reduceIte]
      rw [NTree.get_of_matchesFn hm.1 hi2]
      congr 1
      have hdiv : 2 * (i / 2) = i := by omega
      calc base + 2 * step * (i / 2)
          = base + step * (2 * (i / 2)) := by rw [Nat.mul_comm 2 step, Nat.mul_assoc]
        _ = base + step * i := by rw [hdiv]
    · have hbeq : (i % 2 == 0) = false := by simp [hpar]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [NTree.get_of_matchesFn hm.2 hi2]
      congr 1
      have hdiv : 2 * (i / 2) + 1 = i := by omega
      calc base + step + 2 * step * (i / 2)
          = base + (step * (2 * (i / 2)) + step) := by rw [Nat.mul_comm 2 step, Nat.mul_assoc]; omega
        _ = base + step * (2 * (i / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = base + step * i := by rw [hdiv]

/-! ### Bitmask block insertion and raw-list verification -/

/-- Interpret a recorded bit as a pair multiplicity of zero or one. -/
def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- Four vertex indices in the certificate table, before checking their bounds. -/
abbrev RawBlock := Nat × Nat × Nat × Nat

/-- The table entry lists four strictly increasing indices below the vertex bound. -/
def rawValid (v : Nat) (blk : RawBlock) : Prop :=
  blk.1 < blk.2.1 ∧ blk.2.1 < blk.2.2.1 ∧ blk.2.2.1 < blk.2.2.2 ∧ blk.2.2.2 < v

/-- Whether the entry contains both endpoints of the ordered pair. -/
def rawHasPair (blk : RawBlock) (x y : Nat) : Bool :=
  let (a, b, c, d) := blk
  (x == a || x == b || x == c || x == d) &&
  (y == a || y == b || y == c || y == d)

private theorem testBit_one_shiftLeft (k y : Nat) :
    (1 <<< k).testBit y = decide (k = y) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

/-- Check a block and record its six pairs, rejecting repeated pairs. -/
def insertBlock (v : Nat) (tr : NTree) (blk : RawBlock) : Option NTree :=
  let (a, b, c, d) := blk
  if decide (a < b) && decide (b < c) && decide (c < d) && decide (d < v) then
    let mb := 1 <<< b
    let mc := 1 <<< c
    let md := 1 <<< d
    match NTree.addFresh 8 tr a (mb ||| mc ||| md) with
    | none => none
    | some t1 =>
    match NTree.addFresh 8 t1 b (mc ||| md) with
    | none => none
    | some t2 => NTree.addFresh 8 t2 c md
  else none

private theorem addFresh_step {t t' : NTree} {u mask : Nat} (x y : Nat)
    (hadd : NTree.addFresh 8 t u mask = some t') (hu : u < 256) (hx : x < 256) :
    boolNat ((NTree.get 8 t x).testBit y) + (if x = u ∧ mask.testBit y = true then 1 else 0) =
      boolNat ((NTree.get 8 t' x).testBit y) := by
  have hu' : u < 2 ^ 8 := by omega
  have hx' : x < 2 ^ 8 := by omega
  obtain ⟨hdisj, hor, hother⟩ := NTree.get_addFresh hadd hu'
  by_cases hxu : x = u
  · subst hxu
    rw [hor, Nat.testBit_or]
    have hzero : ((NTree.get 8 t x) &&& mask).testBit y = false := by
      rw [hdisj, Nat.zero_testBit]
    rw [Nat.testBit_and] at hzero
    cases h1 : (NTree.get 8 t x).testBit y <;> cases h2 : mask.testBit y <;>
      simp_all [boolNat]
  · rw [hother x hx' hxu]
    simp [hxu]

theorem insertBlock_spec {v : Nat} (hv : v ≤ 256) {tr tr' : NTree} {blk : RawBlock}
    (hins : insertBlock v tr blk = some tr') :
    rawValid v blk ∧
    ∀ x y, x < y → y < v →
      boolNat ((NTree.get 8 tr x).testBit y) + (if rawHasPair blk x y then 1 else 0) =
        boolNat ((NTree.get 8 tr' x).testBit y) := by
  rcases blk with ⟨a, b, c, d⟩
  unfold insertBlock at hins
  by_cases hord : a < b ∧ b < c ∧ c < d ∧ d < v
  · rcases hord with ⟨hab, hbc, hcd, hdv⟩
    have hcond : (decide (a < b) && decide (b < c) && decide (c < d) && decide (d < v)) = true := by
      simp [hab, hbc, hcd, hdv]
    simp only [hcond, ↓reduceIte] at hins
    cases h1 : NTree.addFresh 8 tr a ((1 <<< b) ||| (1 <<< c) ||| (1 <<< d)) with
    | none => simp [h1] at hins
    | some t1 =>
      simp only [h1] at hins
      cases h2 : NTree.addFresh 8 t1 b ((1 <<< c) ||| (1 <<< d)) with
      | none => simp [h2] at hins
      | some t2 =>
        simp only [h2] at hins
        refine ⟨⟨hab, hbc, hcd, hdv⟩, fun x y hxy hyv => ?_⟩
        have s1 := addFresh_step x y h1 (by omega) (by omega)
        have s2 := addFresh_step x y h2 (by omega) (by omega)
        have s3 := addFresh_step x y hins (by omega) (by omega)
        simp only [Nat.testBit_or, testBit_one_shiftLeft] at s1 s2 s3
        have hpair : (if rawHasPair (a, b, c, d) x y then 1 else 0) =
            (if x = a ∧ ((decide (b = y) || decide (c = y)) || decide (d = y)) = true then 1 else 0) +
            (if x = b ∧ (decide (c = y) || decide (d = y)) = true then 1 else 0) +
            (if x = c ∧ decide (d = y) = true then 1 else 0) := by
          unfold rawHasPair
          by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
          by_cases hxd : x = d <;> by_cases hya : y = a <;> by_cases hyb : y = b <;>
          by_cases hyc : y = c <;> by_cases hyd : y = d <;> simp_all <;> omega
        omega
  · have hcond : (decide (a < b) && decide (b < c) && decide (c < d) && decide (d < v)) = false := by
      cases hc : (decide (a < b) && decide (b < c) && decide (c < d) && decide (d < v)) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact absurd ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩ hord
    simp [hcond] at hins

/-- Accumulate the pair masks while checking a list of blocks. -/
def foldRaw (v : Nat) : List RawBlock → NTree → Option NTree
  | [], tr => some tr
  | blk :: rest, tr =>
    match insertBlock v tr blk with
    | none => none
    | some tr' => foldRaw v rest tr'

theorem foldRaw_spec {v : Nat} (hv : v ≤ 256) : ∀ (raw : List RawBlock) {tr0 tr1 : NTree},
    foldRaw v raw tr0 = some tr1 →
    (∀ blk ∈ raw, rawValid v blk) ∧
    ∀ x y, x < y → y < v →
      boolNat ((NTree.get 8 tr0 x).testBit y) +
        (raw.filter (fun blk => rawHasPair blk x y)).length =
        boolNat ((NTree.get 8 tr1 x).testBit y)
  | [], tr0, tr1, hf => by
    simp only [foldRaw, Option.some.injEq] at hf
    subst hf
    exact ⟨fun _ h => by simp at h, fun _ _ _ _ => by simp⟩
  | blk :: rest, tr0, tr1, hf => by
    simp only [foldRaw] at hf
    cases hins : insertBlock v tr0 blk with
    | none => simp [hins] at hf
    | some tr' =>
      simp only [hins] at hf
      obtain ⟨hval, hstep⟩ := insertBlock_spec hv hins
      obtain ⟨hrestVal, hrestStep⟩ := foldRaw_spec hv rest hf
      refine ⟨?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hval
        · exact hrestVal b hb
      · intro x y hxy hyv
        have hs1 := hstep x y hxy hyv
        have hs2 := hrestStep x y hxy hyv
        simp only [List.filter]
        cases hp : rawHasPair blk x y <;> simp [hp] at hs1 ⊢ <;> omega

/-- Reference mask obtained by enumerating eligible partners below the vertex bound. -/
def targetMaskAux (t x : Nat) : Nat → Nat
  | 0 => 0
  | y + 1 =>
    let rest := targetMaskAux t x y
    if decide (x < y) && (groupNat t x != groupNat t y) then rest ||| (1 <<< y) else rest

private theorem testBit_targetMaskAux (t x n y : Nat) :
    (targetMaskAux t x n).testBit y =
      (decide (x < y) && decide (y < n) && (groupNat t x != groupNat t y)) := by
  induction n with
  | zero => simp [targetMaskAux]
  | succ n ih =>
    simp only [targetMaskAux]
    by_cases hcond : x < n ∧ groupNat t x ≠ groupNat t n
    · have hbc : (decide (x < n) && (groupNat t x != groupNat t n)) = true := by
        simp [hcond.1, hcond.2]
      simp only [hbc, ↓reduceIte, Nat.testBit_or, ih, testBit_one_shiftLeft]
      by_cases hyn : y = n
      · subst hyn; simp [hcond.1, hcond.2]
      · have hny : n ≠ y := fun h => hyn h.symm
        have hlt : (y < n + 1) ↔ (y < n) := by omega
        simp [hny, hlt]
    · have hbc : (decide (x < n) && (groupNat t x != groupNat t n)) = false := by
        cases hc : (decide (x < n) && (groupNat t x != groupNat t n)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
          exact absurd hc hcond
      simp only [hbc, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hyn : y = n
      · subst hyn
        by_cases hxy : x < y
        · have hgrp : groupNat t x = groupNat t y := by
            by_cases hg : groupNat t x = groupNat t y
            · exact hg
            · exact absurd ⟨hxy, hg⟩ hcond
          simp [hxy, hgrp]
        · simp [hxy]
      · have hlt : (y < n + 1) ↔ (y < n) := by omega
        simp [hlt]

/-- The first index after the canonical group containing this vertex. -/
def groupEnd (t x : Nat) : Nat :=
  if x < 2 * t then 2 * (x / 2 + 1) else 2 * t + 8 * ((x - 2 * t) / 8 + 1)

private theorem groupEnd_le_iff (t x y : Nat) :
    groupEnd t x ≤ y ↔ x < y ∧ groupNat t x ≠ groupNat t y := by
  unfold groupEnd groupNat
  split <;> split <;> omega

/-- Bit mask of the vertices above `x` lying outside its group. The eligible
vertices form one interval because the canonical groups are consecutive. -/
def targetMask (t s x : Nat) : Nat :=
  let v := 2 * t + 8 * s
  (2 ^ v - 1) ^^^ (2 ^ min v (groupEnd t x) - 1)

theorem targetMask_eq (t s x : Nat) :
    targetMask t s x = if x < 2 * t + 8 * s then targetMaskAux t x (2 * t + 8 * s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro y
  simp only [targetMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 2 * t + 8 * s
  · rw [ite_eq_left hx, testBit_targetMaskAux]
    by_cases hy : y < 2 * t + 8 * s
    · by_cases he : groupEnd t x ≤ y
      · have ⟨hxy, hg⟩ := (groupEnd_le_iff t x y).mp he
        have hmin : ¬ y < min (2 * t + 8 * s) (groupEnd t x) := by omega
        simp [hxy, hg, hy, hmin]
      · have hmin : y < min (2 * t + 8 * s) (groupEnd t x) := by omega
        have hgroup : ¬ (x < y ∧ groupNat t x ≠ groupNat t y) :=
          fun h => he ((groupEnd_le_iff t x y).mpr h)
        by_cases hxy : x < y
        · have hg : groupNat t x = groupNat t y := by
            exact Classical.byContradiction (fun hne => hgroup ⟨hxy, hne⟩)
          simp [hxy, hg, hy, hmin]
        · simp [hxy, hy, hmin]
    · have hmin : ¬ y < min (2 * t + 8 * s) (groupEnd t x) := by omega
      simp [hy, hmin]
  · rw [ite_eq_right hx, Nat.zero_testBit]
    have hbound : 2 * t + 8 * s ≤ groupEnd t x := by
      unfold groupEnd
      split <;> omega
    simp [Nat.min_eq_left hbound]

/-- Check that the table covers each cross-group pair exactly once. -/
def checkRaw (t s : Nat) (raw : List RawBlock) : Bool :=
  match foldRaw (2 * t + 8 * s) raw (NTree.allZero 8) with
  | none => false
  | some tr => NTree.matchesFn 8 tr (targetMask t s) 0 1

/-! ### Lifting certified raw blocks to `Exists4GDD` -/

/-- Turn valid raw indices into lists of vertices of the required finite type. -/
def toBlocks (v : Nat) : (raw : List RawBlock) → (∀ blk ∈ raw, rawValid v blk) → List (List (Fin v))
  | [], _ => []
  | (a, b, c, d) :: rest, h =>
    have h0 : a < b ∧ b < c ∧ c < d ∧ d < v := h (a, b, c, d) (by simp)
    [⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩] ::
      toBlocks v rest (fun blk hb => h blk (by simp [hb]))

private theorem toBlocks_shape (v : Nat) :
    ∀ (raw : List RawBlock) (h : ∀ blk ∈ raw, rawValid v blk) (blk : List (Fin v)),
      blk ∈ toBlocks v raw h → blk.length = 4 ∧ blk.Nodup
  | [], _, _, hmem => by simp [toBlocks] at hmem
  | (a, b, c, d) :: rest, h, blk, hmem => by
    simp only [toBlocks, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · have h0 : a < b ∧ b < c ∧ c < d ∧ d < v := h (a, b, c, d) (by simp)
      refine ⟨rfl, ?_⟩
      simp [Fin.mk.injEq]
      repeat first | constructor | trivial | omega
    · exact toBlocks_shape v rest _ blk hmem

private theorem mem_four_fin {v a b c d : Nat} {ha : a < v} {hb : b < v} {hc : c < v} {hd : d < v}
    (x : Fin v) :
    decide (x ∈ ([⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩] : List (Fin v))) =
      (x.val == a || x.val == b || x.val == c || x.val == d) := by
  cases x with | mk xv hxv =>
  by_cases h1 : xv = a <;> by_cases h2 : xv = b <;> by_cases h3 : xv = c <;>
  by_cases h4 : xv = d <;> simp [h1, h2, h3, h4]

private theorem toBlocks_filter_length (v : Nat) :
    ∀ (raw : List RawBlock) (h : ∀ blk ∈ raw, rawValid v blk) (x y : Fin v),
      ((toBlocks v raw h).filter (fun blk => decide (x ∈ blk) && decide (y ∈ blk))).length =
        (raw.filter (fun blk => rawHasPair blk x.val y.val)).length
  | [], _, _, _ => rfl
  | (a, b, c, d) :: rest, h, x, y => by
    simp only [toBlocks, List.filter, mem_four_fin, rawHasPair]
    cases ((x.val == a || x.val == b || x.val == c || x.val == d) &&
           (y.val == a || y.val == b || y.val == c || y.val == d)) with
    | false => exact toBlocks_filter_length v rest _ x y
    | true =>
      simp only [List.length_cons]
      exact congrArg (· + 1) (toBlocks_filter_length v rest _ x y)

private theorem nodup_of_pair_bound {v : Nat} :
    ∀ (B : List (List (Fin v))),
      (∀ b ∈ B, b.length = 4 ∧ b.Nodup) →
      (∀ x y : Fin v, x ≠ y →
        (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length ≤ 1) →
      B.Nodup
  | [], _, _ => List.nodup_nil
  | b :: bs, hshape, hbound => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_pair_bound bs (fun c hc => hshape c (by simp [hc])) ?_⟩
    · intro hb
      obtain ⟨hlen, hnd⟩ := hshape b (by simp)
      match b, hlen, hnd, hb with
      | [x, y, z, w], _, hnd, hb =>
        have hxy : x ≠ y := by
          simp only [List.nodup_cons, List.mem_cons] at hnd
          intro heq
          exact hnd.1 (Or.inl heq)
        have hle := hbound x y hxy
        have hpred : (decide (x ∈ [x, y, z, w]) && decide (y ∈ [x, y, z, w])) = true := by simp
        have hmemf : [x, y, z, w] ∈ bs.filter (fun c => decide (x ∈ c) && decide (y ∈ c)) :=
          List.mem_filter.mpr ⟨hb, hpred⟩
        have hpos : 0 < (bs.filter (fun c => decide (x ∈ c) && decide (y ∈ c))).length :=
          List.length_pos_of_mem hmemf
        simp only [List.filter, hpred, List.length_cons] at hle
        omega
      | [], hlen, _, _ => simp at hlen
      | [_], hlen, _, _ => simp at hlen
      | [_, _], hlen, _, _ => simp at hlen
      | [_, _, _], hlen, _, _ => simp at hlen
      | _ :: _ :: _ :: _ :: _ :: _, hlen, _, _ => simp at hlen
    · intro x y hne
      have hle := hbound x y hne
      simp only [List.filter] at hle
      cases hpred : (decide (x ∈ b) && decide (y ∈ b))
      · simp only [hpred] at hle; exact hle
      · simp only [hpred, List.length_cons] at hle; omega

theorem certify (t s : Nat) (hv : 2 * t + 8 * s ≤ 256)
    (raw : List RawBlock) (hcheck : checkRaw t s raw = true) :
    Exists4GDD t s := by
  unfold checkRaw at hcheck
  cases hfold : foldRaw (2 * t + 8 * s) raw (NTree.allZero 8) with
  | none => simp [hfold] at hcheck
  | some tr =>
    simp only [hfold] at hcheck
    obtain ⟨hval, hcount⟩ := foldRaw_spec hv raw hfold
    let B := toBlocks (2 * t + 8 * s) raw hval
    have hshape : ∀ b ∈ B, b.length = 4 ∧ b.Nodup := toBlocks_shape _ raw hval
    have hpairs : ∀ x y : Fin (2 * t + 8 * s), x ≠ y →
        (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
          if canonicalGroup t s x = canonicalGroup t s y then 0 else 1 := by
      have hlt_case : ∀ x y : Fin (2 * t + 8 * s), x.val < y.val →
          (B.filter (fun b => decide (x ∈ b) && decide (y ∈ b))).length =
            if canonicalGroup t s x = canonicalGroup t s y then 0 else 1 := by
        intro x y hxy
        have hlen := toBlocks_filter_length (2 * t + 8 * s) raw hval x y
        have hx_lt := x.isLt
        have hy_lt := y.isLt
        have hcnt := hcount x.val y.val hxy hy_lt
        rw [NTree.get_allZero, Nat.zero_testBit] at hcnt
        have hx256 : x.val < 2 ^ 8 := by omega
        have hm := NTree.get_of_matchesFn hcheck hx256
        simp only [Nat.zero_add, Nat.one_mul, targetMask_eq, hx_lt, ↓reduceIte] at hm
        have hbit : (NTree.get 8 tr x.val).testBit y.val =
            (decide (x.val < y.val) && decide (y.val < 2 * t + 8 * s) &&
              (groupNat t x.val != groupNat t y.val)) := by
          rw [hm, testBit_targetMaskAux]
        have hgx : (canonicalGroup t s x = canonicalGroup t s y) ↔
            (groupNat t x.val = groupNat t y.val) := by
          simp [canonicalGroup, Fin.ext_iff]
        rw [hlen]
        by_cases hgrp : groupNat t x.val = groupNat t y.val
        · have hm' : (NTree.get 8 tr x.val).testBit y.val = false := by
            rw [hbit]; simp [hgrp]
          rw [hm'] at hcnt
          have hzero : (raw.filter (fun blk => rawHasPair blk x.val y.val)).length = 0 := by
            change 0 + (raw.filter (fun blk => rawHasPair blk x.val y.val)).length = 0 at hcnt
            omega
          rw [hzero]; simp [hgx, hgrp]
        · have hm' : (NTree.get 8 tr x.val).testBit y.val = true := by
            rw [hbit]; simp [hxy, hy_lt, hgrp]
          rw [hm'] at hcnt
          have hone : (raw.filter (fun blk => rawHasPair blk x.val y.val)).length = 1 := by
            change 0 + (raw.filter (fun blk => rawHasPair blk x.val y.val)).length = 1 at hcnt
            omega
          rw [hone]; simp [hgx, hgrp]
      intro x y hne
      by_cases hlt : x.val < y.val
      · exact hlt_case x y hlt
      · have hgt : y.val < x.val := by
          have : x.val ≠ y.val := fun h => hne (Fin.ext h)
          omega
        have hcomm : B.filter (fun b => decide (x ∈ b) && decide (y ∈ b)) =
            B.filter (fun b => decide (y ∈ b) && decide (x ∈ b)) := by
          congr 1; funext b; exact Bool.and_comm _ _
        rw [hcomm, hlt_case y x hgt]
        by_cases hgrp : canonicalGroup t s x = canonicalGroup t s y
        · simp [hgrp]
        · have hgrp' : canonicalGroup t s y ≠ canonicalGroup t s x := fun h => hgrp h.symm
          simp [hgrp, hgrp']
    have hndB : B.Nodup := nodup_of_pair_bound B hshape (fun x y hne => by
      rw [hpairs x y hne]; split <;> omega)
    exact ⟨canonicalGroup t s, B, canonicalGroup_fiber_length t s, hndB, hshape, hpairs⟩

end Gdd28
