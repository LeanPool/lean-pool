/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import LeanPool.ForbiddenDifferences.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# GMP-Primitive `Nat` Clique-Cover and Branch-and-Bound Certificate Verifier

This module proves soundness of the byte-packed `NatCert` format from Google DeepMind's
Lean formalization. Natural-number arithmetic and bit operations allow the kernel to
check large branch-and-bound and clique-cover certificates via `decide`.

Sections 3 and 4 of [Notes and computations on forbidden differences](https://arxiv.org/html/2508.03650v1)
report the finite counts that these certificates verify.

## Main declarations

* `ForbiddenDifferences.NatCert`: Inductive tree representation of a clique-cover and
  branch-and-bound upper-bound certificate over arbitrary vertex counts.
* `ForbiddenDifferences.natBit`, `clearNatBit`, `clearNatAdj`, `isDiffMask`: GMP-primitive
  bitmask and conflict-graph operations.
* `ForbiddenDifferences.checkLeafList`, `checkNatCert`, `checkNatCert_branch`: Recursive
  certificate verifier and branch combination lemma.
* `ForbiddenDifferences.card_le_of_checkNatCert_raw`,
  `ForbiddenDifferences.forbidDiffMax_le_succ_of_checkNatCert`: Soundness theorems linking
  `checkNatCert` to `forbidDiffMax X N ≤ bound + 1` via zero-neighborhood translation.
-/

public section

namespace ForbiddenDifferences

/-- Branch-and-bound and clique-cover certificate tree using `Nat` bitmasks and byte-packed
clique lists (`chunks : List Nat`). -/
inductive NatCert where
  | leaf (chunks : List Nat)
  | branch (v : Nat) (inc exc : NatCert)
  deriving DecidableEq

/-- Tests whether bit `i` of the candidate mask is set. -/
@[expose] def natBit (mask i : Nat) : Bool :=
  mask.testBit i

/-- Division and remainder characterize the bit test used by the checker. -/
theorem natBit_eq_div_mod (mask i : Nat) :
    natBit mask i = ((mask / 2 ^ i) % 2 == 1) := by
  rw [natBit, Nat.testBit_eq_decide_div_mod_eq, Bool.beq_eq_decide_eq]

/-- Clears bit `i` by subtracting the intersection with a single-bit mask. -/
@[expose] def clearNatBit (mask i : Nat) : Nat :=
  mask - (mask &&& (1 <<< i))

/-- Clearing a bit subtracts its power of two exactly when it was set. -/
theorem clearNatBit_eq_sub (mask i : Nat) :
    clearNatBit mask i = mask - (if natBit mask i then 2 ^ i else 0) := by
  rw [clearNatBit, Nat.one_shiftLeft, Nat.and_two_pow, natBit]
  cases mask.testBit i <;> simp

/-- Clears `v + d` (when `< N`) and `v - d` (when `d ≤ v`) from `m` for every `d ∈ diffs`. -/
@[expose] def clearNatAdj (N v m : Nat) : List Nat → Nat
  | [] => m
  | d :: ds =>
    let m1 := if v + d < N then clearNatBit m (v + d) else m
    let m2 := if d ≤ v then clearNatBit m1 (v - d) else m1
    clearNatAdj N v m2 ds

/-- Tests whether `|a - b|` has its bit set in `mask`. -/
@[expose] def isDiffMask (mask a b : Nat) : Bool :=
  let d := if a < b then b - a else a - b
  natBit mask d

/-- Advances to the next nonzero chunk in `rest` when `code = 0`. -/
@[expose] def nextChunk (code : Nat) (rest : List Nat) : Nat × List Nat :=
  if code == 0 then
    match rest with
    | [] => (0, [])
    | c :: cs => (c, cs)
  else (code, rest)

/-- Verifies a byte-packed sequence of conflict cliques (`k ∈ {1, 2, 3, 4}`) stored across
`code :: rest`, covering all remaining bits of `rem` using at most `fuel` cliques. -/
@[expose] def checkLeafList (N mask : Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, rem, _, _ => rem == 0
  | fuel + 1, rem, code, rest =>
    let pair := nextChunk code rest
    let code' := pair.1
    let rest' := pair.2
    if code' == 0 then rem == 0
    else
      let c1 := code' / 256
      match code' % 256 with
      | 1 =>
        let v1 := c1 % 256
        if v1 < N then
          let r1 := clearNatBit rem v1
          if r1 == 0 then true else checkLeafList N mask fuel r1 (c1 / 256) rest'
        else false
      | 2 =>
        let v1 := c1 % 256
        let v2 := (c1 / 256) % 256
        if v1 < N && v2 < N && isDiffMask mask v1 v2 then
          let r1 := clearNatBit (clearNatBit rem v1) v2
          if r1 == 0 then true else checkLeafList N mask fuel r1 (c1 / 65536) rest'
        else false
      | 3 =>
        let v1 := c1 % 256
        let v2 := (c1 / 256) % 256
        let v3 := (c1 / 65536) % 256
        if v1 < N && v2 < N && v3 < N &&
            isDiffMask mask v1 v2 && isDiffMask mask v1 v3 && isDiffMask mask v2 v3 then
          let r1 := clearNatBit (clearNatBit (clearNatBit rem v1) v2) v3
          if r1 == 0 then true else checkLeafList N mask fuel r1 (c1 / 16777216) rest'
        else false
      | 4 =>
        let v1 := c1 % 256
        let v2 := (c1 / 256) % 256
        let v3 := (c1 / 65536) % 256
        let v4 := (c1 / 16777216) % 256
        if v1 < N && v2 < N && v3 < N && v4 < N &&
            isDiffMask mask v1 v2 && isDiffMask mask v1 v3 && isDiffMask mask v1 v4 &&
            isDiffMask mask v2 v3 && isDiffMask mask v2 v4 && isDiffMask mask v3 v4 then
          let r1 := clearNatBit (clearNatBit (clearNatBit (clearNatBit rem v1) v2) v3) v4
          if r1 == 0 then true else checkLeafList N mask fuel r1 (c1 / 4294967296) rest'
        else false
      | _ => false

/-- Verifies that every independent set in the conflict graph (`N`, `diffs`, `mask`) contained in
bitmask `cand` has cardinality at most `bound`. -/
@[expose] def checkNatCert (N : Nat) (diffs : List Nat) (mask cand bound : Nat) :
    NatCert → Bool
  | .leaf [] => cand == 0
  | .leaf (c :: cs) => if cand == 0 then true else checkLeafList N mask bound cand c cs
  | .branch v inc exc =>
    if cand == 0 then true
    else if v < N && 1 ≤ bound then
      let candExc := clearNatBit cand v
      let candInc := clearNatAdj N v candExc diffs
      checkNatCert N diffs mask candInc (bound - 1) inc &&
      checkNatCert N diffs mask candExc bound exc
    else false

/-- Combines pre-verified `inc` and `exc` subcertificates at a `.branch v` node. -/
theorem checkNatCert_branch {N : Nat} {diffs : List Nat} {mask cand bound v : Nat}
    {inc exc : NatCert} (hv : v < N) (hb : 1 ≤ bound)
    (h1 : checkNatCert N diffs mask (clearNatAdj N v (clearNatBit cand v) diffs)
      (bound - 1) inc = true)
    (h2 : checkNatCert N diffs mask (clearNatBit cand v) bound exc = true) :
    checkNatCert N diffs mask cand bound (.branch v inc exc) = true := by
  by_cases hc : cand == 0 <;> simp [checkNatCert, hc, hv, hb, h1, h2]

/-- Combines pre-verified `inc` and `exc` subcertificates with pre-evaluated `candInc` and
`candExc` bitmasks. -/
theorem checkNatCert_branch_cand {N : Nat} {diffs : List Nat}
    {mask cand candInc candExc bound v : Nat} {inc exc : NatCert}
    (hv : v < N) (hb : 1 ≤ bound)
    (hinc_eq : (clearNatAdj N v (clearNatBit cand v) diffs == candInc) = true)
    (hexc_eq : (clearNatBit cand v == candExc) = true)
    (h1 : checkNatCert N diffs mask candInc (bound - 1) inc = true)
    (h2 : checkNatCert N diffs mask candExc bound exc = true) :
    checkNatCert N diffs mask cand bound (.branch v inc exc) = true := by
  rw [beq_iff_eq] at hinc_eq hexc_eq
  subst hinc_eq hexc_eq
  exact checkNatCert_branch hv hb h1 h2

/-- Existential branch combinator matching pre-evaluated `candInc` and `candExc` bitmasks. -/
theorem exists_checkNatCert_branch {N : Nat} {diffs : List Nat}
    {mask cand candInc candExc bound v : Nat}
    (hv : v < N) (hb : 1 ≤ bound)
    (hinc_eq : (clearNatAdj N v (clearNatBit cand v) diffs == candInc) = true)
    (hexc_eq : (clearNatBit cand v == candExc) = true)
    (h1 : ∃ inc : NatCert, checkNatCert N diffs mask candInc (bound - 1) inc = true)
    (h2 : ∃ exc : NatCert, checkNatCert N diffs mask candExc bound exc = true) :
    ∃ cert : NatCert, checkNatCert N diffs mask cand bound cert = true := by
  rcases h1 with ⟨inc, h1⟩
  rcases h2 with ⟨exc, h2⟩
  exact ⟨.branch v inc exc, checkNatCert_branch_cand hv hb hinc_eq hexc_eq h1 h2⟩

section Soundness

private theorem natBit_zero (x : Nat) : natBit 0 x = false := by
  simp [natBit]

private theorem two_pow_le_of_div_mod_eq_one {m i : Nat} (h : (m / (2 ^ i)) % 2 = 1) :
    2 ^ i ≤ m := by
  by_contra hlt
  have hm : m < 2 ^ i := Nat.lt_of_not_le hlt
  rw [Nat.div_eq_of_lt hm] at h
  omega

/-- Clearing one bit preserves every other bit. -/
theorem natBit_clearNatBit (m i x : Nat) :
    natBit (clearNatBit m i) x = (natBit m x && decide (x ≠ i)) := by
  simp only [clearNatBit_eq_sub, natBit_eq_div_mod]
  split_ifs with hbit
  · rw [beq_iff_eq] at hbit
    have hle : 2 ^ i ≤ m := two_pow_le_of_div_mod_eq_one hbit
    rcases Nat.lt_trichotomy x i with hlt | rfl | hgt
    · have hpow : 2 ^ i = 2 ^ (i - x) * 2 ^ x := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hlt.le]
      have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
      have hmul : 2 ^ (i - x) * 2 ^ x ≤ m := hpow ▸ hle
      have hdiv : (m - 2 ^ i) / 2 ^ x = m / 2 ^ x - 2 ^ (i - x) := by
        have hadd : (m - 2 ^ (i - x) * 2 ^ x) + 2 ^ (i - x) * 2 ^ x = m :=
          Nat.sub_add_cancel hmul
        have hd : ((m - 2 ^ (i - x) * 2 ^ x) + 2 ^ (i - x) * 2 ^ x) / 2 ^ x =
            (m - 2 ^ (i - x) * 2 ^ x) / 2 ^ x + 2 ^ (i - x) :=
          Nat.add_mul_div_right _ _ hpos
        rw [hadd] at hd
        rw [hpow, hd, Nat.add_sub_cancel]
      have heven : 2 ^ (i - x) % 2 = 0 := by
        have hge : 1 ≤ i - x := by omega
        have h2 : 2 ^ (i - x) = 2 * 2 ^ (i - x - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.pow_succ']
        omega
      have hne : x ≠ i := hlt.ne
      have hle_div : 2 ^ (i - x) ≤ m / 2 ^ x :=
        (Nat.le_div_iff_mul_le hpos).mpr hmul
      have hmod_eq : (m / 2 ^ x - 2 ^ (i - x)) % 2 = (m / 2 ^ x) % 2 := by omega
      rw [hdiv, hmod_eq]
      simp [hne]
    · have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
      have hdiv : (m - 2 ^ x) / 2 ^ x = m / 2 ^ x - 1 := by
        have hadd : (m - 2 ^ x) + 1 * 2 ^ x = m := by
          rw [one_mul]
          exact Nat.sub_add_cancel hle
        have hd : ((m - 2 ^ x) + 1 * 2 ^ x) / 2 ^ x = (m - 2 ^ x) / 2 ^ x + 1 :=
          Nat.add_mul_div_right _ _ hpos
        rw [hadd] at hd
        rw [hd, Nat.add_sub_cancel]
      have hle_div : 1 ≤ m / 2 ^ x :=
        (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)
      have hmod_zero : (m / 2 ^ x - 1) % 2 = 0 := by omega
      rw [hdiv, hmod_zero]
      simp
    · have hpow : 2 ^ x = 2 ^ (x - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hgt.le]
      have hpos_x : 0 < 2 ^ x := Nat.two_pow_pos x
      have hpos_i : 0 < 2 ^ i := Nat.two_pow_pos i
      let q := m / 2 ^ x
      let r := m % 2 ^ x
      have hm_eq : m = q * 2 ^ x + r := (Nat.div_add_mod' m (2 ^ x)).symm
      have hr_lt : r < 2 ^ x := Nat.mod_lt m hpos_x
      have hdiv_i : m / 2 ^ i = q * 2 ^ (x - i) + r / 2 ^ i := by
        conv_lhs => rw [hm_eq, hpow]
        have : q * (2 ^ (x - i) * 2 ^ i) + r = r + (q * 2 ^ (x - i)) * 2 ^ i := by
          rw [mul_assoc, add_comm]
        rw [this, Nat.add_mul_div_right _ _ hpos_i, add_comm]
      have heven : 2 ^ (x - i) % 2 = 0 := by
        have hge : 1 ≤ x - i := by omega
        have h2 : 2 ^ (x - i) = 2 * 2 ^ (x - i - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.pow_succ']
        omega
      have hr_mod : (r / 2 ^ i) % 2 = 1 := by
        rw [hdiv_i] at hbit
        have : (q * 2 ^ (x - i)) % 2 = 0 := by
          rw [Nat.mul_mod, heven, mul_zero, Nat.zero_mod]
        omega
      have hr_ge : 2 ^ i ≤ r := two_pow_le_of_div_mod_eq_one hr_mod
      have hsub_eq : m - 2 ^ i = (r - 2 ^ i) + q * 2 ^ x := by omega
      have hsub_div : (m - 2 ^ i) / 2 ^ x = q := by
        rw [hsub_eq, Nat.add_mul_div_right _ _ hpos_x, Nat.div_eq_of_lt (by omega), zero_add]
      have hne : x ≠ i := hgt.ne'
      rw [hsub_div]
      simp [q, hne]
  · rw [Nat.sub_zero]
    by_cases hxi : x = i
    · subst hxi
      simp [hbit]
    · simp [hxi]

private theorem natBit_clearNatAdj (N v m : Nat) (diffs : List Nat) (x : Nat) (hx : x < N) :
    natBit (clearNatAdj N v m diffs) x =
      (natBit m x && decide (∀ d ∈ diffs, x ≠ v + d ∧ v ≠ x + d)) := by
  induction diffs generalizing m with
  | nil => simp [clearNatAdj]
  | cons d ds ih =>
    simp only [clearNatAdj, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    have hm1 : natBit (if v + d < N then clearNatBit m (v + d) else m) x =
        (natBit m x && decide (x ≠ v + d)) := by
      by_cases hlt : v + d < N
      · rw [ite_eq_left hlt]
        exact natBit_clearNatBit m (v + d) x
      · rw [ite_eq_right hlt]
        have hne : x ≠ v + d := by omega
        simp [hne]
    have hm2 : natBit (if d ≤ v then
          clearNatBit (if v + d < N then clearNatBit m (v + d) else m) (v - d)
        else (if v + d < N then clearNatBit m (v + d) else m)) x =
        (natBit m x && decide (x ≠ v + d) && decide (v ≠ x + d)) := by
      by_cases hd : d ≤ v
      · rw [ite_eq_left hd, natBit_clearNatBit, hm1]
        have heq : (x ≠ v - d) ↔ (v ≠ x + d) := by omega
        simp [heq]
      · rw [ite_eq_right hd, hm1]
        have hne : v ≠ x + d := by omega
        simp [hne]
    rw [hm2]
    by_cases h1 : x ≠ v + d <;> by_cases h2 : v ≠ x + d <;>
      by_cases h3 : ∀ d' ∈ ds, x ≠ v + d' ∧ v ≠ x + d' <;>
      simp [h1, h2, h3]

private theorem mem_diffs_of_isDiffMask {N mask : Nat} {diffs : List Nat}
    (hmask : ∀ d < N, natBit mask d = true → d ∈ diffs)
    {a b : Nat} (ha : a < N) (hb : b < N)
    (hdiff : isDiffMask mask a b = true) :
    ∃ d ∈ diffs, (a : ℤ) - (b : ℤ) = (d : ℤ) ∨ (b : ℤ) - (a : ℤ) = (d : ℤ) := by
  unfold isDiffMask at hdiff
  dsimp only at hdiff
  let d := if a < b then b - a else a - b
  have hd_lt : d < N := by dsimp [d]; split_ifs <;> omega
  have hd_bit : natBit mask d = true := hdiff
  have hd_mem : d ∈ diffs := hmask d hd_lt hd_bit
  refine ⟨d, hd_mem, ?_⟩
  dsimp [d]
  split_ifs with hlt
  · right; omega
  · left; omega

private theorem filter_clique_mem_card_le {N mask : Nat} {diffs clq : List Nat}
    {B : Finset Nat}
    (hlt : ∀ v ∈ clq, v < N)
    (hpairs : ∀ u ∈ clq, ∀ v ∈ clq, u ≠ v → isDiffMask mask u v = true)
    (hmask : ∀ d < N, natBit mask d = true → d ∈ diffs)
    (hb_indep : ∀ u ∈ B, ∀ w ∈ B, u ≠ w → ∀ d ∈ diffs, (u : ℤ) - (w : ℤ) ≠ (d : ℤ)) :
    (B.filter (fun x ↦ x ∈ clq)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  have hdiff := hpairs a ha.2 b hb.2 hab
  obtain ⟨d, hd, hdeq⟩ := mem_diffs_of_isDiffMask hmask (hlt a ha.2) (hlt b hb.2) hdiff
  rcases hdeq with h | h
  · exact hb_indep a ha.1 b hb.1 hab d hd h
  · exact hb_indep b hb.1 a ha.1 (Ne.symm hab) d hd h

private theorem natBit_foldl_clearNatBit (clq : List Nat) (rem x : Nat) :
    natBit (clq.foldl clearNatBit rem) x = (natBit rem x && decide (x ∉ clq)) := by
  induction clq generalizing rem with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or, ih, natBit_clearNatBit]
    by_cases h1 : x = v <;> by_cases h2 : x ∈ vs <;> simp [h1, h2]

private theorem filter_clearNatList_card_le {N mask rem : Nat} {diffs clq : List Nat}
    {B : Finset Nat}
    (hlt : ∀ v ∈ clq, v < N)
    (hpairs : ∀ u ∈ clq, ∀ v ∈ clq, u ≠ v → isDiffMask mask u v = true)
    (hmask : ∀ d < N, natBit mask d = true → d ∈ diffs)
    (hb_indep : ∀ u ∈ B, ∀ w ∈ B, u ≠ w → ∀ d ∈ diffs, (u : ℤ) - (w : ℤ) ≠ (d : ℤ)) :
    (B.filter (natBit rem ·)).card ≤
      (B.filter (natBit (clq.foldl clearNatBit rem) ·)).card + 1 := by
  have hsub : B.filter (natBit rem ·) ⊆
      (B.filter (fun x ↦ x ∈ clq)) ∪ B.filter (natBit (clq.foldl clearNatBit rem) ·) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, natBit_foldl_clearNatBit]
    by_cases hmem : x ∈ clq
    · exact Or.inl ⟨hx.1, hmem⟩
    · exact Or.inr ⟨hx.1, by simp [hx.2, hmem]⟩
  have hclq := filter_clique_mem_card_le hlt hpairs hmask hb_indep
  have hle := Finset.card_le_card hsub
  have hunion := Finset.card_union_le (B.filter (fun x ↦ x ∈ clq))
    (B.filter (natBit (clq.foldl clearNatBit rem) ·))
  omega

private theorem filter_natBit_zero_eq_empty (B : Finset Nat) :
    B.filter (natBit 0 ·) = ∅ := by
  ext x
  simp [natBit_zero]

private theorem isDiffMask_symm (mask a b : Nat) (h : isDiffMask mask a b = true) :
    isDiffMask mask b a = true := by
  unfold isDiffMask at h ⊢
  by_cases hlt : a < b
  · rw [ite_eq_left hlt] at h
    rw [ite_eq_right (by omega)]
    exact h
  · rw [ite_eq_right hlt] at h
    by_cases hlt2 : b < a
    · rw [ite_eq_left hlt2]
      exact h
    · have heq : a = b := by omega
      subst heq
      simpa using h

private theorem card_filter_le_of_checkLeafList {N mask : Nat} {diffs : List Nat} {B : Finset Nat}
    (hmask : ∀ d < N, natBit mask d = true → d ∈ diffs)
    (hb_indep : ∀ u ∈ B, ∀ w ∈ B, u ≠ w → ∀ d ∈ diffs, (u : ℤ) - (w : ℤ) ≠ (d : ℤ)) :
    ∀ fuel rem code rest,
      checkLeafList N mask fuel rem code rest = true →
      (B.filter (natBit rem ·)).card ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem code rest hchk
    simp only [checkLeafList, beq_iff_eq] at hchk
    subst hchk
    rw [filter_natBit_zero_eq_empty]
    simp
  | succ fuel ih =>
    intro rem code rest hchk
    dsimp only [checkLeafList] at hchk
    set code' := (nextChunk code rest).1
    set rest' := (nextChunk code rest).2
    by_cases hcode : code' == 0
    · rw [ite_eq_left hcode] at hchk
      rw [beq_iff_eq] at hchk
      subst hchk
      rw [filter_natBit_zero_eq_empty]
      simp
    · rw [ite_eq_right hcode] at hchk
      have hStep : ∀ clq : List Nat,
          (∀ v ∈ clq, v < N) →
          (∀ u ∈ clq, ∀ v ∈ clq, u ≠ v → isDiffMask mask u v = true) →
          ∀ cnext,
            (if clq.foldl clearNatBit rem == 0 then true
              else checkLeafList N mask fuel (clq.foldl clearNatBit rem) cnext rest') = true →
            (B.filter (natBit rem ·)).card ≤ fuel + 1 := by
        intro clq hlt hpairs cnext hnext
        have hclq_le := filter_clearNatList_card_le (rem := rem) hlt hpairs hmask hb_indep
        by_cases hr1 : clq.foldl clearNatBit rem == 0
        · rw [beq_iff_eq] at hr1
          rw [hr1, filter_natBit_zero_eq_empty, Finset.card_empty] at hclq_le
          omega
        · rw [ite_eq_right hr1] at hnext
          have hrem_le := ih (clq.foldl clearNatBit rem) cnext rest' hnext
          omega
      split at hchk
      · by_cases hv1 : (code' / 256) % 256 < N
        · rw [ite_eq_left hv1] at hchk
          refine hStep [(code' / 256) % 256] (by simpa using hv1) ?_ _ hchk
          intro u hu v hv huv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          exact False.elim (huv (hu.trans hv.symm))
        · rw [ite_eq_right hv1] at hchk
          contradiction
      · by_cases hcond : ((code' / 256) % 256 < N &&
            ((code' / 256) / 256) % 256 < N &&
            isDiffMask mask ((code' / 256) % 256) (((code' / 256) / 256) % 256)) = true
        · rw [ite_eq_left hcond] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hv1, hv2⟩, h12⟩
          have hsymm := isDiffMask_symm mask _ _ h12
          have hstep_res := hStep [(code' / 256) % 256, ((code' / 256) / 256) % 256]
            (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl <;> assumption)
            (by intro u hu v hv huv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                · exact False.elim (huv rfl)
                · exact h12
                · exact hsymm
                · exact False.elim (huv rfl))
          simpa [List.foldl] using hstep_res _ hchk
        · rw [ite_eq_right hcond] at hchk
          contradiction
      · set v1 := (code' / 256) % 256
        set v2 := ((code' / 256) / 256) % 256
        set v3 := ((code' / 256) / 65536) % 256
        by_cases hcond : (v1 < N && v2 < N && v3 < N &&
            isDiffMask mask v1 v2 && isDiffMask mask v1 v3 && isDiffMask mask v2 v3) = true
        · rw [ite_eq_left hcond] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, h12⟩, h13⟩, h23⟩
          have hstep_res := hStep [v1, v2, v3]
            (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl <;> assumption)
            (by intro u hu v hv huv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
                rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
                · exact False.elim (huv rfl)
                · exact h12
                · exact h13
                · exact isDiffMask_symm mask _ _ h12
                · exact False.elim (huv rfl)
                · exact h23
                · exact isDiffMask_symm mask _ _ h13
                · exact isDiffMask_symm mask _ _ h23
                · exact False.elim (huv rfl))
          simpa [List.foldl] using hstep_res _ hchk
        · rw [ite_eq_right hcond] at hchk
          contradiction
      · set v1 := (code' / 256) % 256
        set v2 := ((code' / 256) / 256) % 256
        set v3 := ((code' / 256) / 65536) % 256
        set v4 := ((code' / 256) / 16777216) % 256
        by_cases hcond : (v1 < N && v2 < N && v3 < N && v4 < N &&
            isDiffMask mask v1 v2 && isDiffMask mask v1 v3 && isDiffMask mask v1 v4 &&
            isDiffMask mask v2 v3 && isDiffMask mask v2 v4 && isDiffMask mask v3 v4) = true
        · rw [ite_eq_left hcond] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
          have hstep_res := hStep [v1, v2, v3, v4]
            (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by intro u hu v hv huv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
                rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
                · exact False.elim (huv rfl)
                · exact h12
                · exact h13
                · exact h14
                · exact isDiffMask_symm mask _ _ h12
                · exact False.elim (huv rfl)
                · exact h23
                · exact h24
                · exact isDiffMask_symm mask _ _ h13
                · exact isDiffMask_symm mask _ _ h23
                · exact False.elim (huv rfl)
                · exact h34
                · exact isDiffMask_symm mask _ _ h14
                · exact isDiffMask_symm mask _ _ h24
                · exact isDiffMask_symm mask _ _ h34
                · exact False.elim (huv rfl))
          simpa [List.foldl] using hstep_res _ hchk
        · rw [ite_eq_right hcond] at hchk
          contradiction
      · contradiction

/-- Raw vertex-level soundness of `checkNatCert`: if every vertex of `B` lies in `{0, ..., N - 1}`,
has its bit set in `cand`, and `B` has no differences in `diffs`, then `B.card ≤ bound`. -/
theorem card_le_of_checkNatCert_raw {N mask : Nat} {diffs : List Nat} {cand bound : Nat}
    {cert : NatCert} {B : Finset Nat}
    (hb_lt : ∀ v ∈ B, v < N)
    (hb_cand : ∀ v ∈ B, natBit cand v = true)
    (hb_indep : ∀ u ∈ B, ∀ w ∈ B, u ≠ w → ∀ d ∈ diffs, (u : ℤ) - (w : ℤ) ≠ (d : ℤ))
    (hmask : ∀ d < N, natBit mask d = true → d ∈ diffs)
    (hcert : checkNatCert N diffs mask cand bound cert = true) :
    B.card ≤ bound := by
  induction cert generalizing cand bound B with
  | leaf chunks =>
    have hfilt : B.filter (natBit cand ·) = B := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hb_cand v
    cases chunks with
    | nil =>
      simp only [checkNatCert, beq_iff_eq] at hcert
      subst hcert
      rw [filter_natBit_zero_eq_empty] at hfilt
      simp [← hfilt]
    | cons c cs =>
      simp only [checkNatCert] at hcert
      by_cases h0 : cand == 0
      · rw [beq_iff_eq] at h0
        subst h0
        rw [filter_natBit_zero_eq_empty] at hfilt
        simp [← hfilt]
      · rw [ite_eq_right h0] at hcert
        rw [← hfilt]
        exact card_filter_le_of_checkLeafList hmask hb_indep bound cand c cs hcert
  | branch v inc exc ihInc ihExc =>
    simp only [checkNatCert] at hcert
    by_cases h0 : cand == 0
    · rw [beq_iff_eq] at h0
      subst h0
      have hB : B = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := hb_cand x hx
        rw [natBit_zero] at this
        contradiction
      simp [hB]
    · rw [ite_eq_right h0] at hcert
      by_cases hcond : (v < N && 1 ≤ bound) = true
      · rw [ite_eq_left hcond, Bool.and_eq_true] at hcert
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hvN, _⟩
        rcases hcert with ⟨hinc, hexc⟩
        by_cases hvB : v ∈ B
        · have hcard : (B.erase v).card + 1 = B.card := Finset.card_erase_add_one hvB
          have hincCard : (B.erase v).card ≤ bound - 1 := by
            apply ihInc _ _ _ hinc
            · intro u hu
              exact hb_lt u (Finset.mem_of_mem_erase hu)
            · intro u hu
              have huB : u ∈ B := Finset.mem_of_mem_erase hu
              have huv : u ≠ v := Finset.ne_of_mem_erase hu
              rw [natBit_clearNatAdj N v _ diffs u (hb_lt u huB), natBit_clearNatBit]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨hb_cand u huB, huv⟩, fun d hd ↦ ⟨?_, ?_⟩⟩
              · intro heq
                have hdiff : (u : ℤ) - (v : ℤ) = (d : ℤ) := by omega
                exact hb_indep u huB v hvB huv d hd hdiff
              · intro heq
                have hdiff : (v : ℤ) - (u : ℤ) = (d : ℤ) := by omega
                exact hb_indep v hvB u huB huv.symm d hd hdiff
            · intro u hu w hw huw
              exact hb_indep u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) huw
          omega
        · apply ihExc _ _ _ hexc
          · exact hb_lt
          · intro u hu
            have huv : u ≠ v := fun heq ↦ hvB (heq ▸ hu)
            rw [natBit_clearNatBit]
            simp [hb_cand u hu, huv]
          · exact hb_indep
      · rw [ite_eq_right hcond] at hcert
        contradiction

/-- Upper bound `D(X, N) ≤ bound + 1` via zero-neighborhood translation and `checkNatCert`. -/
theorem forbidDiffMax_le_succ_of_checkNatCert {X : Set ℤ} {diffs : List Nat}
    {N mask cand bound : Nat} {cert : NatCert}
    (hdiffs : ∀ d ∈ diffs, (d : ℤ) ∈ X)
    (hmask : (List.range N).all (fun d ↦ !natBit mask d || decide (d ∈ diffs)) = true)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ diffs) || natBit cand d) = true)
    (hcert : checkNatCert N diffs mask cand bound cert = true) :
    forbidDiffMax X N ≤ bound + 1 := by
  rw [forbidDiffMax_le_iff]
  intro A hsub hfree
  by_cases hAne : A.Nonempty
  · let m := A.min' hAne
    have hmMem : m ∈ A := Finset.min'_mem A hAne
    have hmLe : ∀ a ∈ A, m ≤ a := fun a ha ↦ Finset.min'_le A a ha
    have hmIcc := Finset.mem_Icc.mp (hsub hmMem)
    let B : Finset Nat := (A.erase m).image (· - m)
    have hinj : Set.InjOn (· - m) (A.erase m : Set Nat) := by
      intro a ha b hb heq
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have hbA : b ∈ A := Finset.mem_of_mem_erase hb
      have ha_m := hmLe a haA
      have hb_m := hmLe b hbA
      dsimp only at heq
      omega
    have hBcard : B.card = (A.erase m).card := Finset.card_image_of_injOn hinj
    have hAcard : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hmMem
    have hBle : B.card ≤ bound := by
      apply card_le_of_checkNatCert_raw (B := B) (N := N) (mask := mask) (diffs := diffs)
        (cand := cand) (bound := bound) (cert := cert)
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
        have haIcc := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase ha))
        omega
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
        have haA : a ∈ A := Finset.mem_of_mem_erase ha
        have ham : a ≠ m := Finset.ne_of_mem_erase ha
        have ha_m := hmLe a haA
        have haIcc := Finset.mem_Icc.mp (hsub haA)
        have hv0 : a - m ≠ 0 := by omega
        have hvN : a - m < N := by omega
        have hv_not_diffs : a - m ∉ diffs := by
          intro hmem
          have hX : ((a - m : Nat) : ℤ) ∈ X := hdiffs _ hmem
          have hsub_eq : (a : ℤ) - (m : ℤ) = ((a - m : Nat) : ℤ) := by omega
          exact (isDiffFreeFinset_def X A).mp hfree a haA m hmMem ham (hsub_eq ▸ hX)
        have hchk := List.all_eq_true.mp hcand (a - m) (List.mem_range.mpr hvN)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with (h0 | hd) | hbit
        · exact False.elim (hv0 h0)
        · exact False.elim (hv_not_diffs hd)
        · exact hbit
      · intro u hu w hw huw d hd heq
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
        have haA : a ∈ A := Finset.mem_of_mem_erase ha
        have hbA : b ∈ A := Finset.mem_of_mem_erase hb
        have ha_m := hmLe a haA
        have hb_m := hmLe b hbA
        have hab : a ≠ b := fun h ↦ huw (by rw [h])
        have hsub_eq : (a : ℤ) - (b : ℤ) = ((a - m : Nat) : ℤ) - ((b - m : Nat) : ℤ) := by
          omega
        exact (isDiffFreeFinset_def X A).mp hfree a haA b hbA hab (hsub_eq ▸ heq ▸ hdiffs d hd)
      · intro d hdN hbit
        have hchk := List.all_eq_true.mp hmask d (List.mem_range.mpr hdN)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
        rcases hchk with hfalse | hmem
        · rw [hbit] at hfalse
          contradiction
        · exact hmem
      · exact hcert
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    simp [hAne]

/-- Upper bound `D(X, N) ≤ bound + 1` from an existential `checkNatCert` certificate. -/
theorem forbidDiffMax_le_succ_of_exists_checkNatCert {X : Set ℤ} {diffs : List Nat}
    {N mask cand bound : Nat}
    (hdiffs : ∀ d ∈ diffs, (d : ℤ) ∈ X)
    (hmask : (List.range N).all (fun d ↦ !natBit mask d || decide (d ∈ diffs)) = true)
    (hcand : (List.range N).all
      (fun d ↦ decide (d = 0) || decide (d ∈ diffs) || natBit cand d) = true)
    (hcert : ∃ cert : NatCert, checkNatCert N diffs mask cand bound cert = true) :
    forbidDiffMax X N ≤ bound + 1 := by
  rcases hcert with ⟨cert, hcert⟩
  exact forbidDiffMax_le_succ_of_checkNatCert hdiffs hmask hcand hcert

end Soundness

/-- Encodes the image of a list of offsets as a bitmask. -/
@[expose] def packOffsets (position : Nat → Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (1 <<< position d) ||| packOffsets position ds

private theorem testBit_packOffsets (position : Nat → Nat) (ds : List Nat) (i : Nat) :
    (packOffsets position ds).testBit i = true ↔ ∃ d ∈ ds, position d = i := by
  induction ds with
  | nil => simp [packOffsets]
  | cons d ds ih =>
    simp only [packOffsets, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (hd | ⟨e, he, hp⟩)
      · exact ⟨d, Or.inl rfl, hd⟩
      · exact ⟨e, Or.inr he, hp⟩
    · rintro ⟨e, rfl | he, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨e, he, hp⟩

/-- Clears neighbors of `v` using forward and reflected masks of the offsets.
The left shift aligns forward offsets above `v`. The right shift by `width` after
alignment of the reflected mask keeps only offsets at or below `v`. -/
@[expose] def clearMaskedAdj (width forward reflected N v m : Nat) : Nat :=
  let above := (forward <<< v) % 2 ^ N
  let below := (reflected <<< v) >>> width
  m ^^^ (m &&& (above ||| below))

private theorem testBit_alignedOffsets {width N v i : Nat} {ds : List Nat}
    (hd : ∀ d ∈ ds, d ≤ width) (hi : i < N) :
    (((packOffsets id ds <<< v) % 2 ^ N) |||
      ((packOffsets (width - ·) ds <<< v) >>> width)).testBit i = true ↔
      ∃ d ∈ ds, i = v + d ∨ v = i + d := by
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, testBit_packOffsets, id_eq]
  constructor
  · rintro (⟨hile, d, hmem, heq⟩ | ⟨hile, d, hmem, heq⟩)
    · exact ⟨d, hmem, Or.inl (by omega)⟩
    · have := hd d hmem
      exact ⟨d, hmem, Or.inr (by omega)⟩
  · rintro ⟨d, hmem, heq | heq⟩
    · exact Or.inl ⟨by omega, d, hmem, by omega⟩
    · have := hd d hmem
      exact Or.inr ⟨by omega, d, hmem, by omega⟩

private theorem natBit_clearNatAdj_above {N v x : Nat} (hv : v < N) (hx : N ≤ x)
    (m : Nat) (ds : List Nat) : natBit (clearNatAdj N v m ds) x = natBit m x := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    simp only [clearNatAdj, ih]
    split
    · rw [natBit_clearNatBit, decide_eq_true (show x ≠ v - d by omega), Bool.and_true]
      split
      · rw [natBit_clearNatBit, decide_eq_true (show x ≠ v + d by omega), Bool.and_true]
      · rfl
    · split
      · rw [natBit_clearNatBit, decide_eq_true (show x ≠ v + d by omega), Bool.and_true]
      · rfl

/-- The packed masks clear exactly the same bits as traversing the offset list. -/
theorem clearMaskedAdj_eq_clearNatAdj {width forward reflected N v m : Nat} {ds : List Nat}
    (hf : packOffsets id ds = forward)
    (hr : packOffsets (width - ·) ds = reflected)
    (hd : ∀ d ∈ ds, d ≤ width) (hv : v < N) :
    clearMaskedAdj width forward reflected N v m = clearNatAdj N v m ds := by
  subst forward
  subst reflected
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clearMaskedAdj, Nat.testBit_xor, Nat.testBit_and]
  change (natBit m i ^^ (natBit m i && _)) = natBit (clearNatAdj N v m ds) i
  by_cases hi : i < N
  · rw [natBit_clearNatAdj N v m ds i hi]
    have alignment := testBit_alignedOffsets (v := v) hd hi
    by_cases h : ∀ d ∈ ds, i ≠ v + d ∧ v ≠ i + d
    · have hnot : ¬ ∃ d ∈ ds, i = v + d ∨ v = i + d := by
        rintro ⟨d, hmem, heq | heq⟩
        · exact (h d hmem).1 heq
        · exact (h d hmem).2 heq
      rw [Bool.eq_false_iff.mpr (mt alignment.mp hnot), decide_eq_true h]
      cases natBit m i <;> rfl
    · have hex : ∃ d ∈ ds, i = v + d ∨ v = i + d := by
        simpa only [not_forall, not_imp, not_and_or, not_not, exists_prop] using h
      rw [alignment.mpr hex, decide_eq_false h]
      cases natBit m i <;> rfl
  · rw [natBit_clearNatAdj_above hv (Nat.le_of_not_lt hi)]
    have above : ((packOffsets id ds <<< v) % 2 ^ N).testBit i = false := by
      simp [hi]
    have below : ((packOffsets (width - ·) ds <<< v) >>> width).testBit i = false := by
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        decide_eq_true (show v ≤ width + i by omega), Bool.true_and]
      apply Bool.eq_false_iff.mpr
      intro hbit
      obtain ⟨d, hmem, heq⟩ := (testBit_packOffsets _ _ _).mp hbit
      have := hd d hmem
      omega
    rw [Nat.testBit_or, above, below]
    cases natBit m i <;> rfl

/-- Certificate replay using two fixed offset masks for branch updates. Leaf checks
continue to use the original clique checker and its supplied conflict mask. -/
@[expose] def checkNatCertWithMasks (width forward reflected N mask cand bound : Nat) :
    NatCert → Bool
  | .leaf [] => cand == 0
  | .leaf (c :: cs) => if cand == 0 then true else checkLeafList N mask bound cand c cs
  | .branch v inc exc =>
    if cand == 0 then true
    else if v < N && 1 ≤ bound then
      let candExc := clearNatBit cand v
      let candInc := clearMaskedAdj width forward reflected N v candExc
      checkNatCertWithMasks width forward reflected N mask candInc (bound - 1) inc &&
      checkNatCertWithMasks width forward reflected N mask candExc bound exc
    else false

/-- Replay with packed offsets agrees with the original verifier on every certificate. -/
theorem checkNatCertWithMasks_eq {width forward reflected N mask : Nat} {ds : List Nat}
    (hf : packOffsets id ds = forward) (hr : packOffsets (width - ·) ds = reflected)
    (hd : ∀ d ∈ ds, d ≤ width) (cand bound : Nat) (cert : NatCert) :
    checkNatCertWithMasks width forward reflected N mask cand bound cert =
      checkNatCert N ds mask cand bound cert := by
  induction cert generalizing cand bound with
  | leaf chunks => cases chunks <;> rfl
  | branch v inc exc ihInc ihExc =>
    simp only [checkNatCertWithMasks, checkNatCert]
    split
    · rfl
    · by_cases hv : v < N
      · simp only [clearMaskedAdj_eq_clearNatAdj hf hr hd hv, ihInc, ihExc]
      · simp [hv]

end ForbiddenDifferences
