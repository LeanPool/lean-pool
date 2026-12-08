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

import Mathlib.Data.Finset.Basic

/-!
# Bitmask Clique-Cover and Branch-and-Bound Certificate Verifier

This module implements and proves the soundness of a computable `UInt64` bitmask certificate
checker for upper bounds on the size of subsets `A ⊆ Finset.Icc 1 N` (`N ≤ 64`) avoiding a
given list `diffs : List ℕ` of positive differences.

Vertices `{1, ..., N}` are encoded as bit indices `{0, ..., N - 1}` inside a `UInt64` mask,
where the conflict graph connects `i ≠ j` whenever `|i - j| ∈ diffs`. A `UBCert` tree alternates
branching on a candidate vertex `v` (either including `v` and removing `v` and its conflict
neighbors, or excluding `v`) with clique-cover leaves in the conflict graph (`isCliqueMask`).
With `@[expose]` on the computable certificate definitions, the certificate checker reduces
directly via `decide` in the kernel under standard Lean axioms.

## Main declarations

* `ForbiddenDifferences.UBCert`: Inductive tree representation of a clique-cover and
  branch-and-bound upper-bound certificate.
* `ForbiddenDifferences.maskFromDiffs`, `maskFromDiffs_def`: Conflict-neighborhood `UInt64`
  bitmask from a list of forbidden differences.
* `ForbiddenDifferences.initMask`, `initMask_def`: Initial `UInt64` candidate bitmask for
  `{0, ..., N - 1}`.
* `ForbiddenDifferences.isCliqueMask`, `isCliqueMask_def`: Bitmask verifier checking that a
  set of vertices forms a clique in the conflict graph.
* `ForbiddenDifferences.checkUBCert`, `checkUBCert_def`: Recursive certificate checker
  combining branching and clique-cover leaf verification.
* `ForbiddenDifferences.card_le_of_checkUBCert`: Soundness theorem showing `A.card ≤ bound`
  for any `diffs`-difference-free `A ⊆ Finset.Icc 1 N` (`N ≤ 64`) certified by `checkUBCert`.
* `ForbiddenDifferences.example_ubCert_check`: In-file `decide`-verified example checking
  a branching certificate for `diffs = [2, 5]`, `N = 5`, `bound = 3`.

## Source correspondence

Formalizes the computational upper-bound certificate scheme underlying the maximum-clique and
branch-and-bound computations in the computational section of Christian Dean, Haley Havard,
Elizabeth Hawkins, Patch Heard, Andrew Lott, and Alex Rice, *Notes and computations on
forbidden differences* (`arXiv:2508.03650`).

## Formalization Notes

None.
-/

public section

namespace ForbiddenDifferences

/-- Branch-and-bound and clique-cover certificate tree for upper-bounding independent sets in
conflict graphs on at most `64` vertices. -/
inductive UBCert where
  | leaf (cliques : List UInt64)
  | branch (v : Nat) (inc exc : UBCert)
  deriving DecidableEq

/-- Conflict-neighborhood `UInt64` bitmask for vertex `i` induced by forbidden differences
`diffs`: bit `j < 64` is `1` iff `i < 64`, `i ≠ j`, and `(if i < j then j - i else i - j) ∈ diffs`.
-/
@[expose] def maskFromDiffs (diffs : List ℕ) (i : ℕ) : UInt64 :=
  if i < 64 then
    diffs.foldl (fun acc d =>
      if 0 < d && d < 64 then
        let acc1 := if i + d < 64 then acc ||| (1 <<< (i + d).toUInt64) else acc
        if d ≤ i then acc1 ||| (1 <<< (i - d).toUInt64) else acc1
      else acc) 0
  else 0

/-- Initial `UInt64` candidate bitmask with bits `0, 1, ..., min N 64 - 1` set to `1`. -/
@[expose] def initMask (N : ℕ) : UInt64 :=
  if N ≥ 64 then ~~~0 else (1 <<< N.toUInt64) - 1

/-- Returns `true` iff for all `i < 64` and `j < 64` with `i ≠ j`, whenever bits `i` and `j` of
`c` are both `1`, bit `j` of `adj i` is `1`. -/
@[expose] def isCliqueMask (adj : ℕ → UInt64) (c : UInt64) : Bool :=
  Fin.foldr 64 (fun i acc =>
    acc &&
      if ((c >>> i.val.toUInt64) &&& 1) == 1 then
        ((c &&& ~~~(1 <<< i.val.toUInt64)) &&& ~~~(adj i.val)) == 0
      else true) true

/-- Checks that `cert` certifies that every independent set in the conflict graph `adj` contained
in the bitmask `cand` has cardinality at most `bound`. -/
@[expose] def checkUBCert (adj : ℕ → UInt64) (cand : UInt64) (bound : ℕ) : UBCert → Bool
  | .leaf cliques =>
      cliques.all (isCliqueMask adj) &&
        ((cand &&& ~~~(cliques.foldl (· ||| ·) 0)) == 0) &&
        decide (cliques.length ≤ bound)
  | .branch v inc exc =>
      decide (v < 64) &&
        (((cand >>> v.toUInt64) &&& 1) == 1) &&
        decide (1 ≤ bound) &&
        checkUBCert adj ((cand &&& ~~~(1 <<< v.toUInt64)) &&& ~~~(adj v)) (bound - 1) inc &&
        checkUBCert adj (cand &&& ~~~(1 <<< v.toUInt64)) bound exc

/-- Definitional unfolding of `maskFromDiffs`. -/
theorem maskFromDiffs_def (diffs : List ℕ) (i : ℕ) :
    maskFromDiffs diffs i =
      if i < 64 then
        diffs.foldl (fun acc d =>
          if 0 < d && d < 64 then
            let acc1 := if i + d < 64 then acc ||| (1 <<< (i + d).toUInt64) else acc
            if d ≤ i then acc1 ||| (1 <<< (i - d).toUInt64) else acc1
          else acc) 0
      else 0 :=
  rfl

/-- Definitional unfolding of `initMask`. -/
theorem initMask_def (N : ℕ) :
    initMask N = if N ≥ 64 then ~~~(0 : UInt64) else ((1 : UInt64) <<< N.toUInt64) - 1 :=
  rfl

/-- Definitional unfolding of `isCliqueMask`. -/
theorem isCliqueMask_def (adj : ℕ → UInt64) (c : UInt64) :
    isCliqueMask adj c =
      Fin.foldr 64 (fun i acc =>
        acc &&
          if ((c >>> i.val.toUInt64) &&& 1) == 1 then
            ((c &&& ~~~(1 <<< i.val.toUInt64)) &&& ~~~(adj i.val)) == 0
          else true) true :=
  rfl

/-- Definitional unfolding of `checkUBCert`. -/
theorem checkUBCert_def (adj : ℕ → UInt64) (cand : UInt64) (bound : ℕ) (cert : UBCert) :
    checkUBCert adj cand bound cert =
      match cert with
      | UBCert.leaf cliques =>
          cliques.all (isCliqueMask adj) &&
            ((cand &&& ~~~(cliques.foldl (· ||| ·) 0)) == 0) &&
            decide (cliques.length ≤ bound)
      | UBCert.branch v inc exc =>
          decide (v < 64) &&
            (((cand >>> v.toUInt64) &&& 1) == 1) &&
            decide (1 ≤ bound) &&
            checkUBCert adj ((cand &&& ~~~(1 <<< v.toUInt64)) &&& ~~~(adj v)) (bound - 1) inc &&
            checkUBCert adj (cand &&& ~~~(1 <<< v.toUInt64)) bound exc := by
  cases cert with
  | leaf cliques => rfl
  | branch v inc exc => rfl

private theorem uint64_eq_zero_iff (x : UInt64) :
    (x == 0) = true ↔ ∀ j < 64, x.toBitVec.getLsbD j = false := by
  rw [beq_iff_eq, ← UInt64.toBitVec_inj]
  change x.toBitVec = 0#64 ↔ _
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h j hj
    simpa using h j hj
  · intro h j hj
    simpa using h j hj

private theorem mod_64_toBitVec_toNat {i : ℕ} (hi : i < 64) :
    (i.toUInt64.toBitVec % 64).toNat = i := by
  have hi64 : i < UInt64.size := lt_trans hi (by decide)
  have h1 : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' hi64
  change (i.toUInt64.toBitVec % (64#64)).toNat = i
  rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, h1]
  simp [Nat.mod_eq_of_lt hi]

private theorem getLsbD_shiftLeft_one {i j : ℕ} (hi : i < 64) :
    ((1 : UInt64) <<< i.toUInt64).toBitVec.getLsbD j =
      (decide (j < 64) && decide (j = i)) := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', mod_64_toBitVec_toNat hi,
    BitVec.getLsbD_shiftLeft]
  change (decide (j < 64) && !decide (j < i) && (1#64).getLsbD (j - i)) = _
  rw [BitVec.getLsbD_one]
  by_cases hj : j < 64 <;> by_cases hij : j = i <;> simp [hj, hij]; omega

private theorem bit_test_eq_true_iff (x : UInt64) {i : ℕ} (hi : i < 64) :
    (((x >>> i.toUInt64) &&& 1) == 1) = true ↔ x.toBitVec.getLsbD i = true := by
  rw [beq_iff_eq, ← UInt64.toBitVec_inj]
  change ((x >>> i.toUInt64) &&& 1).toBitVec = 1#64 ↔ _
  rw [BitVec.eq_of_getLsbD_eq_iff]
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and,
    BitVec.ushiftRight_eq', mod_64_toBitVec_toNat hi, BitVec.getLsbD_ushiftRight]
  change (∀ j < 64, (x.toBitVec.getLsbD (i + j) && (1#64).getLsbD j) = (1#64).getLsbD j) ↔ _
  constructor
  · intro h
    simpa using h 0 (by decide)
  · intro h j _
    by_cases hj : j = 0
    · subst hj; simp [h]
    · simp [BitVec.getLsbD_one, hj]

private theorem getLsbD_list_foldl_or (l : List UInt64) (acc : UInt64) (j : ℕ) :
    (l.foldl (· ||| ·) acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j || l.any (fun c => c.toBitVec.getLsbD j)) := by
  induction l generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, UInt64.toBitVec_or, BitVec.getLsbD_or,
      Bool.or_assoc]

private theorem fin_foldr_and (n : ℕ) (p : Fin n → Bool) :
    Fin.foldr n (fun i acc => acc && p i) true = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldr_succ, Bool.and_eq_true, ih, Fin.forall_fin_succ, and_comm]

private theorem getLsbD_add_diff (i j d : ℕ) (hj : j < 64) (acc : UInt64) :
    (if i + d < 64 then acc ||| (1 <<< (i + d).toUInt64) else acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j || decide (i + d = j)) := by
  by_cases h1 : i + d < 64
  · rw [ite_eq_left h1, UInt64.toBitVec_or, BitVec.getLsbD_or, getLsbD_shiftLeft_one h1]
    simp [hj, eq_comm]
  · rw [ite_eq_right h1]
    have hne : i + d ≠ j := by omega
    simp [hne]

private theorem getLsbD_sub_diff (i j d : ℕ) (hi : i < 64) (hj : j < 64) (acc : UInt64) :
    (if d ≤ i then acc ||| (1 <<< (i - d).toUInt64) else acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j || decide (d ≤ i ∧ i - d = j)) := by
  by_cases h2 : d ≤ i
  · rw [ite_eq_left h2, UInt64.toBitVec_or, BitVec.getLsbD_or,
      getLsbD_shiftLeft_one (show i - d < 64 by omega)]
    simp [hj, h2, eq_comm]
  · rw [ite_eq_right h2]
    simp [h2]

private theorem getLsbD_maskFromDiffs_one (i j d : ℕ) (hi : i < 64) (hj : j < 64)
    (acc : UInt64) :
    (if 0 < d && d < 64 then
      let acc1 := if i + d < 64 then acc ||| (1 <<< (i + d).toUInt64) else acc
      if d ≤ i then acc1 ||| (1 <<< (i - d).toUInt64) else acc1
    else acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j ||
        decide (i ≠ j ∧ (if i < j then j - i else i - j) = d)) := by
  by_cases hd : 0 < d ∧ d < 64
  · rw [ite_eq_left (by simp [hd])]
    rw [getLsbD_sub_diff i j d hi hj, getLsbD_add_diff i j d hj, Bool.or_assoc]
    congr 1
    by_cases hA : i + d = j <;> by_cases hB : d ≤ i ∧ i - d = j <;>
      by_cases hij : i = j <;> by_cases hlt : i < j <;>
      simp [hA, hB, hij, hlt] <;> omega
  · rw [ite_eq_right (by simp [hd])]
    cases acc.toBitVec.getLsbD j
    · rw [Bool.false_or, eq_comm, decide_eq_false_iff_not]
      intro ⟨hij, hdeq⟩
      by_cases hlt : i < j
      · rw [ite_eq_left hlt] at hdeq; omega
      · rw [ite_eq_right hlt] at hdeq; omega
    · simp

private theorem getLsbD_maskFromDiffs_step (diffs : List ℕ) (i j : ℕ)
    (hi : i < 64) (hj : j < 64) (acc : UInt64) :
    (diffs.foldl (fun acc d =>
      if 0 < d && d < 64 then
        let acc1 := if i + d < 64 then acc ||| (1 <<< (i + d).toUInt64) else acc
        if d ≤ i then acc1 ||| (1 <<< (i - d).toUInt64) else acc1
      else acc) acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j ||
        decide (i ≠ j ∧ (if i < j then j - i else i - j) ∈ diffs)) := by
  induction diffs generalizing acc with
  | nil => simp
  | cons d rest ih =>
    simp only [List.foldl_cons, ih, getLsbD_maskFromDiffs_one i j d hi hj acc, List.mem_cons]
    by_cases hij : i = j <;>
      by_cases hdeq : (if i < j then j - i else i - j) = d <;>
      by_cases hrest : (if i < j then j - i else i - j) ∈ rest <;>
      simp [hij, hdeq, hrest]

/-- Characterization of bit `j < 64` of `maskFromDiffs diffs i`. -/
theorem getLsbD_maskFromDiffs (diffs : List ℕ) (i j : ℕ) (hj : j < 64) :
    (maskFromDiffs diffs i).toBitVec.getLsbD j =
      decide (i < 64 ∧ i ≠ j ∧ (if i < j then j - i else i - j) ∈ diffs) := by
  unfold maskFromDiffs
  by_cases hi : i < 64
  · rw [ite_eq_left hi, getLsbD_maskFromDiffs_step diffs i j hi hj 0]
    simp [hi]
  · rw [ite_eq_right hi]
    simp [hi]

/-- Characterization of bit `j < 64` of `initMask N`. -/
theorem getLsbD_initMask (N j : ℕ) (hj : j < 64) :
    (initMask N).toBitVec.getLsbD j = decide (j < N) := by
  unfold initMask
  by_cases hN : N ≥ 64
  · rw [ite_eq_left hN, UInt64.toBitVec_not, BitVec.getLsbD_not]
    simp [hj, show j < N by omega]
  · rw [ite_eq_right hN]
    have hNlt : N < 64 := Nat.lt_of_not_le hN
    have h2N : 2 ^ N < UInt64.size := Nat.pow_lt_pow_right (by decide) hNlt
    have hshiftNat : ((1 : UInt64) <<< N.toUInt64).toNat = 2 ^ N := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (lt_trans hNlt (by decide)),
        Nat.mod_eq_of_lt hNlt]
      change (1 <<< N) % UInt64.size = 2 ^ N
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt h2N]
    have hle : (1 : UInt64) ≤ (1 : UInt64) <<< N.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, hshiftNat]
      exact Nat.one_le_two_pow
    have hsub : (((1 : UInt64) <<< N.toUInt64) - 1).toNat = 2 ^ N - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ hle, hshiftNat]
      rfl
    change (((1 : UInt64) <<< N.toUInt64) - 1).toBitVec.getLsbD j = decide (j < N)
    rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec, hsub, Nat.testBit_two_pow_sub_one]

/-- Characterization of `isCliqueMask adj c = true` in terms of `getLsbD`. -/
theorem isCliqueMask_eq_true_iff (adj : ℕ → UInt64) (c : UInt64) :
    isCliqueMask adj c = true ↔
      ∀ i < 64, ∀ j < 64, i ≠ j →
        c.toBitVec.getLsbD i = true →
        c.toBitVec.getLsbD j = true →
        (adj i).toBitVec.getLsbD j = true := by
  unfold isCliqueMask
  rw [fin_foldr_and]
  constructor
  · intro h i hi j hj hij hci hcj
    have hfi := h ⟨i, hi⟩
    have hbit : (((c >>> i.toUInt64) &&& 1) == 1) = true :=
      (bit_test_eq_true_iff c hi).2 hci
    rw [ite_eq_left hbit, uint64_eq_zero_iff] at hfi
    have hfj := hfi j hj
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
      BitVec.getLsbD_not, hj, decide_true, Bool.true_and, getLsbD_shiftLeft_one hi,
      hcj, Ne.symm hij, decide_false, Bool.not_false, Bool.true_and] at hfj
    simpa using hfj
  · intro h ⟨i, hi⟩
    by_cases hci : c.toBitVec.getLsbD i = true
    · have hbit : (((c >>> i.toUInt64) &&& 1) == 1) = true :=
        (bit_test_eq_true_iff c hi).2 hci
      rw [ite_eq_left hbit, uint64_eq_zero_iff]
      intro j hj
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, hj, decide_true, Bool.true_and, getLsbD_shiftLeft_one hi]
      by_cases hcj : c.toBitVec.getLsbD j = true
      · by_cases hij : j = i
        · simp [hij]
        · have hadj := h i hi j hj (Ne.symm hij) hci hcj
          simp [hcj, hij, hadj]
      · simp [hcj]
    · have hbit : ¬ ((((c >>> i.toUInt64) &&& 1) == 1) = true) := by
        simpa [bit_test_eq_true_iff c hi] using hci
      rw [ite_eq_right hbit]

private theorem card_le_of_clique_cover {adj : ℕ → UInt64} {cliques : List UInt64}
    {S : Finset (Fin 64)}
    (hcliques : ∀ c ∈ cliques, isCliqueMask adj c = true)
    (hcover : ∀ i ∈ S, ∃ c ∈ cliques, c.toBitVec.getLsbD i.val = true)
    (hindep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (adj i.val).toBitVec.getLsbD j.val = false) :
    S.card ≤ cliques.length := by
  induction cliques generalizing S with
  | nil =>
    have hS : S = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨c, hc, _⟩ := hcover i hi
      simp at hc
    simp [hS]
  | cons c rest ih =>
    have hcClique : isCliqueMask adj c = true := hcliques c (by simp)
    rw [isCliqueMask_eq_true_iff] at hcClique
    let S1 := S.filter (fun i => c.toBitVec.getLsbD i.val)
    let S2 := S.filter (fun i => !c.toBitVec.getLsbD i.val)
    have hsplit : S1.card + S2.card = S.card := by
      simpa [S1, S2] using Finset.card_filter_add_card_filter_not
        (s := S) (p := fun i : Fin 64 => c.toBitVec.getLsbD i.val = true)
    have hS1 : S1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter, S1] at hi hj
      by_contra hij
      have hadj := hcClique i.val i.isLt j.val j.isLt
        (fun hval => hij (Fin.ext hval)) hi.2 hj.2
      have hfalse := hindep i hi.1 j hj.1 hij
      rw [hadj] at hfalse
      contradiction
    have hS2 : S2.card ≤ rest.length := by
      apply ih
      · intro c' hc'
        exact hcliques c' (by simp [hc'])
      · intro i hi
        simp only [Finset.mem_filter, Bool.not_eq_true', S2] at hi
        obtain ⟨c', hc', hbit⟩ := hcover i hi.1
        rcases List.mem_cons.mp hc' with rfl | hc'rest
        · rw [hi.2] at hbit
          contradiction
        · exact ⟨c', hc'rest, hbit⟩
      · intro i hi j hj hij
        simp only [Finset.mem_filter, S2] at hi hj
        exact hindep i hi.1 j hj.1 hij
    simp only [List.length_cons]
    omega

private theorem card_le_of_checkUBCert_fin {adj : ℕ → UInt64} {cand : UInt64}
    {bound : ℕ} {cert : UBCert} {S : Finset (Fin 64)}
    (hcand : ∀ i ∈ S, cand.toBitVec.getLsbD i.val = true)
    (hindep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (adj i.val).toBitVec.getLsbD j.val = false)
    (hcert : checkUBCert adj cand bound cert = true) :
    S.card ≤ bound := by
  induction cert generalizing cand bound S with
  | leaf cliques =>
    simp only [checkUBCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
    rcases hcert with ⟨⟨hcliques, hcov⟩, hlen⟩
    rw [uint64_eq_zero_iff] at hcov
    have hcover : ∀ i ∈ S, ∃ c ∈ cliques, c.toBitVec.getLsbD i.val = true := by
      intro i hi
      have hfi := hcov i.val i.isLt
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and, hcand i hi,
        getLsbD_list_foldl_or] at hfi
      have hany : cliques.any (fun c => c.toBitVec.getLsbD i.val) = true := by
        simpa using hfi
      rw [List.any_eq_true] at hany
      exact hany
    exact le_trans (card_le_of_clique_cover hcliques hcover hindep) hlen
  | branch v inc exc ihInc ihExc =>
    simp only [checkUBCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨hv, _⟩, hb⟩, hinc⟩, hexc⟩
    let vFin : Fin 64 := ⟨v, hv⟩
    by_cases hvS : vFin ∈ S
    · have hcard : (S.erase vFin).card + 1 = S.card := Finset.card_erase_add_one hvS
      have hincCard : (S.erase vFin).card ≤ bound - 1 := by
        apply ihInc _ _ hinc
        · intro j hj
          have hjS : j ∈ S := Finset.mem_of_mem_erase hj
          have hjne : j ≠ vFin := Finset.ne_of_mem_erase hj
          have hjval : j.val ≠ v := fun hval => hjne (Fin.ext hval)
          have hnoedge : (adj v).toBitVec[j.val] = false := by
            simpa [← BitVec.getLsbD_eq_getElem] using hindep vFin hvS j hjS hjne.symm
          simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
            BitVec.getLsbD_not, j.isLt, decide_true, Bool.true_and]
          rw [getLsbD_shiftLeft_one hv]
          simp [j.isLt, hcand j hjS, hjval, hnoedge]
        · intro i hi j hj hij
          exact hindep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      omega
    · apply ihExc _ _ hexc
      · intro j hj
        have hjne : j ≠ vFin := fun h => hvS (h ▸ hj)
        have hjval : j.val ≠ v := fun hval => hjne (Fin.ext hval)
        simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
          BitVec.getLsbD_not, j.isLt, decide_true, Bool.true_and]
        rw [getLsbD_shiftLeft_one hv]
        simp [j.isLt, hcand j hj, hjval]
      · exact hindep

/-- Soundness of `checkUBCert`: if `A ⊆ Finset.Icc 1 N` (`N ≤ 64`) avoids every difference in
`diffs` and `checkUBCert (maskFromDiffs diffs) (initMask N) bound cert = true`, then
`A.card ≤ bound`. -/
theorem card_le_of_checkUBCert {diffs : List ℕ} {N bound : ℕ} {cert : UBCert}
    {A : Finset ℕ} (hN : N ≤ 64)
    (hsub : A ⊆ Finset.Icc 1 N)
    (hfree : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ d ∈ diffs, (a : ℤ) - (b : ℤ) ≠ (d : ℤ))
    (hcert : checkUBCert (maskFromDiffs diffs) (initMask N) bound cert = true) :
    A.card ≤ bound := by
  let f : ℕ → Fin 64 := fun a => ⟨(a - 1) % 64, Nat.mod_lt _ (by decide)⟩
  let S : Finset (Fin 64) := A.image f
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := fun a ha => Finset.mem_Icc.mp (hsub ha)
  have hfval : ∀ a ∈ A, (f a).val = a - 1 := by
    intro a ha
    obtain ⟨ha1, haN⟩ := hmem a ha
    exact Nat.mod_eq_of_lt (by omega)
  have hinj : Set.InjOn f A := by
    intro a ha b hb hab
    obtain ⟨ha1, haN⟩ := hmem a ha
    obtain ⟨hb1, hbN⟩ := hmem b hb
    have hveq : (f a).val = (f b).val := congrArg Fin.val hab
    rw [hfval a ha, hfval b hb] at hveq
    omega
  have hcard : S.card = A.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply card_le_of_checkUBCert_fin _ _ hcert
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    obtain ⟨ha1, haN⟩ := hmem a ha
    rw [getLsbD_initMask N (f a).val (f a).isLt, hfval a ha]
    simp [show a - 1 < N by omega]
  · intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
    obtain ⟨ha1, haN⟩ := hmem a ha
    obtain ⟨hb1, hbN⟩ := hmem b hb
    rw [getLsbD_maskFromDiffs diffs (f a).val (f b).val (f b).isLt]
    rw [hfval a ha, hfval b hb]
    simp only [decide_eq_false_iff_not, not_and]
    intro _ hne hd
    by_cases hab : a - 1 < b - 1
    · rw [ite_eq_left hab] at hd
      exact hfree b hb a ha (by omega) ((b - 1) - (a - 1)) hd (by omega)
    · rw [ite_eq_right hab] at hd
      exact hfree a ha b hb (by omega) ((a - 1) - (b - 1)) hd (by omega)

/-- Kernel-verified branching and clique-cover certificate check showing that every subset of
`Finset.Icc 1 5` avoiding differences `2` and `5` has cardinality at most `3`. -/
theorem example_ubCert_check :
    checkUBCert (maskFromDiffs [2, 5]) (initMask 5) 3
      (.branch 2 (.leaf [10]) (.leaf [1, 10, 16])) = true := by
  decide

/-- Application of `card_le_of_checkUBCert` to `example_ubCert_check`. -/
theorem example_bound_five {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 5)
    (hfree : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ d ∈ ([2, 5] : List ℕ), (a : ℤ) - (b : ℤ) ≠ (d : ℤ)) :
    A.card ≤ 3 :=
  card_le_of_checkUBCert (by omega) hsub hfree example_ubCert_check

end ForbiddenDifferences
