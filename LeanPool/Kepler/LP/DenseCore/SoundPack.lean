/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.DenseCore.SoundTree

/-!
# Sound Pack

Kepler.Text.LP.DenseCore.SoundPack — Pure-Init bit-packing & list-equivalence
  lemmas for `DenseCore.Core` v2 (`buildDenseCache` fast helpers).

  Zero Mathlib geometry imports; compiles in ~3s.
  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.LP.DenseCore.Sound

open Kepler.Text.LP.DenseCore.Core

/-! ## §1 Pure Bit-Vector & Byte/Word32 Packing Helpers -/

theorem pairKey_inj {a1 b1 a2 b2 : Nat} (ha1 : a1 < 32) (ha2 : a2 < 32)
    (heq : pairKey a1 b1 = pairKey a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold pairKey at heq; simp only [nat_add_eq, nat_mul_eq] at heq; omega

theorem canonPair_spec (d : Nat × Nat) :
    ((canonPair d).1 = d.1 ∧ (canonPair d).2 = d.2) ∨
    ((canonPair d).1 = d.2 ∧ (canonPair d).2 = d.1) := by
  unfold canonPair; split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem canonPair_le (d : Nat × Nat) : (canonPair d).1 ≤ (canonPair d).2 := by
  unfold canonPair
  by_cases hle : Nat.ble d.1 d.2 = true
  · rw [ite_eq_left hle]; exact Nat.ble_eq.mp hle
  · rw [ite_eq_right hle]; dsimp only
    have : ¬(d.1 ≤ d.2) := fun h => hle (Nat.ble_eq.mpr h)
    omega

theorem canonPair_bounds {d : Nat × Nat} (hd : d.1 < 32 ∧ d.2 < 32) :
    (canonPair d).1 < 32 ∧ (canonPair d).2 < 32 := by
  rcases canonPair_spec d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

theorem canonPair_eq_iff {u v : Nat} {e : Nat × Nat} (he : e.1 ≤ e.2) :
    canonPair (u, v) = e ↔ (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
  constructor
  · intro h; rcases canonPair_spec (u, v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by simpa [h] using h1.symm, by simpa [h] using h2.symm⟩
    · right; exact ⟨by simpa [h] using h2.symm, by simpa [h] using h1.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · unfold canonPair; dsimp only; rw [ite_eq_left (Nat.ble_eq.mpr he)]
    · unfold canonPair; dsimp only
      by_cases hle : Nat.ble e.2 e.1 = true
      · rw [ite_eq_left hle]; have := Nat.ble_eq.mp hle; exact Prod.ext (by omega) (by omega)
      · rw [ite_eq_right hle]

/-- 8-bit packed array read at slot `k`. -/
def getByte (n k : Nat) : Nat := Nat.land (Nat.shiftRight n (Nat.shiftLeft k 3)) 255

theorem getByte_zero (k : Nat) : getByte 0 k = 0 := by
  unfold getByte; simp

private theorem testBit_getByte (n k b : Nat) :
    (getByte n k).testBit b = (decide (b < 8) && n.testBit (8 * k + b)) := by
  unfold getByte
  rw [nat_land_eq, nat_shr_eq, nat_shl_eq, Nat.testBit_and, Nat.testBit_shiftRight]
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := by norm_num
  rw [h255, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  have hsh : k <<< 3 = 8 * k := by rw [Nat.shiftLeft_eq]; omega
  rw [hsh]

theorem getByte_lor_shift {n k v : Nat} (hv : v < 256)
    (hzero : getByte n k = 0 ∨ getByte n k = v) (j : Nat) :
    getByte (Nat.lor n (Nat.shiftLeft v (Nat.shiftLeft k 3))) j =
      if j = k then v else getByte n j := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_getByte, nat_lor_eq, nat_shl_eq, nat_shl_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hsh : k <<< 3 = 8 * k := by rw [Nat.shiftLeft_eq]; omega
  rw [hsh]
  by_cases hb : b < 8
  · simp only [decide_eq_true hb, Bool.true_and]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      have hsub : 8 * j + b - 8 * j = b := by omega
      rw [decide_eq_true (by omega : 8 * j ≤ 8 * j + b), Bool.true_and, hsub]
      rcases hzero with hz | heq
      · have hnb : n.testBit (8 * j + b) = false := by
          have := congrArg (fun x => x.testBit b) hz
          rw [testBit_getByte, decide_eq_true hb, Bool.true_and] at this
          simpa using this
        rw [hnb, Bool.false_or]
      · have hnb : n.testBit (8 * j + b) = v.testBit b := by
          have := congrArg (fun x => x.testBit b) heq
          rw [testBit_getByte, decide_eq_true hb, Bool.true_and] at this
          exact this
        rw [hnb, Bool.or_self]
    · rw [ite_eq_right hjk, testBit_getByte, decide_eq_true hb, Bool.true_and]
      have hv0 : (decide (8 * k ≤ 8 * j + b) && v.testBit (8 * j + b - 8 * k)) = false := by
        by_cases hle : 8 * k ≤ 8 * j + b
        · rw [decide_eq_true hle, Bool.true_and]
          have h8 : 8 ≤ 8 * j + b - 8 * k := by omega
          have hlt : v < 2 ^ (8 * j + b - 8 * k) := lt_of_lt_of_le (show v < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by omega) h8)
          exact Nat.testBit_lt_two_pow hlt
        · rw [decide_eq_false hle, Bool.false_and]
      rw [hv0, Bool.or_false]
  · simp only [decide_eq_false hb, Bool.false_and]
    by_cases hjk : j = k
    · rw [ite_eq_left hjk]
      symm
      exact Nat.testBit_lt_two_pow (calc v < 256 := hv
        _ = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega))
    · rw [ite_eq_right hjk, testBit_getByte, decide_eq_false hb, Bool.false_and]

/-- 32-bit packed array read at slot `k`. -/
def getWord32 (n k : Nat) : Nat := Nat.land (Nat.shiftRight n (Nat.shiftLeft k 5)) 4294967295

theorem getWord32_zero (k : Nat) : getWord32 0 k = 0 := by
  unfold getWord32; simp

private theorem testBit_getWord32 (n k b : Nat) :
    (getWord32 n k).testBit b = (decide (b < 32) && n.testBit (32 * k + b)) := by
  unfold getWord32
  rw [nat_land_eq, nat_shr_eq, nat_shl_eq, Nat.testBit_and, Nat.testBit_shiftRight]
  have hm : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
  rw [hm, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  have hsh : k <<< 5 = 32 * k := by rw [Nat.shiftLeft_eq]; omega
  rw [hsh]

theorem getWord32_eq_div_mod (n k : Nat) :
    getWord32 n k = (n / (2 ^ 32) ^ k) % 2 ^ 32 := by
  unfold getWord32
  rw [nat_land_eq, nat_shr_eq, nat_shl_eq, show (4294967295 : Nat) = 2 ^ 32 - 1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      show k <<< 5 = 32 * k by rw [Nat.shiftLeft_eq]; omega, Nat.pow_mul]

theorem getWord32_add_shift {n k w : Nat} (hw : w < 2 ^ 32) (hzero : getWord32 n k = 0) (j : Nat) :
    getWord32 (Nat.add n (Nat.shiftLeft w (Nat.shiftLeft k 5))) j =
      if j = k then w else getWord32 n j := by
  have hB : 0 < (2 ^ 32 : Nat) := by positivity
  have hpow_pos : ∀ m, 0 < (2 ^ 32 : Nat) ^ m := fun m => Nat.pow_pos hB
  rw [getWord32_eq_div_mod] at hzero
  rw [getWord32_eq_div_mod, getWord32_eq_div_mod]
  have hadd : Nat.add n (Nat.shiftLeft w (Nat.shiftLeft k 5)) = n + w * (2 ^ 32) ^ k := by
    rw [nat_add_eq, nat_shl_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        show k * 2 ^ 5 = 32 * k by omega, Nat.pow_mul]
  rw [hadd]
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left rfl, Nat.add_mul_div_right _ _ (hpow_pos j)]
    conv_lhs => rw [← Nat.div_add_mod (n / (2 ^ 32) ^ j) (2 ^ 32)]
    rw [hzero, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  · rw [ite_eq_right hjk]
    by_cases hlt : j < k
    · have hpow : (2 ^ 32 : Nat) ^ k = (2 ^ 32) ^ j * ((2 ^ 32) ^ (k - j - 1) * 2 ^ 32) := by
        rw [← Nat.pow_succ, ← Nat.pow_add, show j + (k - j - 1 + 1) = k by omega]
      have hmul : w * (2 ^ 32 : Nat) ^ k = (w * (2 ^ 32) ^ (k - j - 1) * 2 ^ 32) * (2 ^ 32) ^ j :=
        by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ (hpow_pos j)]; exact Nat.add_mul_mod_self_right _ _ _
    · have hgt : k < j := by omega
      have hpow : (2 ^ 32 : Nat) ^ j = (2 ^ 32) ^ k * 2 ^ 32 * (2 ^ 32) ^ (j - k - 1) := by
        rw [← Nat.pow_succ, ← Nat.pow_add, show k + 1 + (j - k - 1) = j by omega]
      simp only [hpow, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ (hpow_pos k)]
      have hdiv : (n / (2 ^ 32) ^ k + w) / 2 ^ 32 = (n / (2 ^ 32) ^ k) / 2 ^ 32 := by
        conv_lhs => rw [← Nat.div_add_mod (n / (2 ^ 32) ^ k) (2 ^ 32)]
        rw [hzero, Nat.add_zero, Nat.mul_add_div hB, Nat.div_eq_of_lt hw, Nat.add_zero]
      rw [hdiv]

/-! ## §2 `elementsOfFacesFast` Exact Equality to `elementsOfFaces` -/

private theorem flattenRev_eq (fs : List (List Nat)) (acc : List Nat) :
    flattenRev fs acc = fs.flatten.reverse ++ acc := by
  induction fs generalizing acc with
  | nil => simp [flattenRev]
  | cons f rest ih =>
    unfold flattenRev
    rw [ih, List.reverseAux_eq_append, List.flatten_cons, List.reverse_append, List.append_assoc];
      rfl

private theorem elementsGo_append_singleton (l : List Nat) (x : Nat) :
    Core.elementsGo (l ++ [x]) = (Core.elementsGo l).filter (fun y => y != x) ++ [x] := by
  induction l with
  | nil => simp [Core.elementsGo]
  | cons a tl ih =>
    simp only [List.cons_append, Core.elementsGo]
    by_cases hax : a = x
    · subst hax
      have hc1 : (tl ++ [a]).contains a = true := List.contains_iff_mem.mpr (by simp)
      rw [ite_eq_left hc1, ih]
      by_cases hc2 : tl.contains a = true
      · rw [ite_eq_left hc2]
      · rw [ite_eq_right hc2]; simp
    · have hiff : (tl ++ [x]).contains a = tl.contains a := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
        simp [hax]
      rw [hiff]
      by_cases hc : tl.contains a = true
      · rw [ite_eq_left hc, ite_eq_left hc, ih]
      · rw [ite_eq_right hc, ite_eq_right hc, ih]; simp [hax]

private theorem elementsGoFast_eq :
    ∀ (l : List Nat) (seen : Nat) (acc : List Nat),
      elementsGoFast l seen acc =
        (Core.elementsGo l.reverse).filter (fun y => !bitTest seen y) ++ acc
  | [], seen, acc => by simp [elementsGoFast, Core.elementsGo]
  | x :: xs, seen, acc => by
    unfold elementsGoFast; dsimp only
    have hbit : (!Nat.beq (Nat.land seen (Nat.shiftLeft 1 x)) 0) = bitTest seen x := rfl
    rw [hbit]
    by_cases hs : bitTest seen x = true
    · rw [ite_eq_left hs, elementsGoFast_eq xs seen acc]
      simp only [List.reverse_cons, elementsGo_append_singleton, List.filter_append,
                 List.filter_cons, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 List.filter_nil, List.append_nil, List.filter_filter]
      congr 1; apply List.filter_congr
      intro y _
      by_cases hyx : y = x
      · subst hyx; simp [hs]
      · simp [hyx]
    · rw [ite_eq_right hs]
      have hlor : Nat.lor seen (Nat.shiftLeft 1 x) = setBit seen x := rfl
      rw [hlor, elementsGoFast_eq xs (setBit seen x) (x :: acc)]
      simp only [List.reverse_cons, elementsGo_append_singleton, List.filter_append,
                 List.filter_cons, hs, Bool.not_false, ↓reduceIte, List.filter_nil,
                 List.filter_filter, List.append_assoc, List.singleton_append]
      congr 1; apply List.filter_congr
      intro y _
      by_cases hyx : y = x
      · subst hyx; have hbt : bitTest (setBit seen y) y = true := (bitTest_setBit _ _ _).mpr (Or.inr
        rfl); simp [hbt]
      · have hne_b : (y != x) = true := bne_iff_ne.mpr hyx
        rw [hne_b, Bool.and_true]; congr 1; rw [Bool.eq_iff_iff]; simp [bitTest_setBit, hyx]

theorem elementsOfFacesFast_eq (faces : List (List Nat)) :
    elementsOfFacesFast faces = Core.elementsOfFaces faces := by
  unfold elementsOfFacesFast Core.elementsOfFaces
  rw [flattenRev_eq, List.append_nil, elementsGoFast_eq, List.reverse_reverse, List.append_nil]
  have hfilt : ∀ (l : List Nat), l.filter (fun y => !bitTest 0 y) = l := fun l =>
    List.filter_eq_self.mpr (fun y _ => by simp [bitTest_zero])
  exact hfilt _

/-! ## §3 `buildRawDartsAll`, `checkNodupDartsNat`, `dedupEdgesAndIdx`, `buildNodeIdxAndMask` -/

theorem buildRawDartsFace_go_length (fi flen startIdx : Nat) (first : Nat × Nat) :
    ∀ (l : List (Nat × Nat)) (prev : Nat × Nat) (prevDi di : Nat),
      (buildRawDartsFace.go fi flen startIdx first prev prevDi di l).length = l.length
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | d :: nxt :: rest, prev, prevDi, di => by
      simp only [buildRawDartsFace.go, List.length_cons]
      exact congrArg (· + 1) (buildRawDartsFace_go_length fi flen startIdx first (nxt :: rest) d di
        (Nat.add di 1))

private theorem getLastD_cons_eq {α : Type*} (a : α) (tl : List α) :
    (a :: tl).getLastD a = (a :: tl)[(a :: tl).length - 1]'(by simp) := by
  induction tl generalizing a with
  | nil => rfl
  | cons b rest ih => simpa [List.getLastD, List.getLast] using ih b

theorem buildRawDartsFace_go_spec (fi flen startIdx : Nat) (first : Nat × Nat) (prs : List (Nat ×
  Nat))
    (hflen : flen = prs.length) :
    ∀ (l : List (Nat × Nat)) (prev : Nat × Nat) (off prevDi di : Nat)
      (hlen : off + l.length = prs.length),
      di = startIdx + off →
      (∀ (_ : l ≠ []), prevDi = startIdx + (off + prs.length - 1) % prs.length) →
      (∀ k (hk : k < l.length), l[k] = prs[off + k]'(by omega)) →
      (∀ (_ : l ≠ []), prev = prs.getD ((off + prs.length - 1) % prs.length) (prs[off]'(by
        have := List.length_pos_iff.mpr (by assumption); omega))) →
      (∀ (hp : prs ≠ []), first = prs[0]'(List.length_pos_iff.mpr hp)) →
      (buildRawDartsFace.go fi flen startIdx first prev prevDi di l).length = l.length ∧
      ∀ (k : Nat) (hk : k < l.length),
        let rd := (buildRawDartsFace.go fi flen startIdx first prev prevDi di l)[k]'(by
          rw [buildRawDartsFace_go_length]; exact hk)
        rd.d = prs[off + k]'(by omega) ∧ rd.di = startIdx + (off + k) ∧ rd.fi = fi ∧ rd.flen = flen
          ∧
        rd.nextD = prs.getD ((off + k + 1) % prs.length) (prs[off + k]'(by omega)) ∧
        rd.prevD = prs.getD ((off + k + prs.length - 1) % prs.length) (prs[off + k]'(by omega)) ∧
        rd.nextDi = startIdx + (off + k + 1) % prs.length ∧
        rd.prevDi = startIdx + (off + k + prs.length - 1) % prs.length := by
  let _ := hflen
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ _ _ _ _; exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons d tl ih =>
    intro prev off prevDi di hlen hdi hprevDi hget hprev hfirst
    have hprs_ne : prs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hprs_pos : 0 < prs.length := List.length_pos_iff.mpr hprs_ne
    cases tl with
    | nil =>
      refine ⟨rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      have hd : d = prs[off]'(by simp at hlen; omega) := by simpa using hget 0 (by simp)
      have hpr := hprev (List.cons_ne_nil _ _)
      have hprDi := hprevDi (List.cons_ne_nil _ _)
      have hwrap : (off + 0 + 1) % prs.length = 0 := by
        simp at hlen; rw [show off + 0 + 1 = prs.length by omega, Nat.mod_self]
      simp only [buildRawDartsFace.go, List.getElem_cons_zero, Nat.add_zero]
      refine ⟨hd, hdi, trivial, trivial, ?_, ?_, by rw [hwrap]; simp, by simpa using hprDi⟩
      · rw [hwrap, hfirst hprs_ne, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprs_pos,
        Option.getD_some]
      · simpa using hpr
    | cons nxt rest =>
      have hlen' : (off + 1) + (nxt :: rest).length = prs.length := by simp at hlen ⊢; omega
      have hget' : ∀ k (hk : k < (nxt :: rest).length), (nxt :: rest)[k] = prs[(off + 1) + k]'(by
        omega) := by
        intro k hk
        have h1 := hget (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        simp only [List.getElem_cons_succ, show off + (k + 1) = off + 1 + k by omega] at h1
        exact h1
      have hmod_off : ((off + 1) + prs.length - 1) % prs.length = off := by
        rw [show off + 1 + prs.length - 1 = off + prs.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by simp at hlen; omega)]
      have hprev' : ∀ (_ : nxt :: rest ≠ []), d = prs.getD (((off + 1) + prs.length - 1) %
        prs.length) (prs[off + 1]'(by simp at hlen; omega)) := by
        intro _
        rw [hmod_off, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hlen; omega),
          Option.getD_some]
        have h0 := hget 0 (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
      obtain ⟨hlen_tl, hspec_tl⟩ := ih d (off + 1) di (Nat.add di 1) hlen'
        (by simp only [nat_add_eq]; omega) (fun _ => by rw [hmod_off]; exact hdi) hget' hprev'
          hfirst
      refine ⟨by simp [buildRawDartsFace.go, hlen_tl], fun k hk => ?_⟩
      cases k with
      | zero =>
        have hd : d = prs[off]'(by simp at hlen; omega) := by
          have h0 := hget 0 (by simp); simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
        have hnxt : nxt = prs[off + 1]'(by simp at hlen; omega) := by
          have h1 := hget 1 (by simp); simpa only [List.getElem_cons_succ, List.getElem_cons_zero]
            using h1
        have hpr := hprev (List.cons_ne_nil _ _)
        have hprDi := hprevDi (List.cons_ne_nil _ _)
        have hmod : (off + 0 + 1) % prs.length = off + 1 := Nat.mod_eq_of_lt (by
          simp at hlen
          omega)
        simp only [buildRawDartsFace.go, List.getElem_cons_zero, Nat.add_zero]
        refine ⟨hd, hdi, trivial, trivial, ?_, ?_,
          by rw [hmod, nat_add_eq]; omega, by simpa using hprDi⟩
        · rw [hmod, hnxt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
          simp at hlen
          omega), Option.getD_some]
        · simpa using hpr
      | succ k' =>
        have hk' : k' < (nxt :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
        have hrec := hspec_tl k' hk'
        simp only [buildRawDartsFace.go, List.getElem_cons_succ, nat_add_eq] at hrec ⊢
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.1,
                by rw [hrec.2.1]; omega, hrec.2.2.1, hrec.2.2.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.2.2.2.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.2.2.2.2.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.2.2.2.2.2.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.2.2.2.2.2.2.2⟩

theorem buildRawDartsFace_length (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    (buildRawDartsFace fi flen prs startIdx).length = prs.length := by
  cases prs with
  | nil => rfl
  | cons first rest =>
    exact buildRawDartsFace_go_length fi flen startIdx first (first :: rest) _ _ startIdx

theorem buildRawDartsFace_spec (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat)
    (hflen : flen = prs.length) :
    (buildRawDartsFace fi flen prs startIdx).length = prs.length ∧
    ∀ (k : Nat) (hk : k < prs.length),
      let rd := (buildRawDartsFace fi flen prs startIdx)[k]'(by
        rw [buildRawDartsFace_length]; exact hk)
      rd.d = prs[k] ∧ rd.di = startIdx + k ∧ rd.fi = fi ∧ rd.flen = flen ∧
      rd.nextD = prs.getD ((k + 1) % prs.length) prs[k] ∧
      rd.prevD = prs.getD ((k + prs.length - 1) % prs.length) prs[k] ∧
      rd.nextDi = startIdx + (k + 1) % prs.length ∧
      rd.prevDi = startIdx + (k + prs.length - 1) % prs.length := by
  cases prs with
  | nil => exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons first rest =>
    set prs' := first :: rest
    have hpos : 0 < prs'.length := by simp [prs']
    have hgo := buildRawDartsFace_go_spec fi flen startIdx first prs' hflen prs' (prs'.getLastD
      first) 0
      (Nat.sub (Nat.add startIdx flen) 1) startIdx
      (by simp) (by omega)
      (fun _ => by
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : prs'.length - 1 < prs'.length),
                   nat_sub_eq, nat_add_eq, hflen]; omega)
      (by intro k hk; simp)
      (fun _ => by
        rw [getLastD_cons_eq first rest]
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : prs'.length - 1 < prs'.length)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some])
      (fun _ => rfl)
    refine ⟨hgo.1, fun k hk => ?_⟩
    simpa [buildRawDartsFace] using hgo.2 k hk

theorem buildRawDartsAll_cons (fi di : Nat) (f : List Nat) (fs : List (List Nat)) :
    buildRawDartsAll fi di (f :: fs) =
      buildRawDartsFace fi f.length (Core.listPairs f) di ++
        buildRawDartsAll (fi + 1) (di + (Core.listPairs f).length) fs := by
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, xs⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp [buildRawDartsAll, buildRawDartsFace, buildRawDartsFace.go, Core.listPairs, rot1,
          List.getLastD, List.getLast]
  · simp [buildRawDartsAll, buildRawDartsFace, buildRawDartsFace.go, Core.listPairs, rot1,
          List.getLastD, List.getLast]
  · simp [buildRawDartsAll, buildRawDartsFace, buildRawDartsFace.go, Core.listPairs, rot1,
          List.getLastD, List.getLast]
  · rfl

theorem buildRawDartsAll_length :
    ∀ (fi di : Nat) (fs : List (List Nat)),
      (buildRawDartsAll fi di fs).length = (fs.map Core.listPairs).flatten.length
  | _, _, [] => rfl
  | fi, di, f :: fs => by
      rw [buildRawDartsAll_cons]
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      rw [buildRawDartsFace_length, buildRawDartsAll_length]

theorem checkNodupDartsNat_sound :
    ∀ (rds : List RawDart) (seen : Nat),
      (∀ rd ∈ rds, rd.d.1 < 32 ∧ rd.d.2 < 32) →
      checkNodupDartsNat rds seen = true →
      (rds.map (fun rd => rd.d)).Nodup ∧
      ∀ rd ∈ rds, bitTest seen (pairKey rd.d.1 rd.d.2) = false := by
  intro rds
  induction rds with
  | nil => intro _ _ _; exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons rd rest ih =>
    intro seen hlt hchk
    unfold checkNodupDartsNat at hchk
    dsimp only at hchk
    have hbit : (!Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey rd.d.1 rd.d.2))) 0) =
        bitTest seen (pairKey rd.d.1 rd.d.2) := rfl
    rw [hbit] at hchk
    by_cases hs : bitTest seen (pairKey rd.d.1 rd.d.2) = true
    · rw [ite_eq_left hs] at hchk; cases hchk
    · rw [ite_eq_right hs] at hchk
      have hlor : Nat.lor seen (Nat.shiftLeft 1 (pairKey rd.d.1 rd.d.2)) =
          setBit seen (pairKey rd.d.1 rd.d.2) := rfl
      rw [hlor] at hchk
      obtain ⟨hnd, hrest⟩ := ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hchk
      have hrd_lt := hlt rd (List.mem_cons_self ..)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨rd', hrd', heq⟩ := List.mem_map.mp hm
        have h1 := hrest rd' hrd'
        rw [heq] at h1
        have h2 : bitTest (setBit seen (pairKey rd.d.1 rd.d.2)) (pairKey rd.d.1 rd.d.2) = true :=
          (bitTest_setBit _ _ _).mpr (Or.inr rfl)
        rw [h2] at h1; cases h1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact Bool.eq_false_iff.mpr hs
        · have h1 := hrest x hxm
          cases hb : bitTest seen (pairKey x.d.1 x.d.2) with
          | false => rfl
          | true =>
            have h2 : bitTest (setBit seen (pairKey rd.d.1 rd.d.2)) (pairKey x.d.1 x.d.2) = true :=
              (bitTest_setBit _ _ _).mpr (Or.inl hb)
            rw [h2] at h1; cases h1

theorem buildNodeIdxAndMask_spec :
    ∀ (vs : List Nat) (ni idxNat m : Nat),
      vs.Nodup → (∀ v ∈ vs, v < 32) → ni + vs.length < 256 →
      (∀ v ∈ vs, getByte idxNat v = 0) →
      let res := buildNodeIdxAndMask ni vs idxNat m
      (∀ k, bitTest res.2 k = true ↔ bitTest m k = true ∨ k ∈ vs) ∧
      (∀ v < 32, getByte res.1 v = if v ∈ vs then ni + vs.idxOf v else getByte idxNat v) := by
  intro vs
  induction vs with
  | nil =>
    intro ni idxNat m _ _ _ _
    simp [buildNodeIdxAndMask]
  | cons a rest ih =>
    intro ni idxNat m hnd hlt hlen hzero
    rw [List.nodup_cons] at hnd
    have ha32 : a < 32 := hlt a (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x < 32 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hza : getByte idxNat a = 0 := hzero a (List.mem_cons_self ..)
    have hidx1 : ∀ j, getByte (Nat.lor idxNat (Nat.shiftLeft ni (Nat.shiftLeft a 3))) j =
        if j = a then ni else getByte idxNat j :=
      fun j => getByte_lor_shift (by simp at hlen; omega) (Or.inl hza) j
    have hzero' : ∀ x ∈ rest, getByte (Nat.lor idxNat (Nat.shiftLeft ni (Nat.shiftLeft a 3))) x = 0
      := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      rw [hidx1 x, ite_eq_right hne]
      exact hzero x (List.mem_cons_of_mem _ hx)
    obtain ⟨hmask, hidx⟩ := ih (Nat.add ni 1) _ (setBit m a) hnd.2 hrest_lt
      (by simp only [nat_add_eq, List.length_cons] at hlen ⊢; omega) hzero'
    unfold buildNodeIdxAndMask
    refine ⟨fun k => ?_, fun v hv => ?_⟩
    · rw [hmask k, bitTest_setBit, List.mem_cons]; tauto
    · rw [hidx v hv, hidx1 v]
      by_cases hvr : v ∈ rest
      · rw [ite_eq_left hvr, ite_eq_left (List.mem_cons_of_mem _ hvr)]
        have hne : a ≠ v := fun h => hnd.1 (h ▸ hvr)
        simp only [List.idxOf_cons, beq_iff_eq, hne, ↓reduceIte, nat_add_eq]; omega
      · rw [ite_eq_right hvr]
        by_cases hva : v = a
        · subst hva; rw [ite_eq_left rfl, ite_eq_left (List.mem_cons_self ..), List.idxOf_cons_self,
          Nat.add_zero]
        · rw [ite_eq_right hva, ite_eq_right (by simp [hva, hvr])]

theorem dedupEdgesAndIdx_spec :
    ∀ (rds : List RawDart) (seen ei idxNat : Nat),
      (∀ rd ∈ rds, rd.d.1 < 32 ∧ rd.d.2 < 32) →
      (∀ u v, u < 32 → v < 32 → bitTest seen (pairKey (canonPair (u, v)).1 (canonPair (u, v)).2) =
        false →
        getByte idxNat (pairKey u v) = 0) →
      let res := dedupEdgesAndIdx rds seen ei idxNat
      res.2.1 = ei + res.1.length ∧
      (∀ e ∈ res.1, (∃ rd ∈ rds, e = canonPair rd.d) ∧ e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≤ e.2) ∧
      (∀ rd ∈ rds, bitTest seen (pairKey (canonPair rd.d).1 (canonPair rd.d).2) = false →
        canonPair rd.d ∈ res.1) ∧
      res.1.Nodup ∧
      (ei + res.1.length < 255 →
        ∀ u v, u < 32 → v < 32 →
          getByte res.2.2 (pairKey u v) =
            if canonPair (u, v) ∈ res.1 then ei + res.1.idxOf (canonPair (u, v)) + 1
            else getByte idxNat (pairKey u v)) := by
  intro rds
  induction rds with
  | nil =>
    intro seen ei idxNat _ _
    simp [dedupEdgesAndIdx]
  | cons rd rest ih =>
    intro seen ei idxNat hlt hzero
    have hrd_lt := hlt rd (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x.d.1 < 32 ∧ x.d.2 < 32 := fun x hx => hlt x (List.mem_cons_of_mem _
      hx)
    set e := canonPair rd.d
    have he_lt := canonPair_bounds hrd_lt
    have he_le := canonPair_le rd.d
    unfold dedupEdgesAndIdx
    dsimp only
    have hbit : (!Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey e.1 e.2))) 0) =
        bitTest seen (pairKey e.1 e.2) := rfl
    rw [hbit]
    by_cases hs : bitTest seen (pairKey e.1 e.2) = true
    · rw [ite_eq_left hs]
      obtain ⟨hlen, hmem, hcov, hnd, hget⟩ := ih seen ei idxNat hrest_lt hzero
      refine ⟨hlen, fun x hx => ?_, fun x hx hns => ?_, hnd, hget⟩
      · obtain ⟨⟨r, hr, rfl⟩, h1, h2, h3⟩ := hmem x hx
        exact ⟨⟨r, List.mem_cons_of_mem _ hr, rfl⟩, h1, h2, h3⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · rw [hs] at hns; cases hns
        · exact hcov x hxr hns
    · rw [ite_eq_right hs]
      have hsf : bitTest seen (pairKey e.1 e.2) = false := Bool.eq_false_iff.mpr hs
      have hlor_s : Nat.lor seen (Nat.shiftLeft 1 (pairKey e.1 e.2)) = setBit seen (pairKey e.1 e.2)
        := rfl
      rw [hlor_s]
      set v := Nat.add ei 1
      set idx1 := Nat.lor idxNat (Nat.shiftLeft v (Nat.shiftLeft (pairKey e.1 e.2) 3))
      set idx2 := Nat.lor idx1 (Nat.shiftLeft v (Nat.shiftLeft (pairKey e.2 e.1) 3))
      have hz_e12 : getByte idxNat (pairKey e.1 e.2) = 0 := by
        have hc : canonPair (e.1, e.2) = e := (canonPair_eq_iff he_le).mpr (Or.inl ⟨rfl, rfl⟩)
        exact hzero e.1 e.2 he_lt.1 he_lt.2 (by rw [hc]; exact hsf)
      have hz_e21 : getByte idxNat (pairKey e.2 e.1) = 0 := by
        have hc : canonPair (e.2, e.1) = e := (canonPair_eq_iff he_le).mpr (Or.inr ⟨rfl, rfl⟩)
        exact hzero e.2 e.1 he_lt.2 he_lt.1 (by rw [hc]; exact hsf)
      have hidx2_eq : v < 256 → ∀ j, getByte idx2 j =
          if j = pairKey e.2 e.1 ∨ j = pairKey e.1 e.2 then v else getByte idxNat j := by
        intro hv j
        have h1 : ∀ k, getByte idx1 k = if k = pairKey e.1 e.2 then v else getByte idxNat k :=
          fun k => getByte_lor_shift hv (Or.inl hz_e12) k
        have hz1 : getByte idx1 (pairKey e.2 e.1) = 0 ∨ getByte idx1 (pairKey e.2 e.1) = v := by
          rw [h1]; split_ifs
          · exact Or.inr rfl
          · exact Or.inl hz_e21
        rw [getByte_lor_shift hv hz1 j, h1 j]
        by_cases h2 : j = pairKey e.2 e.1
        · rw [ite_eq_left h2, ite_eq_left (Or.inl h2)]
        · rw [ite_eq_right h2]
          by_cases h1' : j = pairKey e.1 e.2
          · rw [ite_eq_left h1', ite_eq_left (Or.inr h1')]
          · rw [ite_eq_right h1', ite_eq_right (by tauto)]
      -- First prove the non-idxNat parts (which don't depend on v < 256!)
      have hzero_next : v < 256 → ∀ u' v', u' < 32 → v' < 32 →
          bitTest (setBit seen (pairKey e.1 e.2))
            (pairKey (canonPair (u', v')).1 (canonPair (u', v')).2) = false →
          getByte idx2 (pairKey u' v') = 0 := by
        intro hv u' v' hu' hv' hns
        have hne_c : canonPair (u', v') ≠ e := by
          intro hc; rw [hc] at hns
          have ht : bitTest (setBit seen (pairKey e.1 e.2)) (pairKey e.1 e.2) = true :=
            (bitTest_setBit _ _ _).mpr (Or.inr rfl)
          rw [ht] at hns; cases hns
        have hnot1 : pairKey u' v' ≠ pairKey e.1 e.2 := by
          intro hk; obtain ⟨h1, h2⟩ := pairKey_inj hu' he_lt.1 hk
          exact hne_c ((canonPair_eq_iff he_le).mpr (Or.inl ⟨h1, h2⟩))
        have hnot2 : pairKey u' v' ≠ pairKey e.2 e.1 := by
          intro hk; obtain ⟨h1, h2⟩ := pairKey_inj hu' he_lt.2 hk
          exact hne_c ((canonPair_eq_iff he_le).mpr (Or.inr ⟨h1, h2⟩))
        rw [hidx2_eq hv, ite_eq_right (by tauto)]
        have hns0 : bitTest seen (pairKey (canonPair (u', v')).1 (canonPair (u', v')).2) = false :=
          by
          cases hb : bitTest seen (pairKey (canonPair (u', v')).1 (canonPair (u', v')).2) with
          | false => rfl
          | true =>
            have ht : bitTest (setBit seen (pairKey e.1 e.2))
                (pairKey (canonPair (u', v')).1 (canonPair (u', v')).2) = true :=
              (bitTest_setBit _ _ _).mpr (Or.inl hb)
            rw [ht] at hns; cases hns
        exact hzero u' v' hu' hv' hns0
      -- Note: res.1 and res.2.1 of `dedupEdgesAndIdx` do NOT depend on `idxNat`!
      have hindep : ∀ (l : List RawDart) (s a i1 i2 : Nat),
          (dedupEdgesAndIdx l s a i1).1 = (dedupEdgesAndIdx l s a i2).1 ∧
          (dedupEdgesAndIdx l s a i1).2.1 = (dedupEdgesAndIdx l s a i2).2.1 := by
        intro l
        induction l with
        | nil => intros; exact ⟨rfl, rfl⟩
        | cons x xs ihx =>
          intro s a i1 i2
          unfold dedupEdgesAndIdx; dsimp only
          split_ifs
          · exact ihx s a i1 i2
          · obtain ⟨h1, h2⟩ := ihx _ (Nat.add a 1) _ _
            exact ⟨congrArg (canonPair x.d :: ·) h1, h2⟩
      obtain ⟨hlen0, hmem0, hcov0, hnd0, _⟩ := ih (setBit seen (pairKey e.1 e.2)) v 0 hrest_lt
        (fun _ _ _ _ _ => getByte_zero _)
      have hEQ := hindep rest (setBit seen (pairKey e.1 e.2)) v idx2 0
      rw [← hEQ.1] at hlen0 hmem0 hcov0 hnd0; rw [← hEQ.2] at hlen0
      set res := dedupEdgesAndIdx rest (setBit seen (pairKey e.1 e.2)) v idx2
      have he_not_mem : e ∉ res.1 := by
        intro hem
        obtain ⟨⟨r, hr, heq⟩, _⟩ := hmem0 e hem
        have hseen_e : bitTest (setBit seen (pairKey e.1 e.2)) (pairKey e.1 e.2) = true :=
          (bitTest_setBit _ _ _).mpr (Or.inr rfl)
        -- Use a quick helper: elements with seen bit true cannot appear in dedupEdgesAndIdx!
        have hno : ∀ (l : List RawDart) (s a idx : Nat),
            (∀ x ∈ l, x.d.1 < 32 ∧ x.d.2 < 32) →
            bitTest s (pairKey e.1 e.2) = true → e ∉ (dedupEdgesAndIdx l s a idx).1 := by
          intro l
          induction l with
          | nil => intro _ _ _ _ _; exact List.not_mem_nil
          | cons y ys ihy =>
            intro s a idx hyl hse hm
            unfold dedupEdgesAndIdx at hm; dsimp only at hm
            have hby : (!Nat.beq (Nat.land s (Nat.shiftLeft 1 (pairKey (canonPair y.d).1 (canonPair
              y.d).2))) 0) =
                bitTest s (pairKey (canonPair y.d).1 (canonPair y.d).2) := rfl
            rw [hby] at hm
            split_ifs at hm with hsy
            · exact ihy s a idx (fun x hx => hyl x (List.mem_cons_of_mem _ hx)) hse hm
            · rcases List.mem_cons.mp hm with hye | hm'
              · rw [← hye, hse] at hsy; exact hsy rfl
              · exact ihy _ (Nat.add a 1) _ (fun x hx => hyl x (List.mem_cons_of_mem _ hx))
                  ((bitTest_setBit _ _ _).mpr (Or.inl hse)) hm'
        exact hno rest (setBit seen (pairKey e.1 e.2)) v idx2 hrest_lt hseen_e hem
      refine ⟨by dsimp only [List.length_cons, v, nat_add_eq] at hlen0 ⊢; omega,
        fun x hx => ?_, fun x hx hns => ?_, List.nodup_cons.mpr ⟨he_not_mem, hnd0⟩, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨⟨rd, List.mem_cons_self .., rfl⟩, he_lt.1, he_lt.2, he_le⟩
        · obtain ⟨⟨r, hr, rfl⟩, h1, h2, h3⟩ := hmem0 x hxr
          exact ⟨⟨r, List.mem_cons_of_mem _ hr, rfl⟩, h1, h2, h3⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · exact List.mem_cons_self ..
        · by_cases heq : canonPair x.d = e
          · rw [heq]; exact List.mem_cons_self ..
          · right; apply hcov0 x hxr
            have hxlt := canonPair_bounds (hrest_lt x hxr)
            cases hb : bitTest (setBit seen (pairKey e.1 e.2))
                (pairKey (canonPair x.d).1 (canonPair x.d).2) with
            | false => rfl
            | true =>
              rcases (bitTest_setBit _ _ _).mp hb with hb0 | hkeq
              · rw [hb0] at hns; cases hns
              · obtain ⟨h1, h2⟩ := pairKey_inj hxlt.1 he_lt.1 hkeq
                exact absurd (Prod.ext h1 h2) heq
      · intro hlim u' v' hu' hv'
        have hlim' : ei + (res.1.length + 1) < 255 := by simpa [res, List.length_cons] using hlim
        have hv256 : v < 256 := by dsimp only [v]; rw [nat_add_eq]; omega
        have hget := (ih (setBit seen (pairKey e.1 e.2)) v idx2 hrest_lt (hzero_next hv256)).2.2.2.2
          (by change v + res.1.length < 255; dsimp only [v]; rw [nat_add_eq]; omega) u' v' hu' hv'
        rw [hget, hidx2_eq hv256]
        by_cases hcr : canonPair (u', v') ∈ res.1
        · rw [ite_eq_left hcr, ite_eq_left (List.mem_cons_of_mem _ hcr)]
          have hne : e ≠ canonPair (u', v') := fun h => he_not_mem (h ▸ hcr)
          have hidx_eq : (e :: res.1).idxOf (canonPair (u', v')) = res.1.idxOf (canonPair (u', v'))
            + 1 := by
            rw [List.idxOf_cons]; simp [hne]
          change v + res.1.idxOf (canonPair (u', v')) + 1 = ei + (e :: res.1).idxOf (canonPair (u',
            v')) + 1
          rw [hidx_eq]; dsimp only [v]; rw [nat_add_eq]; omega
        · rw [ite_eq_right hcr]
          have hmatch : (pairKey u' v' = pairKey e.2 e.1 ∨ pairKey u' v' = pairKey e.1 e.2) ↔
              canonPair (u', v') = e := by
            rw [canonPair_eq_iff he_le]
            constructor
            · rintro (h | h)
              · right; exact pairKey_inj hu' he_lt.2 h
              · left; exact pairKey_inj hu' he_lt.1 h
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · right; rw [h1, h2]
              · left; rw [h1, h2]
          by_cases hce : canonPair (u', v') = e
          · rw [ite_eq_left (hmatch.mpr hce), ite_eq_left (hce ▸ List.mem_cons_self ..), hce,
            List.idxOf_cons_self]
          · have hnotm : canonPair (u', v') ∉ e :: res.1 := by
              intro hm; rcases List.mem_cons.mp hm with h1 | h2
              · exact hce h1
              · exact hcr h2
            rw [ite_eq_right (mt hmatch.mp hce), ite_eq_right hnotm]

/-! ## §4 `buildBoolMask`, `buildPairListMask`, `packRawDart`, `buildRawPairNat` -/

theorem buildBoolMask_spec :
    ∀ (off : Nat) (bs : List Bool) (m k : Nat),
      bitTest (buildBoolMask off bs m) k = true ↔
        bitTest m k = true ∨ (off ≤ k ∧ k < off + bs.length ∧ bs.getD (k - off) false = true)
  | _, [], m, k => by simp [buildBoolMask]
  | off, b :: bs, m, k => by
    unfold buildBoolMask
    rw [buildBoolMask_spec (Nat.add off 1) bs _ k]
    simp only [nat_add_eq, List.length_cons]
    by_cases hko : k = off
    · subst hko
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.getD_cons_zero]
        constructor
        · rintro (h | ⟨h1, _⟩)
          · exact Or.inl h
          · omega
        · rintro (h | ⟨_, _, hf⟩)
          · exact Or.inl h
          · cases hf
      | true =>
        simp only [↓reduceIte, bitTest_setBit, Nat.sub_self, List.getD_cons_zero]
        constructor
        · intro _; exact Or.inr ⟨Nat.le_refl _, by omega, trivial⟩
        · intro _; exact Or.inl (Or.inr trivial)
    · have hsub : k - off = (k - (off + 1)) + 1 ∨ k < off := by omega
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hsub with hs | hlt
        · rw [hs, List.getD_cons_succ]
          constructor <;> rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h3⟩
        · constructor <;> (rintro (h | ⟨h1, _⟩); exact Or.inl h; omega)
      | true =>
        simp only [↓reduceIte, bitTest_setBit]
        rcases hsub with hs | hlt
        · rw [hs, List.getD_cons_succ]; constructor
          · rintro ((h | heq) | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact absurd heq hko
            · exact Or.inr ⟨by omega, by omega, h3⟩
          · rintro (h | ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨by omega, by omega, h3⟩
        · constructor
          · rintro ((h | heq) | ⟨h1, _⟩)
            · exact Or.inl h
            · exact absurd heq hko
            · omega
          · rintro (h | ⟨h1, _⟩)
            · exact Or.inl (Or.inl h)
            · omega

theorem buildBoolMask_zero (bs : List Bool) (k : Nat) :
    bitTest (buildBoolMask 0 bs 0) k = bs.getD k false := by
  rw [Bool.eq_iff_iff, buildBoolMask_spec, bitTest_zero]
  simp only [Bool.false_eq_true, false_or, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h
    refine ⟨?_, h⟩
    by_contra hge
    have hgt : bs.length ≤ k := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt] at h
    cases h

theorem buildPairListMask_spec :
    ∀ (ps : List (Nat × Nat)) (m u v : Nat), u < 32 → v < 32 →
      (bitTest (buildPairListMask ps m) (pairKey u v) = true ↔
        bitTest m (pairKey u v) = true ∨ inPairs ps (u, v) = true)
  | [], m, u, v, _, _ => by simp [buildPairListMask, inPairs]
  | p :: ps, m, u, v, hu, hv => by
    unfold buildPairListMask
    have hin : inPairs (p :: ps) (u, v) = (uPairEq p (u, v) || inPairs ps (u, v)) := rfl
    rw [hin, Bool.or_eq_true]
    by_cases hp : (Nat.blt p.1 32 && Nat.blt p.2 32) = true
    · rw [ite_eq_left hp]
      simp only [Bool.and_eq_true, Nat.blt_eq] at hp
      rw [buildPairListMask_spec ps _ u v hu hv, bitTest_setBit, bitTest_setBit]
      have hup : uPairEq p (u, v) = true ↔
          pairKey u v = pairKey p.1 p.2 ∨ pairKey u v = pairKey p.2 p.1 := by
        unfold uPairEq
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; rw [h1, h2]
          · right; rw [h1, h2]
        · rintro (h | h)
          · left; obtain ⟨h1, h2⟩ := pairKey_inj hu hp.1 h; exact ⟨h1.symm, h2.symm⟩
          · right; obtain ⟨h1, h2⟩ := pairKey_inj hu hp.2 h; exact ⟨h2.symm, h1.symm⟩
      rw [hup]; tauto
    · rw [ite_eq_right hp, buildPairListMask_spec ps m u v hu hv]
      have hnot : uPairEq p (u, v) = false := by
        cases h : uPairEq p (u, v) with
        | false => rfl
        | true =>
          unfold uPairEq at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
          have hlt : p.1 < 32 ∧ p.2 < 32 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by
            omega, by omega⟩
          exact absurd (by simp [Nat.blt_eq, hlt.1, hlt.2]) hp
      rw [hnot]; simp

theorem buildPairListMask_zero (ps : List (Nat × Nat)) {u v : Nat} (hu : u < 32) (hv : v < 32) :
    bitTest (buildPairListMask ps 0) (pairKey u v) = inPairs ps (u, v) := by
  rw [Bool.eq_iff_iff, buildPairListMask_spec ps 0 u v hu hv, bitTest_zero]; simp

theorem packRawDart_lt (rd : RawDart)
    (hdi : rd.di < 128) (hfi : rd.fi < 32) (hflen : rd.flen < 128)
    (hn2 : rd.nextD.2 < 32) (hp1 : rd.prevD.1 < 32) :
    packRawDart rd < 2 ^ 32 := by
  unfold packRawDart
  simp only [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]
  omega

private theorem land1_eq_mod2 (x : Nat) : Nat.land x 1 = x % 2 := by
  rw [nat_land_eq, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem land31_eq_mod32 (x : Nat) : Nat.land x 31 = x % 32 := by
  rw [nat_land_eq, show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem land127_eq_mod128 (x : Nat) : Nat.land x 127 = x % 128 := by
  rw [nat_land_eq, show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem packRawDart_unpack (rd : RawDart)
    (hdi : rd.di < 128) (hfi : rd.fi < 32) (hflen : rd.flen < 128)
    (hn2 : rd.nextD.2 < 32) (hp1 : rd.prevD.1 < 32) :
    let w := packRawDart rd
    Nat.land w 1 = 1 ∧
    Nat.land (Nat.shiftRight w 1) 127 = rd.di ∧
    Nat.land (Nat.shiftRight w 8) 31 = rd.fi ∧
    Nat.land (Nat.shiftRight w 13) 127 = rd.flen ∧
    Nat.land (Nat.shiftRight w 20) 31 = rd.nextD.2 ∧
    Nat.land (Nat.shiftRight w 25) 31 = rd.prevD.1 := by
  dsimp only
  unfold packRawDart
  simp only [land1_eq_mod2, land31_eq_mod32, land127_eq_mod128,
             nat_shr_eq, nat_add_eq, nat_shl_eq,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem buildRawPairNat_spec :
    ∀ (rds : List RawDart) (acc : Nat),
      (rds.map (fun rd => rd.d)).Nodup →
      (∀ rd ∈ rds, rd.d.1 < 32 ∧ rd.d.2 < 32 ∧ rd.di < 128 ∧ rd.fi < 32 ∧
        rd.flen < 128 ∧ rd.nextD.2 < 32 ∧ rd.prevD.1 < 32) →
      (∀ rd ∈ rds, getWord32 acc (pairKey rd.d.1 rd.d.2) = 0) →
      ∀ (u v : Nat), u < 32 → v < 32 →
        getRawPairWord (buildRawPairNat rds acc) u v =
          match rds.find? (fun rd => decide (rd.d = (u, v))) with
          | some rd => packRawDart rd
          | none => getWord32 acc (pairKey u v) := by
  intro rds
  induction rds with
  | nil => intro acc _ _ _ u v _ _; rfl
  | cons rd rest ih =>
    intro acc hnd hlt hzero u v hu hv
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrd := hlt rd (List.mem_cons_self ..)
    have hrest_lt := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hpw : packRawDart rd < 2 ^ 32 := packRawDart_lt rd hrd.2.2.1 hrd.2.2.2.1 hrd.2.2.2.2.1
      hrd.2.2.2.2.2.1 hrd.2.2.2.2.2.2
    have hacc1 : ∀ j, getWord32 (Nat.add acc (Nat.shiftLeft (packRawDart rd) (Nat.shiftLeft (pairKey
      rd.d.1 rd.d.2) 5))) j =
        if j = pairKey rd.d.1 rd.d.2 then packRawDart rd else getWord32 acc j :=
      fun j => getWord32_add_shift hpw (hzero rd (List.mem_cons_self ..)) j
    have hzero' : ∀ x ∈ rest,
        getWord32 (Nat.add acc (Nat.shiftLeft (packRawDart rd) (Nat.shiftLeft (pairKey rd.d.1
          rd.d.2) 5)))
          (pairKey x.d.1 x.d.2) = 0 := by
      intro x hx
      have hxlt := hrest_lt x hx
      have hne : pairKey x.d.1 x.d.2 ≠ pairKey rd.d.1 rd.d.2 := by
        intro hk; obtain ⟨h1, h2⟩ := pairKey_inj hxlt.1 hrd.1 hk
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, Prod.ext h1 h2⟩)
      rw [hacc1, ite_eq_right hne]
      exact hzero x (List.mem_cons_of_mem _ hx)
    unfold buildRawPairNat
    dsimp only
    rw [ih _ hnd.2 hrest_lt hzero' u v hu hv]
    by_cases hdeq : rd.d = (u, v)
    · have hfind_none : rest.find? (fun x => decide (x.d = (u, v))) = none := by
        rw [List.find?_eq_none]
        intro x hx heq
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, (of_decide_eq_true heq).trans hdeq.symm⟩)
      rw [hfind_none, hacc1, ite_eq_left (by rw [hdeq])]
      simp [hdeq]
    · have hkne : pairKey u v ≠ pairKey rd.d.1 rd.d.2 := by
        intro hk; obtain ⟨h1, h2⟩ := pairKey_inj hu hrd.1 hk
        exact hdeq (Prod.ext h1.symm h2.symm)
      rw [hacc1, ite_eq_right hkne]
      simp [hdeq]

/-! ## §5 `collectNodeDarts`, `buildNodeInfosAux`, `rangeAdd`, `buildFaceInfosAux` -/

theorem collectNodeDarts_eq (v baseAz baseRh : Nat) :
    ∀ (rds : List RawDart),
      collectNodeDarts v baseAz baseRh rds =
        ((rds.filter (fun rd => Nat.beq rd.d.1 v)).map (fun rd => Nat.add baseAz rd.di),
         (rds.filter (fun rd => Nat.beq rd.d.1 v)).map (fun rd => Nat.add baseRh rd.di))
  | [] => rfl
  | rd :: rds => by
      unfold collectNodeDarts
      rw [collectNodeDarts_eq v baseAz baseRh rds]
      by_cases h : Nat.beq rd.d.1 v = true
      · simp [h]
      · simp [h]

theorem buildNodeInfosAux_length (rds : List RawDart) (baseLn baseRho baseAz baseRh : Nat) :
    ∀ (ni : Nat) (vs : List Nat),
      (buildNodeInfosAux rds baseLn baseRho baseAz baseRh ni vs).length = vs.length
  | _, [] => rfl
  | ni, _ :: vs => by
      simp only [buildNodeInfosAux, List.length_cons, buildNodeInfosAux_length]

theorem buildNodeInfosAux_getElem (rds : List RawDart) (baseLn baseRho baseAz baseRh : Nat) :
    ∀ (ni : Nat) (vs : List Nat) (i : Nat) (hi : i < vs.length),
      (buildNodeInfosAux rds baseLn baseRho baseAz baseRh ni vs)[i]'(by
        rw [buildNodeInfosAux_length]; exact hi) =
      let v := vs[i]
      let nds := rds.filter (fun rd => Nat.beq rd.d.1 v)
      ⟨v, ni + i, Nat.add baseLn (ni + i), Nat.add baseRho (ni + i),
       nds.map (fun rd => Nat.add baseAz rd.di),
       nds.map (fun rd => Nat.add baseRh rd.di)⟩
  | _, [], _, hi => by cases hi
  | ni, v :: vs, 0, _ => by
      simp only [buildNodeInfosAux, List.getElem_cons_zero, Nat.add_zero, collectNodeDarts_eq]
  | ni, _ :: vs, i + 1, hi => by
      simp only [buildNodeInfosAux, List.getElem_cons_succ]
      rw [buildNodeInfosAux_getElem rds baseLn baseRho baseAz baseRh (Nat.add ni 1) vs i (by
        simp at hi
        omega)]
      simp only [nat_add_eq, show ni + 1 + i = ni + (i + 1) by omega]

theorem rangeAdd_length (base : Nat) : ∀ (k : Nat), (rangeAdd base k).length = k
  | 0 => rfl
  | k + 1 => by simp [rangeAdd, rangeAdd_length]

theorem rangeAdd_getElem (base : Nat) :
    ∀ (k j : Nat) (hj : j < k),
      (rangeAdd base k)[j]'(by rw [rangeAdd_length]; exact hj) = base + j
  | 0, _, hj => by cases hj
  | _ + 1, 0, _ => by simp [rangeAdd]
  | k + 1, j + 1, hj => by
      simp only [rangeAdd, List.getElem_cons_succ]
      rw [rangeAdd_getElem (Nat.add base 1) k j (by omega)]
      simp only [nat_add_eq]; omega

theorem rangeAdd_eq_map_range (base k : Nat) :
    rangeAdd base k = (List.range k).map (fun j => Nat.add base j) := by
  apply List.ext_getElem (by rw [rangeAdd_length, List.length_map, List.length_range])
  intro j hj1 hj2
  rw [rangeAdd_getElem base k j (by rwa [rangeAdd_length] at hj1)]
  simp

theorem buildFaceInfosAux_length (oldMask baseSol baseTau baseAz baseRh : Nat) :
    ∀ (fi di : Nat) (fs : List (List Nat)),
      (buildFaceInfosAux oldMask baseSol baseTau baseAz baseRh fi di fs).length = fs.length
  | _, _, [] => rfl
  | fi, di, _ :: fs => by
      simp only [buildFaceInfosAux, List.length_cons, buildFaceInfosAux_length]

private theorem faceIds_eq_rangeAdd (base fl : Nat) :
    (match fl with
      | 3 => [base, Nat.add base 1, Nat.add base 2]
      | 4 => [base, Nat.add base 1, Nat.add base 2, Nat.add base 3]
      | 5 => [base, Nat.add base 1, Nat.add base 2, Nat.add base 3, Nat.add base 4]
      | _ => rangeAdd base fl) = (List.range fl).map (fun j => Nat.add base j) := by
  rcases fl with _ | _ | _ | _ | _ | _ | fl'
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact rangeAdd_eq_map_range base _

theorem buildFaceInfosAux_getElem (oldMask baseSol baseTau baseAz baseRh : Nat) :
    ∀ (fi di : Nat) (fs : List (List Nat)) (i : Nat) (hi : i < fs.length),
      (buildFaceInfosAux oldMask baseSol baseTau baseAz baseRh fi di fs)[i]'(by
        rw [buildFaceInfosAux_length]; exact hi) =
      let off := di + ((fs.take i).map List.length).sum
      let fl := fs[i].length
      ⟨fl, bitTest oldMask (fi + i), Nat.add baseSol (fi + i), Nat.add baseTau (fi + i),
       (List.range fl).map (fun j => Nat.add (Nat.add baseAz off) j),
       (List.range fl).map (fun j => Nat.add (Nat.add baseRh off) j)⟩
  | _, _, [], _, hi => by cases hi
  | fi, di, f :: fs, 0, _ => by
      simp only [buildFaceInfosAux, List.getElem_cons_zero, List.take_zero, List.map_nil,
                 List.sum_nil, Nat.add_zero]
      congr 1
      · exact faceIds_eq_rangeAdd (Nat.add baseAz di) f.length
      · exact faceIds_eq_rangeAdd (Nat.add baseRh di) f.length
  | fi, di, f :: fs, i + 1, hi => by
      simp only [buildFaceInfosAux, List.getElem_cons_succ]
      rw [buildFaceInfosAux_getElem oldMask baseSol baseTau baseAz baseRh
            (Nat.add fi 1) (Nat.add di f.length) fs i (by simp at hi; omega)]
      simp only [nat_add_eq, List.take_succ_cons, List.map_cons, List.sum_cons,
                 show fi + 1 + i = fi + (i + 1) by omega,
                 show di + f.length + ((fs.take i).map List.length).sum =
                      di + (f.length + ((fs.take i).map List.length).sum) by omega]

theorem listPairs_length_eq (f : List Nat) : (Core.listPairs f).length = f.length := by
  unfold Core.listPairs
  rw [List.length_zip]
  have hrot : (rot1 f).length = f.length := by cases f <;> simp [rot1]
  rw [hrot, Nat.min_self]

end Kepler.Text.LP.DenseCore.Sound
