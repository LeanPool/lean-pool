/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.DenseCore.Checker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sound Tree

Kepler.Text.LP.DenseCore.SoundTree — Pure arithmetic & data-structure soundness
  for `DenseCore.Core` (Wave 4a v2: 128-bit limb-aligned `BigNat` `PNTree8`,
  bottom-up non-recursive `L8`, linear-sweep `autoCloseBounds`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.LP.DenseCore.Sound

open Kepler.Text.LP.DenseCore.Core

/-! ## §1 Pure `Nat` & Bitmask Lemmas -/

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b with
  | false => exact ⟨fun _ heq => (by subst heq; rw [Nat.beq_refl] at h; cases h), fun _ => rfl⟩
  | true => exact ⟨fun hf => (by cases hf), fun hne => absurd (Nat.eq_of_beq_eq_true h) hne⟩

theorem bitTest_iff (mask i : Nat) :
    bitTest mask i = true ↔ mask.testBit i = true := by
  unfold bitTest
  simp only [Bool.not_eq_true', nat_beq_false_iff, nat_land_eq, nat_shl_eq]
  constructor
  · intro h
    by_contra hf
    have h0 : mask.testBit i = false := Bool.eq_false_iff.mpr hf
    apply h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hk : k = i
    · subst hk; simp [h0]
    · have : (1 : Nat).testBit (k - i) = false ∨ ¬(i ≤ k) := by
        by_cases hle : i ≤ k
        · left
          cases hsub : k - i with
          | zero => omega
          | succ m => simp [Nat.testBit_succ]
        · exact Or.inr hle
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
  · intro h heq
    have h1 := congrArg (fun x => x.testBit i) heq
    rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h1
    simp [h] at h1

theorem bitTest_zero (i : Nat) : bitTest 0 i = false := by
  cases h : bitTest 0 i with
  | false => rfl
  | true =>
    have := (bitTest_iff 0 i).mp h
    simp at this

theorem bitTest_setBit (mask i k : Nat) :
    bitTest (setBit mask i) k = true ↔ bitTest mask k = true ∨ k = i := by
  rw [bitTest_iff, bitTest_iff]
  unfold setBit
  rw [nat_lor_eq, nat_shl_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hle, h1⟩)
    · exact Or.inl h
    · right
      cases hs : k - i with
      | zero => omega
      | succ m => rw [hs] at h1; simp [Nat.testBit_succ] at h1
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.le_refl _, by simp⟩

theorem bitTest_lor (a b k : Nat) :
    bitTest (Nat.lor a b) k = true ↔ bitTest a k = true ∨ bitTest b k = true := by
  rw [bitTest_iff, bitTest_iff, bitTest_iff, nat_lor_eq, Nat.testBit_or, Bool.or_eq_true]

theorem bitTest_clearBit32 (mask v k : Nat) (hk : k < 32) :
    bitTest (clearBit32 mask v) k = true ↔ bitTest mask k = true ∧ k ≠ v := by
  rw [bitTest_iff, bitTest_iff]
  unfold clearBit32
  rw [nat_land_eq, nat_xor_eq, nat_shl_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hff : (4294967295 : Nat).testBit k = true := by
    have : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  rw [hff]
  by_cases hkv : k = v
  · subst hkv; simp
  · have hsh : (decide (v ≤ k) && (1 : Nat).testBit (k - v)) = false := by
      by_cases hle : v ≤ k
      · cases hs : k - v with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
      · simp [hle]
    rw [hsh]; simp [hkv]

/-! ## §2 128-Bit Limb-Aligned `PNTree8` Pointwise `get3`, `Wf`, `eval`, and `peel` -/

theorem pn_limit_eq : PN_LIMIT = 2 ^ 128 := by
  unfold PN_LIMIT; norm_num

theorem pn_mask_eq : PN_MASK = 2 ^ 128 - 1 := by
  unfold PN_MASK; norm_num

private theorem pn_limit_pos : 0 < PN_LIMIT := by
  rw [pn_limit_eq]; positivity

private theorem shl7_eq (k : Nat) : Nat.shiftLeft k 7 = 128 * k := by
  rw [nat_shl_eq, Nat.shiftLeft_eq]; omega

/-- The `j`-th 128-bit slot of a packed `BigNat` accumulator. -/
def pnSlot (a j : Nat) : Nat := (a / PN_LIMIT ^ j) % PN_LIMIT

theorem pnSlot_zero (j : Nat) : pnSlot 0 j = 0 := by
  unfold pnSlot; simp

theorem pnSlot_eq_land_shr (a j : Nat) :
    Nat.land (Nat.shiftRight a (Nat.shiftLeft j 7)) PN_MASK = pnSlot a j := by
  rw [nat_land_eq, nat_shr_eq, shl7_eq, pn_mask_eq, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Nat.pow_mul, ← pn_limit_eq]
  rfl

theorem pnSlot_eq_land_shr_mul (a j : Nat) :
    Nat.land (Nat.shiftRight a (128 * j)) PN_MASK = pnSlot a j := by
  rw [← shl7_eq j]; exact pnSlot_eq_land_shr a j

theorem pnTree8_get3_eq (t : PNTree8) (j : Nat) :
    t.get3 j = (pnSlot t.accP j, pnSlot t.accN j) := by
  unfold PNTree8.get3
  dsimp only
  rw [pnSlot_eq_land_shr, pnSlot_eq_land_shr]

theorem pnTree8_get3_empty (k : Nat) : PNTree8.e.get3 k = (0, 0) := by
  rw [pnTree8_get3_eq]; simp [PNTree8.e, pnSlot_zero]

/-- Carry-free invariant: every 128-bit slot of `a` is bounded by `tot`. -/
def SlotWf (a tot : Nat) : Prop := ∀ j, pnSlot a j ≤ tot

/-- Well-formedness of a `PNTree8` accumulator pair. -/
def PNTree8.Wf (t : PNTree8) : Prop :=
  SlotWf t.accP t.totP ∧ SlotWf t.accN t.totN

theorem PNTree8.wf_empty : PNTree8.Wf PNTree8.e :=
  ⟨fun j => by simp [PNTree8.e, pnSlot_zero], fun j => by simp [PNTree8.e, pnSlot_zero]⟩

private theorem add_shift_eq_mul_pow (a d k : Nat) :
    Nat.add a (Nat.shiftLeft d (Nat.shiftLeft k 7)) = a + d * PN_LIMIT ^ k := by
  rw [nat_add_eq, nat_shl_eq, shl7_eq, Nat.shiftLeft_eq, Nat.pow_mul, ← pn_limit_eq]

/-- Carry-free 128-bit slot update lemma. -/
theorem pnSlot_add_shift {a tot k d : Nat} (hwf : SlotWf a tot) (hlim : tot + d < PN_LIMIT) (j :
  Nat) :
    pnSlot (Nat.add a (Nat.shiftLeft d (Nat.shiftLeft k 7))) j =
      if j = k then pnSlot a j + d else pnSlot a j := by
  rw [add_shift_eq_mul_pow]
  have hB : 0 < PN_LIMIT := pn_limit_pos
  have hpow_pos : ∀ n, 0 < PN_LIMIT ^ n := fun n => Nat.pow_pos hB
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    unfold pnSlot
    rw [Nat.add_mul_div_right _ _ (hpow_pos j)]
    have hr : (a / PN_LIMIT ^ j) % PN_LIMIT ≤ tot := hwf j
    have hlt : (a / PN_LIMIT ^ j) % PN_LIMIT + d < PN_LIMIT := by omega
    conv_lhs => rw [← Nat.div_add_mod (a / PN_LIMIT ^ j) PN_LIMIT]
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right hjk]
    by_cases hlt_jk : j < k
    · unfold pnSlot
      have hpow : PN_LIMIT ^ k = PN_LIMIT ^ j * (PN_LIMIT ^ (k - j - 1) * PN_LIMIT) := by
        rw [← Nat.pow_succ, ← Nat.pow_add, show j + (k - j - 1 + 1) = k by omega]
      have hmul : d * PN_LIMIT ^ k = (d * PN_LIMIT ^ (k - j - 1) * PN_LIMIT) * PN_LIMIT ^ j := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ (hpow_pos j)]; exact Nat.add_mul_mod_self_right _ _ _
    · have hgt : k < j := by omega
      unfold pnSlot
      have hpow : PN_LIMIT ^ j = PN_LIMIT ^ k * PN_LIMIT * PN_LIMIT ^ (j - k - 1) := by
        rw [← Nat.pow_succ, ← Nat.pow_add, show k + 1 + (j - k - 1) = j by omega]
      simp only [hpow, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ (hpow_pos k)]
      have hr : (a / PN_LIMIT ^ k) % PN_LIMIT ≤ tot := hwf k
      have hlt : (a / PN_LIMIT ^ k) % PN_LIMIT + d < PN_LIMIT := by omega
      have hdiv_eq : (a / PN_LIMIT ^ k + d) / PN_LIMIT = (a / PN_LIMIT ^ k) / PN_LIMIT := by
        conv_lhs => rw [← Nat.div_add_mod (a / PN_LIMIT ^ k) PN_LIMIT]
        rw [Nat.add_assoc, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv_eq]

theorem SlotWf_add_shift {a tot k d : Nat} (hwf : SlotWf a tot) (hlim : tot + d < PN_LIMIT) :
    SlotWf (Nat.add a (Nat.shiftLeft d (Nat.shiftLeft k 7))) (Nat.add tot d) := by
  intro j
  rw [pnSlot_add_shift hwf hlim j, nat_add_eq]
  split_ifs
  · have := hwf j; omega
  · have := hwf j; omega

theorem pnTree8_get3_addP {t : PNTree8} (hwf : PNTree8.Wf t) {k d : Nat}
    (hlim : t.totP + d < PN_LIMIT) (j : Nat) :
    (t.addP k d).get3 j =
      if j = k then ((t.get3 j).1 + d, (t.get3 j).2) else t.get3 j := by
  rw [pnTree8_get3_eq, pnTree8_get3_eq]
  dsimp only [PNTree8.addP]
  rw [pnSlot_add_shift hwf.1 hlim j]
  split_ifs <;> rfl

theorem pnTree8_get3_addN {t : PNTree8} (hwf : PNTree8.Wf t) {k d : Nat}
    (hlim : t.totN + d < PN_LIMIT) (j : Nat) :
    (t.addN k d).get3 j =
      if j = k then ((t.get3 j).1, (t.get3 j).2 + d) else t.get3 j := by
  rw [pnTree8_get3_eq, pnTree8_get3_eq]
  dsimp only [PNTree8.addN]
  rw [pnSlot_add_shift hwf.2 hlim j]
  split_ifs <;> rfl

theorem PNTree8.wf_addP {t : PNTree8} (hwf : PNTree8.Wf t) {k d : Nat} (hlim : t.totP + d <
  PN_LIMIT) :
    PNTree8.Wf (t.addP k d) :=
  ⟨SlotWf_add_shift hwf.1 hlim, hwf.2⟩

theorem PNTree8.wf_addN {t : PNTree8} (hwf : PNTree8.Wf t) {k d : Nat} (hlim : t.totN + d <
  PN_LIMIT) :
    PNTree8.Wf (t.addN k d) :=
  ⟨hwf.1, SlotWf_add_shift hwf.2 hlim⟩

/-- Semantic evaluation of `PNTree8` over `0 .. nVars - 1`. -/
noncomputable def PNTree8.eval (nVars : Nat) (val : Nat → ℝ) (t : PNTree8) : ℝ :=
  ((List.range nVars).map (fun j => let p := t.get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j)).sum

theorem PNTree8.eval_empty (nVars : Nat) (val : Nat → ℝ) :
    PNTree8.eval nVars val .e = 0 := by
  unfold PNTree8.eval
  induction List.range nVars with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; simp [pnTree8_get3_empty]

private theorem sum_map_update_range {n k : Nat} (hk : k < n) (f : Nat → ℝ) (delta : ℝ) :
    ((List.range n).map (fun j => if j = k then f j + delta else f j)).sum =
      ((List.range n).map f).sum + delta := by
  have hgen : ∀ (l : List Nat), l.Nodup → k ∈ l →
      (l.map (fun j => if j = k then f j + delta else f j)).sum = (l.map f).sum + delta := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons a tl ih =>
      intro hnd hm
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · have hrest : tl.map (fun j => if j = k then f j + delta else f j) = tl.map f := by
          apply List.map_congr_left
          intro j hj; have hne : j ≠ k := fun heq => hnd.1 (heq ▸ hj); rw [ite_eq_right hne]
        simp only [List.map_cons, ↓reduceIte, List.sum_cons, hrest]; ring
      · have hne : a ≠ k := fun heq => hnd.1 (heq ▸ htl)
        simp only [List.map_cons, ite_eq_right hne, List.sum_cons, ih hnd.2 htl]; ring
  exact hgen (List.range n) List.nodup_range (List.mem_range.mpr hk)

theorem PNTree8.eval_addP {nVars : Nat} (val : Nat → ℝ) (t : PNTree8)
    (hwf : PNTree8.Wf t) {k d : Nat} (hlim : t.totP + d < PN_LIMIT) (hk : k < nVars) :
    PNTree8.eval nVars val (t.addP k d) = PNTree8.eval nVars val t + (d : ℝ) * val k := by
  unfold PNTree8.eval
  have hcongr : (List.range nVars).map (fun j => let p := (t.addP k d).get3 j; ((p.1 : ℝ) - (p.2 :
    ℝ)) * val j) =
      (List.range nVars).map (fun j => if j = k then ((t.get3 j).1 - (t.get3 j).2) * val j + (d : ℝ)
        * val k
        else ((t.get3 j).1 - (t.get3 j).2) * val j) := by
    apply List.map_congr_left
    intro j _
    rw [pnTree8_get3_addP hwf hlim j]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  rw [hcongr]
  exact sum_map_update_range hk (fun j => ((t.get3 j).1 - (t.get3 j).2) * val j) ((d : ℝ) * val k)

theorem PNTree8.eval_addN {nVars : Nat} (val : Nat → ℝ) (t : PNTree8)
    (hwf : PNTree8.Wf t) {k d : Nat} (hlim : t.totN + d < PN_LIMIT) (hk : k < nVars) :
    PNTree8.eval nVars val (t.addN k d) = PNTree8.eval nVars val t - (d : ℝ) * val k := by
  unfold PNTree8.eval
  have hcongr : (List.range nVars).map (fun j => let p := (t.addN k d).get3 j; ((p.1 : ℝ) - (p.2 :
    ℝ)) * val j) =
      (List.range nVars).map (fun j => if j = k then ((t.get3 j).1 - (t.get3 j).2) * val j + (-((d :
        ℝ) * val k))
        else ((t.get3 j).1 - (t.get3 j).2) * val j) := by
    apply List.map_congr_left
    intro j _
    rw [pnTree8_get3_addN hwf hlim j]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  rw [hcongr, sum_map_update_range hk (fun j => ((t.get3 j).1 - (t.get3 j).2) * val j) (-((d : ℝ) *
    val k))]
  ring

theorem addAccList_tot : ∀ (ks : List Nat) (d acc tot : Nat),
    (addAccList ks d acc tot).2 = tot + ks.length * d
  | [], _, _, tot => by simp [addAccList]
  | _ :: ks, d, acc, tot => by
      simp only [addAccList, List.length_cons, addAccList_tot, nat_add_eq]
      ring

private theorem addPList_eq_fold : ∀ (ks : List Nat) (d : Nat) (t : PNTree8),
    addPList ks d t = match ks with
      | [] => t
      | k :: rest => addPList rest d (t.addP k d)
  | [], _, ⟨_, _, _, _⟩ => rfl
  | _ :: _, _, ⟨_, _, _, _⟩ => rfl

private theorem addNList_eq_fold : ∀ (ks : List Nat) (d : Nat) (t : PNTree8),
    addNList ks d t = match ks with
      | [] => t
      | k :: rest => addNList rest d (t.addN k d)
  | [], _, ⟨_, _, _, _⟩ => rfl
  | _ :: _, _, ⟨_, _, _, _⟩ => rfl

theorem addPList_tot (ks : List Nat) (d : Nat) (t : PNTree8) :
    (addPList ks d t).totP = t.totP + ks.length * d ∧ (addPList ks d t).totN = t.totN :=
  ⟨addAccList_tot ks d t.accP t.totP, rfl⟩

theorem addNList_tot (ks : List Nat) (d : Nat) (t : PNTree8) :
    (addNList ks d t).totP = t.totP ∧ (addNList ks d t).totN = t.totN + ks.length * d :=
  ⟨rfl, addAccList_tot ks d t.accN t.totN⟩

theorem PNTree8.wf_eval_addPList {nVars : Nat} (val : Nat → ℝ) :
    ∀ (ks : List Nat) (d : Nat) (t : PNTree8),
      PNTree8.Wf t → (addPList ks d t).totP < PN_LIMIT → (∀ k ∈ ks, k < nVars) →
      PNTree8.Wf (addPList ks d t) ∧
      PNTree8.eval nVars val (addPList ks d t) =
        PNTree8.eval nVars val t + (d : ℝ) * (ks.map val).sum
  | [], _, t, hwf, _, _ => by
      rw [addPList_eq_fold]; exact ⟨hwf, by simp⟩
  | k :: ks, d, t, hwf, hlim, hks => by
      rw [addPList_eq_fold] at hlim ⊢
      have htot := (addPList_tot ks d (t.addP k d)).1
      have hstep_lim : t.totP + d < PN_LIMIT := by
        rw [htot] at hlim; dsimp only [PNTree8.addP] at hlim; rw [nat_add_eq] at hlim; omega
      have hwf1 := PNTree8.wf_addP (k := k) hwf hstep_lim
      have hev1 := PNTree8.eval_addP val t hwf hstep_lim (hks k (List.mem_cons_self ..))
      obtain ⟨hwf2, hev2⟩ := PNTree8.wf_eval_addPList val ks d (t.addP k d) hwf1 hlim
        (fun x hx => hks x (List.mem_cons_of_mem _ hx))
      refine ⟨hwf2, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [hev2, hev1]; ring

theorem PNTree8.wf_eval_addNList {nVars : Nat} (val : Nat → ℝ) :
    ∀ (ks : List Nat) (d : Nat) (t : PNTree8),
      PNTree8.Wf t → (addNList ks d t).totN < PN_LIMIT → (∀ k ∈ ks, k < nVars) →
      PNTree8.Wf (addNList ks d t) ∧
      PNTree8.eval nVars val (addNList ks d t) =
        PNTree8.eval nVars val t - (d : ℝ) * (ks.map val).sum
  | [], _, t, hwf, _, _ => by
      rw [addNList_eq_fold]; exact ⟨hwf, by simp⟩
  | k :: ks, d, t, hwf, hlim, hks => by
      rw [addNList_eq_fold] at hlim ⊢
      have htot := (addNList_tot ks d (t.addN k d)).2
      have hstep_lim : t.totN + d < PN_LIMIT := by
        rw [htot] at hlim; dsimp only [PNTree8.addN] at hlim; rw [nat_add_eq] at hlim; omega
      have hwf1 := PNTree8.wf_addN (k := k) hwf hstep_lim
      have hev1 := PNTree8.eval_addN val t hwf hstep_lim (hks k (List.mem_cons_self ..))
      obtain ⟨hwf2, hev2⟩ := PNTree8.wf_eval_addNList val ks d (t.addN k d) hwf1 hlim
        (fun x hx => hks x (List.mem_cons_of_mem _ hx))
      refine ⟨hwf2, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [hev2, hev1]; ring

/-- Unified row-step soundness predicate (monotonicity + carry-free `Wf` & `eval` bound). -/
abbrev PNTree8.StepBound (nVars : Nat) (val : Nat → ℝ) (t t' : PNTree8)
    (p gp gn gp' gn' : Nat) : Prop :=
  (t.totP ≤ t'.totP ∧ t.totN ≤ t'.totN) ∧
  (PNTree8.Wf t → t'.totP < PN_LIMIT ∧ t'.totN < PN_LIMIT →
    PNTree8.Wf t' ∧
    (10 : ℝ) ^ p * (PNTree8.eval nVars val t' - PNTree8.eval nVars val t) ≤
      ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)))

/-- First-order accumulated row-step predicate for zero-HO-unification outside-in peeling. -/
abbrev PNTree8.StepBoundAcc (nVars : Nat) (val : Nat → ℝ) (t0 t_cur : PNTree8)
    (acc : ℝ) (p gp gn gp' gn' : Nat) : Prop :=
  (t0.totP ≤ t_cur.totP ∧ t0.totN ≤ t_cur.totN) ∧
  (PNTree8.Wf t0 → t_cur.totP < PN_LIMIT ∧ t_cur.totN < PN_LIMIT →
    PNTree8.Wf t_cur ∧
    (10 : ℝ) ^ p * (PNTree8.eval nVars val t_cur + acc - PNTree8.eval nVars val t0) ≤
      ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)))

theorem PNTree8.stepBound_start {nVars : Nat} {val : Nat → ℝ} {t0 t' : PNTree8}
    {p gp gn gp' gn' : Nat}
    (h : PNTree8.StepBoundAcc nVars val t0 t' 0 p gp gn gp' gn') :
    PNTree8.StepBound nVars val t0 t' p gp gn gp' gn' :=
  ⟨h.1, fun hw hlim => by
    obtain ⟨hw', hineq⟩ := h.2 hw hlim
    exact ⟨hw', by simpa only [add_zero] using hineq⟩⟩

theorem PNTree8.stepBound_finish {nVars : Nat} {val : Nat → ℝ} {t0 : PNTree8}
    {acc : ℝ} {p gp gn gp' gn' : Nat}
    (h : (10 : ℝ) ^ p * acc ≤ ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ))) :
    PNTree8.StepBoundAcc nVars val t0 t0 acc p gp gn gp' gn' :=
  ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, fun hw _ => ⟨hw, by simpa only [add_sub_cancel_left] using h⟩⟩

/-- Outside-in first-order peel combinator for `PNTree8.addP`. -/
theorem PNTree8.peel_addP {nVars : Nat} {val : Nat → ℝ} {t0 t_in : PNTree8} {k d : Nat}
    {acc : ℝ} {p gp gn gp' gn' : Nat}
    (hk : k < nVars)
    (hcont : PNTree8.StepBoundAcc nVars val t0 t_in ((d : ℝ) * val k + acc) p gp gn gp' gn') :
    PNTree8.StepBoundAcc nVars val t0 (t_in.addP k d) acc p gp gn gp' gn' := by
  refine ⟨⟨by simp only [PNTree8.addP, nat_add_eq]; omega, hcont.1.2⟩, fun hw0 hlim => ?_⟩
  have hlt : t_in.totP + d < PN_LIMIT := by simpa [PNTree8.addP, nat_add_eq] using hlim.1
  obtain ⟨hwin, hp⟩ := hcont.2 hw0 ⟨by omega, hlim.2⟩
  refine ⟨PNTree8.wf_addP hwin hlt, ?_⟩
  rw [PNTree8.eval_addP val t_in hwin hlt hk]
  linarith

/-- Outside-in first-order peel combinator for `PNTree8.addN`. -/
theorem PNTree8.peel_addN {nVars : Nat} {val : Nat → ℝ} {t0 t_in : PNTree8} {k d : Nat}
    {acc : ℝ} {p gp gn gp' gn' : Nat}
    (hk : k < nVars)
    (hcont : PNTree8.StepBoundAcc nVars val t0 t_in (-((d : ℝ) * val k) + acc) p gp gn gp' gn') :
    PNTree8.StepBoundAcc nVars val t0 (t_in.addN k d) acc p gp gn gp' gn' := by
  refine ⟨⟨hcont.1.1, by simp only [PNTree8.addN, nat_add_eq]; omega⟩, fun hw0 hlim => ?_⟩
  have hlt : t_in.totN + d < PN_LIMIT := by simpa [PNTree8.addN, nat_add_eq] using hlim.2
  obtain ⟨hwin, hp⟩ := hcont.2 hw0 ⟨hlim.1, by omega⟩
  refine ⟨PNTree8.wf_addN hwin hlt, ?_⟩
  rw [PNTree8.eval_addN val t_in hwin hlt hk]
  linarith

/-- Outside-in first-order peel combinator for `addPList`. -/
theorem PNTree8.peel_addPList {nVars : Nat} {val : Nat → ℝ} {t0 t_in : PNTree8} {ks : List Nat} {d :
  Nat}
    {acc : ℝ} {p gp gn gp' gn' : Nat}
    (hks : ∀ k ∈ ks, k < nVars)
    (hcont : PNTree8.StepBoundAcc nVars val t0 t_in ((d : ℝ) * (ks.map val).sum + acc) p gp gn gp'
      gn') :
    PNTree8.StepBoundAcc nVars val t0 (addPList ks d t_in) acc p gp gn gp' gn' := by
  have htot := addPList_tot ks d t_in
  refine ⟨⟨by omega, by omega⟩, fun hw0 hlim => ?_⟩
  obtain ⟨hwin, hp⟩ := hcont.2 hw0 ⟨by omega, by omega⟩
  obtain ⟨hw2, hev2⟩ := PNTree8.wf_eval_addPList val ks d t_in hwin hlim.1 hks
  exact ⟨hw2, by rw [hev2]; linarith⟩

/-- Outside-in first-order peel combinator for `addNList`. -/
theorem PNTree8.peel_addNList {nVars : Nat} {val : Nat → ℝ} {t0 t_in : PNTree8} {ks : List Nat} {d :
  Nat}
    {acc : ℝ} {p gp gn gp' gn' : Nat}
    (hks : ∀ k ∈ ks, k < nVars)
    (hcont : PNTree8.StepBoundAcc nVars val t0 t_in (-((d : ℝ) * (ks.map val).sum) + acc) p gp gn
      gp' gn') :
    PNTree8.StepBoundAcc nVars val t0 (addNList ks d t_in) acc p gp gn gp' gn' := by
  have htot := addNList_tot ks d t_in
  refine ⟨⟨by omega, by omega⟩, fun hw0 hlim => ?_⟩
  obtain ⟨hwin, hp⟩ := hcont.2 hw0 ⟨by omega, by omega⟩
  obtain ⟨hw2, hev2⟩ := PNTree8.wf_eval_addNList val ks d t_in hwin hlim.2 hks
  exact ⟨hw2, by rw [hev2]; linarith⟩

/-! ## §3 Bottom-Up Non-Recursive `L8` Specification -/

private theorem land7_eq_mod8 (k : Nat) : Nat.land k 7 = k % 8 := by
  rw [nat_land_eq, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem shr3_eq_div8 (k : Nat) : Nat.shiftRight k 3 = k / 8 :=
  Nat.shiftRight_eq_div_pow k 3

private theorem shr6_eq_div64 (k : Nat) : Nat.shiftRight k 6 = k / 64 :=
  Nat.shiftRight_eq_div_pow k 6

theorem L8.take8_spec {α : Type} (xs : List α) (defv : α) :
    (L8.take8 xs).2 = xs.drop 8 ∧
    ∀ {i : Nat}, i < 8 → (hi : i < xs.length) → (L8.take8 xs).1.get1D i defv = xs[i] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (refine ⟨rfl, fun {i} hi8 hi => ?_⟩; interval_cases i <;> simp [L8.take8, L8.get1D] at hi ⊢)

private theorem drop_nil_length_le {α : Type} {xs : List α} {n : Nat} (h : xs.drop n = []) :
    xs.length ≤ n := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at this
  omega

theorem L8.take64_spec {α : Type} (xs : List α) (defv : α) :
    (L8.take64 xs).2 = xs.drop 64 ∧
    ∀ {i : Nat}, i < 64 → (hi : i < xs.length) →
      (L8.take64 xs).1.get2D (i / 8) (i % 8) defv = xs[i] := by
  cases xs with
  | nil => exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons a rest =>
    have hstep : ∀ {k : Nat} {l : List α} (c : L8 α),
        (∀ {j : Nat}, j < 8 → (hj : j < l.length) → c.get1D j defv = l[j]) →
        l = (a :: rest).drop (8 * k) →
        ∀ {i : Nat}, i / 8 = k → (hi : i < (a :: rest).length) →
          c.get1D (i % 8) defv = (a :: rest)[i] := by
      intro k l c hc hl i hik hi
      have hmod : i % 8 < 8 := Nat.mod_lt _ (by omega)
      have hlen : i % 8 < l.length := by rw [hl, List.length_drop]; omega
      rw [hc hmod hlen]
      subst hl; simp only [List.getElem_drop]; congr 1; omega
    unfold L8.take64; dsimp only
    have h0 := L8.take8_spec (a :: rest) defv
    rcases ht0 : L8.take8 (a :: rest) with ⟨c0, r0⟩
    rw [ht0] at h0; dsimp only at h0 ⊢
    cases hr0 : r0 with
    | nil =>
      have hle : (a :: rest).length ≤ 8 := drop_nil_length_le (h0.1.symm.trans hr0)
      refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
      have hq : i / 8 < 1 := by omega
      interval_cases hq0 : i / 8
      · simp only [L8.get2D]
        exact hstep c0 h0.2 (by simp) hq0 hi
    | cons b1 t1 =>
      have hl1 : (b1 :: t1) = (a :: rest).drop 8 := by
        exact hr0.symm.trans h0.1
      have h1 := L8.take8_spec (b1 :: t1) defv
      rcases ht1 : L8.take8 (b1 :: t1) with ⟨c1, r1⟩
      rw [ht1] at h1; dsimp only at h1 ⊢
      cases hr1 : r1 with
      | nil =>
        have hle : (a :: rest).length ≤ 16 := by
          have := drop_nil_length_le (h1.1.symm.trans hr1); rw [hl1, List.length_drop] at this;
            omega
        refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
        have hq : i / 8 < 2 := by omega
        interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
        · exact hstep c0 h0.2 (by simp) hq0 hi
        · exact hstep c1 h1.2 hl1 hq0 hi
      | cons b2 t2 =>
        have hl2 : (b2 :: t2) = (a :: rest).drop 16 := by
          rw [← hr1, h1.1, hl1, List.drop_drop]
        have h2 := L8.take8_spec (b2 :: t2) defv
        rcases ht2 : L8.take8 (b2 :: t2) with ⟨c2, r2⟩
        rw [ht2] at h2; dsimp only at h2 ⊢
        cases hr2 : r2 with
        | nil =>
          have hle : (a :: rest).length ≤ 24 := by
            have := drop_nil_length_le (h2.1.symm.trans hr2); rw [hl2, List.length_drop] at this;
              omega
          refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
          have hq : i / 8 < 3 := by omega
          interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
          · exact hstep c0 h0.2 (by simp) hq0 hi
          · exact hstep c1 h1.2 hl1 hq0 hi
          · exact hstep c2 h2.2 hl2 hq0 hi
        | cons b3 t3 =>
          have hl3 : (b3 :: t3) = (a :: rest).drop 24 := by
            rw [← hr2, h2.1, hl2, List.drop_drop]
          have h3 := L8.take8_spec (b3 :: t3) defv
          rcases ht3 : L8.take8 (b3 :: t3) with ⟨c3, r3⟩
          rw [ht3] at h3; dsimp only at h3 ⊢
          cases hr3 : r3 with
          | nil =>
            have hle : (a :: rest).length ≤ 32 := by
              have := drop_nil_length_le (h3.1.symm.trans hr3); rw [hl3, List.length_drop] at this;
                omega
            refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
            have hq : i / 8 < 4 := by omega
            interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
            · exact hstep c0 h0.2 (by simp) hq0 hi
            · exact hstep c1 h1.2 hl1 hq0 hi
            · exact hstep c2 h2.2 hl2 hq0 hi
            · exact hstep c3 h3.2 hl3 hq0 hi
          | cons b4 t4 =>
            have hl4 : (b4 :: t4) = (a :: rest).drop 32 := by
              rw [← hr3, h3.1, hl3, List.drop_drop]
            have h4 := L8.take8_spec (b4 :: t4) defv
            rcases ht4 : L8.take8 (b4 :: t4) with ⟨c4, r4⟩
            rw [ht4] at h4; dsimp only at h4 ⊢
            cases hr4 : r4 with
            | nil =>
              have hle : (a :: rest).length ≤ 40 := by
                have hlength := drop_nil_length_le (h4.1.symm.trans hr4)
                rw [hl4, List.length_drop] at hlength
                omega
              refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
              have hq : i / 8 < 5 := by omega
              interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
              · exact hstep c0 h0.2 (by simp) hq0 hi
              · exact hstep c1 h1.2 hl1 hq0 hi
              · exact hstep c2 h2.2 hl2 hq0 hi
              · exact hstep c3 h3.2 hl3 hq0 hi
              · exact hstep c4 h4.2 hl4 hq0 hi
            | cons b5 t5 =>
              have hl5 : (b5 :: t5) = (a :: rest).drop 40 := by
                rw [← hr4, h4.1, hl4, List.drop_drop]
              have h5 := L8.take8_spec (b5 :: t5) defv
              rcases ht5 : L8.take8 (b5 :: t5) with ⟨c5, r5⟩
              rw [ht5] at h5; dsimp only at h5 ⊢
              cases hr5 : r5 with
              | nil =>
                have hle : (a :: rest).length ≤ 48 := by
                  have hlength := drop_nil_length_le (h5.1.symm.trans hr5)
                  rw [hl5, List.length_drop] at hlength
                  omega
                refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
                have hq : i / 8 < 6 := by omega
                interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
                · exact hstep c0 h0.2 (by simp) hq0 hi
                · exact hstep c1 h1.2 hl1 hq0 hi
                · exact hstep c2 h2.2 hl2 hq0 hi
                · exact hstep c3 h3.2 hl3 hq0 hi
                · exact hstep c4 h4.2 hl4 hq0 hi
                · exact hstep c5 h5.2 hl5 hq0 hi
              | cons b6 t6 =>
                have hl6 : (b6 :: t6) = (a :: rest).drop 48 := by
                  rw [← hr5, h5.1, hl5, List.drop_drop]
                have h6 := L8.take8_spec (b6 :: t6) defv
                rcases ht6 : L8.take8 (b6 :: t6) with ⟨c6, r6⟩
                rw [ht6] at h6; dsimp only at h6 ⊢
                cases hr6 : r6 with
                | nil =>
                  have hle : (a :: rest).length ≤ 56 := by
                    have hlength := drop_nil_length_le (h6.1.symm.trans hr6)
                    rw [hl6, List.length_drop] at hlength
                    omega
                  refine ⟨by rw [List.drop_eq_nil_of_le (by omega)], fun {i} _ hi => ?_⟩
                  have hq : i / 8 < 7 := by omega
                  interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
                  · exact hstep c0 h0.2 (by simp) hq0 hi
                  · exact hstep c1 h1.2 hl1 hq0 hi
                  · exact hstep c2 h2.2 hl2 hq0 hi
                  · exact hstep c3 h3.2 hl3 hq0 hi
                  · exact hstep c4 h4.2 hl4 hq0 hi
                  · exact hstep c5 h5.2 hl5 hq0 hi
                  · exact hstep c6 h6.2 hl6 hq0 hi
                | cons b7 t7 =>
                  have hl7 : (b7 :: t7) = (a :: rest).drop 56 := by
                    rw [← hr6, h6.1, hl6, List.drop_drop]
                  have h7 := L8.take8_spec (b7 :: t7) defv
                  rcases ht7 : L8.take8 (b7 :: t7) with ⟨c7, r7⟩
                  rw [ht7] at h7; dsimp only at h7 ⊢
                  refine ⟨by rw [h7.1, hl7, List.drop_drop], fun {i} hi64 hi => ?_⟩
                  have hq : i / 8 < 8 := by omega
                  interval_cases hq0 : i / 8 <;> simp only [L8.get2D]
                  · exact hstep c0 h0.2 (by simp) hq0 hi
                  · exact hstep c1 h1.2 hl1 hq0 hi
                  · exact hstep c2 h2.2 hl2 hq0 hi
                  · exact hstep c3 h3.2 hl3 hq0 hi
                  · exact hstep c4 h4.2 hl4 hq0 hi
                  · exact hstep c5 h5.2 hl5 hq0 hi
                  · exact hstep c6 h6.2 hl6 hq0 hi
                  · exact hstep c7 h7.2 hl7 hq0 hi

theorem L8.ofList_getD2 {α : Type} (xs : List α) (defv : α)
    (hlen : xs.length ≤ 64) {i : Nat} (hi : i < xs.length) :
    (L8.ofList 2 xs).getD 2 i defv = xs[i] := by
  unfold L8.ofList L8.getD
  simp only [shr3_eq_div8, land7_eq_mod8]
  exact (L8.take64_spec xs defv).2 (by omega) hi

theorem L8.ofList_getD3 {α : Type} (xs : List α) (defv : α)
    (hlen : xs.length ≤ 512) {i : Nat} (hi : i < xs.length) :
    (L8.ofList 3 xs).getD 3 i defv = xs[i] := by
  cases xs with
  | nil => cases hi
  | cons a rest =>
    have hstep : ∀ {k : Nat} {l : List α} (c : L8 α),
        (∀ {j : Nat}, j < 64 → (hj : j < l.length) → c.get2D (j / 8) (j % 8) defv = l[j]) →
        l = (a :: rest).drop (64 * k) →
        ∀ {i : Nat}, i / 64 = k → (hi : i < (a :: rest).length) →
          c.get2D ((i / 8) % 8) (i % 8) defv = (a :: rest)[i] := by
      intro k l c hc hl i hik hi
      have hmod : i % 64 < 64 := Nat.mod_lt _ (by omega)
      have hlen : i % 64 < l.length := by rw [hl, List.length_drop]; omega
      have h1 : (i % 64) / 8 = (i / 8) % 8 := by omega
      have h2 : (i % 64) % 8 = i % 8 := by omega
      rw [← h1, ← h2, hc hmod hlen]
      subst hl; simp only [List.getElem_drop]; congr 1; omega
    unfold L8.ofList L8.getD
    simp only [shr6_eq_div64, shr3_eq_div8, land7_eq_mod8]
    have h0 := L8.take64_spec (a :: rest) defv
    rcases ht0 : L8.take64 (a :: rest) with ⟨c0, r0⟩
    rw [ht0] at h0; dsimp only at h0 ⊢
    cases hr0 : r0 with
    | nil =>
      have hle : (a :: rest).length ≤ 64 := drop_nil_length_le (h0.1.symm.trans hr0)
      have hq : i / 64 < 1 := by omega
      interval_cases hq0 : i / 64
      · exact hstep c0 h0.2 (by simp) hq0 hi
    | cons b1 t1 =>
      have hl1 : (b1 :: t1) = (a :: rest).drop 64 := by
        exact hr0.symm.trans h0.1
      have h1 := L8.take64_spec (b1 :: t1) defv
      rcases ht1 : L8.take64 (b1 :: t1) with ⟨c1, r1⟩
      rw [ht1] at h1; dsimp only at h1 ⊢
      cases hr1 : r1 with
      | nil =>
        have hle : (a :: rest).length ≤ 128 := by
          have := drop_nil_length_le (h1.1.symm.trans hr1); rw [hl1, List.length_drop] at this;
            omega
        have hq : i / 64 < 2 := by omega
        interval_cases hq0 : i / 64
        · exact hstep c0 h0.2 (by simp) hq0 hi
        · exact hstep c1 h1.2 hl1 hq0 hi
      | cons b2 t2 =>
        have hl2 : (b2 :: t2) = (a :: rest).drop 128 := by
          rw [← hr1, h1.1, hl1, List.drop_drop]
        have h2 := L8.take64_spec (b2 :: t2) defv
        rcases ht2 : L8.take64 (b2 :: t2) with ⟨c2, r2⟩
        rw [ht2] at h2; dsimp only at h2 ⊢
        cases hr2 : r2 with
        | nil =>
          have hle : (a :: rest).length ≤ 192 := by
            have := drop_nil_length_le (h2.1.symm.trans hr2); rw [hl2, List.length_drop] at this;
              omega
          have hq : i / 64 < 3 := by omega
          interval_cases hq0 : i / 64
          · exact hstep c0 h0.2 (by simp) hq0 hi
          · exact hstep c1 h1.2 hl1 hq0 hi
          · exact hstep c2 h2.2 hl2 hq0 hi
        | cons b3 t3 =>
          have hl3 : (b3 :: t3) = (a :: rest).drop 192 := by
            rw [← hr2, h2.1, hl2, List.drop_drop]
          have h3 := L8.take64_spec (b3 :: t3) defv
          rcases ht3 : L8.take64 (b3 :: t3) with ⟨c3, r3⟩
          rw [ht3] at h3; dsimp only at h3 ⊢
          cases hr3 : r3 with
          | nil =>
            have hle : (a :: rest).length ≤ 256 := by
              have := drop_nil_length_le (h3.1.symm.trans hr3); rw [hl3, List.length_drop] at this;
                omega
            have hq : i / 64 < 4 := by omega
            interval_cases hq0 : i / 64
            · exact hstep c0 h0.2 (by simp) hq0 hi
            · exact hstep c1 h1.2 hl1 hq0 hi
            · exact hstep c2 h2.2 hl2 hq0 hi
            · exact hstep c3 h3.2 hl3 hq0 hi
          | cons b4 t4 =>
            have hl4 : (b4 :: t4) = (a :: rest).drop 256 := by
              rw [← hr3, h3.1, hl3, List.drop_drop]
            have h4 := L8.take64_spec (b4 :: t4) defv
            rcases ht4 : L8.take64 (b4 :: t4) with ⟨c4, r4⟩
            rw [ht4] at h4; dsimp only at h4 ⊢
            cases hr4 : r4 with
            | nil =>
              have hle : (a :: rest).length ≤ 320 := by
                have hlength := drop_nil_length_le (h4.1.symm.trans hr4)
                rw [hl4, List.length_drop] at hlength
                omega
              have hq : i / 64 < 5 := by omega
              interval_cases hq0 : i / 64
              · exact hstep c0 h0.2 (by simp) hq0 hi
              · exact hstep c1 h1.2 hl1 hq0 hi
              · exact hstep c2 h2.2 hl2 hq0 hi
              · exact hstep c3 h3.2 hl3 hq0 hi
              · exact hstep c4 h4.2 hl4 hq0 hi
            | cons b5 t5 =>
              have hl5 : (b5 :: t5) = (a :: rest).drop 320 := by
                rw [← hr4, h4.1, hl4, List.drop_drop]
              have h5 := L8.take64_spec (b5 :: t5) defv
              rcases ht5 : L8.take64 (b5 :: t5) with ⟨c5, r5⟩
              rw [ht5] at h5; dsimp only at h5 ⊢
              cases hr5 : r5 with
              | nil =>
                have hle : (a :: rest).length ≤ 384 := by
                  have hlength := drop_nil_length_le (h5.1.symm.trans hr5)
                  rw [hl5, List.length_drop] at hlength
                  omega
                have hq : i / 64 < 6 := by omega
                interval_cases hq0 : i / 64
                · exact hstep c0 h0.2 (by simp) hq0 hi
                · exact hstep c1 h1.2 hl1 hq0 hi
                · exact hstep c2 h2.2 hl2 hq0 hi
                · exact hstep c3 h3.2 hl3 hq0 hi
                · exact hstep c4 h4.2 hl4 hq0 hi
                · exact hstep c5 h5.2 hl5 hq0 hi
              | cons b6 t6 =>
                have hl6 : (b6 :: t6) = (a :: rest).drop 384 := by
                  rw [← hr5, h5.1, hl5, List.drop_drop]
                have h6 := L8.take64_spec (b6 :: t6) defv
                rcases ht6 : L8.take64 (b6 :: t6) with ⟨c6, r6⟩
                rw [ht6] at h6; dsimp only at h6 ⊢
                cases hr6 : r6 with
                | nil =>
                  have hle : (a :: rest).length ≤ 448 := by
                    have hlength := drop_nil_length_le (h6.1.symm.trans hr6)
                    rw [hl6, List.length_drop] at hlength
                    omega
                  have hq : i / 64 < 7 := by omega
                  interval_cases hq0 : i / 64
                  · exact hstep c0 h0.2 (by simp) hq0 hi
                  · exact hstep c1 h1.2 hl1 hq0 hi
                  · exact hstep c2 h2.2 hl2 hq0 hi
                  · exact hstep c3 h3.2 hl3 hq0 hi
                  · exact hstep c4 h4.2 hl4 hq0 hi
                  · exact hstep c5 h5.2 hl5 hq0 hi
                  · exact hstep c6 h6.2 hl6 hq0 hi
                | cons b7 t7 =>
                  have hl7 : (b7 :: t7) = (a :: rest).drop 448 := by
                    rw [← hr6, h6.1, hl6, List.drop_drop]
                  have h7 := L8.take64_spec (b7 :: t7) defv
                  rcases ht7 : L8.take64 (b7 :: t7) with ⟨c7, r7⟩
                  rw [ht7] at h7; dsimp only at h7 ⊢
                  have hq : i / 64 < 8 := by omega
                  interval_cases hq0 : i / 64
                  · exact hstep c0 h0.2 (by simp) hq0 hi
                  · exact hstep c1 h1.2 hl1 hq0 hi
                  · exact hstep c2 h2.2 hl2 hq0 hi
                  · exact hstep c3 h3.2 hl3 hq0 hi
                  · exact hstep c4 h4.2 hl4 hq0 hi
                  · exact hstep c5 h5.2 hl5 hq0 hi
                  · exact hstep c6 h6.2 hl6 hq0 hi
                  · exact hstep c7 h7.2 hl7 hq0 hi

/-! ## §4 Contiguous Linear-Sweep `autoCloseBounds` Soundness -/

private theorem shr_128_step (a off : Nat) :
    Nat.shiftRight (Nat.shiftRight a (128 * off)) 128 = Nat.shiftRight a (128 * (off + 1)) := by
  simp only [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [show 128 * off + 128 = 128 * (off + 1) by omega]

private theorem shr_add_mul (a off k : Nat) :
    Nat.shiftRight (Nat.shiftRight a (128 * off)) (128 * k) = Nat.shiftRight a (128 * (off + k)) :=
      by
  simp only [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [show 128 * off + 128 * k = 128 * (off + k) by omega]

private theorem range_shift_succ (base k : Nat) (f : Nat → ℝ) :
    ((List.range (k + 1)).map (fun j => f (base + j))).sum =
      f base + ((List.range k).map (fun j => f (base + 1 + j))).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro j _; simp only [Function.comp_apply]; congr 1; omega

/-- Single-slot bound closing lemma. -/
theorem closeSlot_sound (pos neg lo hi gp gn : Nat) (S x : ℝ)
    (hlo : (lo : ℝ) ≤ S * x) (hhi : S * x ≤ (hi : ℝ)) :
    let (gp', gn') := closeSlot pos neg lo hi gp gn
    ((gp : ℝ) - (gn : ℝ)) - S * ((pos : ℝ) - (neg : ℝ)) * x ≤ (gp' : ℝ) - (gn' : ℝ) := by
  unfold closeSlot
  dsimp only
  by_cases hle : Nat.ble neg pos = true
  · rw [ite_eq_left hle]
    have hnp : neg ≤ pos := Nat.ble_eq.mp hle
    have hsub : ((Nat.sub pos neg : Nat) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      rw [nat_sub_eq, Nat.cast_sub hnp]
    have hnn : (0 : ℝ) ≤ (pos : ℝ) - (neg : ℝ) := by
      have : (neg : ℝ) ≤ (pos : ℝ) := Nat.cast_le.mpr hnp; linarith
    simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hsub]
    nlinarith
  · rw [ite_eq_right hle]
    have hpn : pos < neg := by
      have := Bool.eq_false_iff.mpr hle
      have : ¬(neg ≤ pos) := fun h => by rw [Nat.ble_eq.mpr h] at this; cases this
      omega
    have hsub : ((Nat.sub neg pos : Nat) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      rw [nat_sub_eq, Nat.cast_sub (le_of_lt hpn)]
    have hnn : (0 : ℝ) ≤ (neg : ℝ) - (pos : ℝ) := by
      have : (pos : ℝ) ≤ (neg : ℝ) := Nat.cast_le.mpr (le_of_lt hpn); linarith
    simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hsub]
    nlinarith

/-- Linear sweep for `yn` block. -/
theorem closeSeqYn_sound (t : PNTree8) (dps : DenseDynState) (c200 c218 c236 c252 : Nat)
    (S : ℝ) (val : Nat → ℝ) :
    ∀ (off : Nat) (vs : List Nat) (gp gn : Nat),
      (∀ (j : Nat) (hj : j < vs.length),
        let v := vs[j]
        let loYn := if bitTest dps.ynGe236 v then c236 else if bitTest dps.ynGe218 v then c218 else
          c200
        let hiYn := if bitTest dps.ynLe218 v then c218 else if bitTest dps.ynLe236 v then c236 else
          c252
        (loYn : ℝ) ≤ S * val (off + j) ∧ S * val (off + j) ≤ (hiYn : ℝ)) →
      let res := closeSeqYn dps c200 c218 c236 c252 vs
        (Nat.shiftRight t.accP (128 * off)) (Nat.shiftRight t.accN (128 * off)) gp gn
      res.1 = Nat.shiftRight t.accP (128 * (off + vs.length)) ∧
      res.2.1 = Nat.shiftRight t.accN (128 * (off + vs.length)) ∧
      ((gp : ℝ) - (gn : ℝ)) -
        S * ((List.range vs.length).map (fun j =>
          let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))).sum ≤
        (res.2.2.1 : ℝ) - (res.2.2.2 : ℝ) := by
  intro off vs
  induction vs generalizing off with
  | nil => intro gp gn _; simp [closeSeqYn]
  | cons v rest ih =>
    intro gp gn hb
    unfold closeSeqYn
    have hb0 := hb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hb0
    set loYn := if bitTest dps.ynGe236 v then c236 else if bitTest dps.ynGe218 v then c218 else c200
    set hiYn := if bitTest dps.ynLe218 v then c218 else if bitTest dps.ynLe236 v then c236 else c252
    set pos := Nat.land (Nat.shiftRight t.accP (128 * off)) PN_MASK
    set neg := Nat.land (Nat.shiftRight t.accN (128 * off)) PN_MASK
    set pr := closeSlot pos neg loYn hiYn gp gn
    have hstep := closeSlot_sound pos neg loYn hiYn gp gn S (val off) hb0.1 hb0.2
    have hrec := ih (off + 1) pr.1 pr.2 (fun j hj => by
      have h := hb (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, show off + (j + 1) = off + 1 + j by omega] at h
      exact h)
    rw [shr_128_step, shr_128_step]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.length_cons, show off + (rest.length + 1) = off + 1 + rest.length by omega]
      using hrec.1
    · simpa only [List.length_cons, show off + (rest.length + 1) = off + 1 + rest.length by omega]
      using hrec.2.1
    · simp only [List.length_cons]
      rw [range_shift_succ off rest.length (fun k => let p := t.get3 k; ((p.1 : ℝ) - (p.2 : ℝ)) *
        val k)]
      have hget0 : t.get3 off = (pos, neg) := by
        rw [pnTree8_get3_eq, ← pnSlot_eq_land_shr_mul, ← pnSlot_eq_land_shr_mul]
      rw [hget0]
      dsimp only [pr] at hstep hrec ⊢
      linarith [hrec.2.2]

/-- Linear sweep for `ln` block with inline `sRowSub` objective subtraction! -/
theorem closeSeqLn_sound (t : PNTree8) (sBnd sRowSub : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (k off gp gn : Nat),
      (∀ j < k, (0 : ℝ) ≤ S * val (off + j) ∧ S * val (off + j) ≤ (sBnd : ℝ)) →
      let res := closeSeqLn sBnd sRowSub k
        (Nat.shiftRight t.accP (128 * off)) (Nat.shiftRight t.accN (128 * off)) gp
      res.1 = Nat.shiftRight t.accP (128 * (off + k)) ∧
      res.2.1 = Nat.shiftRight t.accN (128 * (off + k)) ∧
      ((gp : ℝ) - (gn : ℝ)) -
        S * (((List.range k).map (fun j =>
              let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))).sum -
             (sRowSub : ℝ) * ((List.range k).map (fun j => val (off + j))).sum) ≤
        (res.2.2 : ℝ) - (gn : ℝ) := by
  intro k
  induction k with
  | zero => intro off gp gn _; simp [closeSeqLn]
  | succ k ih =>
    intro off gp gn hb
    unfold closeSeqLn
    have hb0 := hb 0 (by omega)
    simp only [Nat.add_zero] at hb0
    set pos := Nat.land (Nat.shiftRight t.accP (128 * off)) PN_MASK
    set neg0 := Nat.land (Nat.shiftRight t.accN (128 * off)) PN_MASK
    set neg := Nat.add neg0 sRowSub
    set gp' := if Nat.blt pos neg then Nat.add gp (Nat.mul (Nat.sub neg pos) sBnd) else gp
    have hstep : ((gp : ℝ) - (gn : ℝ)) - S * ((pos : ℝ) - (neg : ℝ)) * val off ≤ (gp' : ℝ) - (gn :
      ℝ) := by
      dsimp only [gp']
      by_cases hlt : Nat.blt pos neg = true
      · rw [ite_eq_left hlt]
        have hpn : pos < neg := Nat.blt_eq.mp hlt
        have hsub : ((Nat.sub neg pos : Nat) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
          rw [nat_sub_eq, Nat.cast_sub (le_of_lt hpn)]
        have hnn : (0 : ℝ) ≤ (neg : ℝ) - (pos : ℝ) := by
          have : (pos : ℝ) ≤ (neg : ℝ) := Nat.cast_le.mpr (le_of_lt hpn); linarith
        simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hsub]
        nlinarith
      · rw [ite_eq_right hlt]
        have hnp : neg ≤ pos := by
          have := Bool.eq_false_iff.mpr hlt
          have : ¬(pos < neg) := fun h => by rw [Nat.blt_eq.mpr h] at this; cases this
          omega
        have hnn : (0 : ℝ) ≤ (pos : ℝ) - (neg : ℝ) := by
          have : (neg : ℝ) ≤ (pos : ℝ) := Nat.cast_le.mpr hnp; linarith
        nlinarith
    have hrec := ih (off + 1) gp' gn (fun j hj => by
      have h := hb (j + 1) (by omega)
      rwa [show off + (j + 1) = off + 1 + j by omega] at h)
    rw [shr_128_step, shr_128_step]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [show off + (k + 1) = off + 1 + k by omega] using hrec.1
    · simpa only [show off + (k + 1) = off + 1 + k by omega] using hrec.2.1
    · rw [range_shift_succ off k (fun j => let p := t.get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j),
          range_shift_succ off k val]
      have hget0 : t.get3 off = (pos, neg0) := by
        rw [pnTree8_get3_eq, ← pnSlot_eq_land_shr_mul, ← pnSlot_eq_land_shr_mul]
      have hneg_cast : (neg : ℝ) = (neg0 : ℝ) + (sRowSub : ℝ) := by
        simp only [neg, nat_add_eq, Nat.cast_add]
      rw [hget0]
      rw [hneg_cast] at hstep
      linarith [hrec.2.2]

/-- Linear sweep for constant-bound block (`rho`). -/
theorem closeSeqConst_sound (t : PNTree8) (lo hi : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (k off gp gn : Nat),
      (∀ j < k, (lo : ℝ) ≤ S * val (off + j) ∧ S * val (off + j) ≤ (hi : ℝ)) →
      let res := closeSeqConst lo hi k
        (Nat.shiftRight t.accP (128 * off)) (Nat.shiftRight t.accN (128 * off)) gp gn
      res.1 = Nat.shiftRight t.accP (128 * (off + k)) ∧
      res.2.1 = Nat.shiftRight t.accN (128 * (off + k)) ∧
      ((gp : ℝ) - (gn : ℝ)) -
        S * ((List.range k).map (fun j =>
          let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))).sum ≤
        (res.2.2.1 : ℝ) - (res.2.2.2 : ℝ) := by
  intro k
  induction k with
  | zero => intro off gp gn _; simp [closeSeqConst]
  | succ k ih =>
    intro off gp gn hb
    unfold closeSeqConst
    have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
    set pos := Nat.land (Nat.shiftRight t.accP (128 * off)) PN_MASK
    set neg := Nat.land (Nat.shiftRight t.accN (128 * off)) PN_MASK
    set pr := closeSlot pos neg lo hi gp gn
    have hstep := closeSlot_sound pos neg lo hi gp gn S (val off) hb0.1 hb0.2
    have hrec := ih (off + 1) pr.1 pr.2 (fun j hj => by
      have h := hb (j + 1) (by omega)
      rwa [show off + (j + 1) = off + 1 + j by omega] at h)
    rw [shr_128_step, shr_128_step]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [show off + (k + 1) = off + 1 + k by omega] using hrec.1
    · simpa only [show off + (k + 1) = off + 1 + k by omega] using hrec.2.1
    · rw [range_shift_succ off k (fun j => let p := t.get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j)]
      have hget0 : t.get3 off = (pos, neg) := by
        rw [pnTree8_get3_eq, ← pnSlot_eq_land_shr_mul, ← pnSlot_eq_land_shr_mul]
      rw [hget0]; dsimp only [pr] at hstep hrec ⊢; linarith [hrec.2.2]

/-- Linear sweep for `ye` block (walking `edgeClasses`). -/
theorem closeSeqYe_sound (t : PNTree8) (dps : DenseDynState)
    (c200 c225 c252 c300 s8Lo s8Hi : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (off ei : Nat) (ecs : List Nat) (gp gn : Nat),
      (∀ (j : Nat) (hj : j < ecs.length),
        let ec := ecs[j]
        let (lo, hi) :=
          if Nat.beq ec 2 then (s8Lo, c300)
          else if Nat.beq ec 1 then (c252, s8Hi)
          else (if bitTest dps.yeGe225 (ei + j) then c225 else c200,
                if bitTest dps.yeLe225 (ei + j) then c225 else c252)
        (lo : ℝ) ≤ S * val (off + j) ∧ S * val (off + j) ≤ (hi : ℝ)) →
      let res := closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi ei ecs
        (Nat.shiftRight t.accP (128 * off)) (Nat.shiftRight t.accN (128 * off)) gp gn
      res.1 = Nat.shiftRight t.accP (128 * (off + ecs.length)) ∧
      res.2.1 = Nat.shiftRight t.accN (128 * (off + ecs.length)) ∧
      ((gp : ℝ) - (gn : ℝ)) -
        S * ((List.range ecs.length).map (fun j =>
          let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))).sum ≤
        (res.2.2.1 : ℝ) - (res.2.2.2 : ℝ) := by
  intro off ei ecs
  induction ecs generalizing off ei with
  | nil => intro gp gn _; simp [closeSeqYe]
  | cons ec rest ih =>
    intro gp gn hb
    unfold closeSeqYe
    have hb0 := hb 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at hb0
    set pos := Nat.land (Nat.shiftRight t.accP (128 * off)) PN_MASK
    set neg := Nat.land (Nat.shiftRight t.accN (128 * off)) PN_MASK
    set lh := if Nat.beq ec 2 then (s8Lo, c300)
      else if Nat.beq ec 1 then (c252, s8Hi)
      else (if bitTest dps.yeGe225 ei then c225 else c200,
            if bitTest dps.yeLe225 ei then c225 else c252)
    set pr := closeSlot pos neg lh.1 lh.2 gp gn
    have hstep := closeSlot_sound pos neg lh.1 lh.2 gp gn S (val off) hb0.1 hb0.2
    have hrec := ih (off + 1) (ei + 1) pr.1 pr.2 (fun j hj => by
      have h := hb (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, show off + (j + 1) = off + 1 + j by omega,
                 show ei + (j + 1) = ei + 1 + j by omega] at h
      exact h)
    rw [shr_128_step, shr_128_step]
    simp only [nat_add_eq]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.length_cons, show off + (rest.length + 1) = off + 1 + rest.length by omega]
      using hrec.1
    · simpa only [List.length_cons, show off + (rest.length + 1) = off + 1 + rest.length by omega]
      using hrec.2.1
    · simp only [List.length_cons]
      rw [range_shift_succ off rest.length (fun j => let p := t.get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) *
        val j)]
      have hget0 : t.get3 off = (pos, neg) := by
        rw [pnTree8_get3_eq, ← pnSlot_eq_land_shr_mul, ← pnSlot_eq_land_shr_mul]
      rw [hget0]; dsimp only [pr, lh] at hstep hrec ⊢; linarith [hrec.2.2]

private theorem pnSlot_eq_zero_of_shr_zero {a off j : Nat}
    (h : Nat.shiftRight a (128 * off) = 0) : pnSlot a (off + j) = 0 := by
  rw [← pnSlot_eq_land_shr_mul, ← shr_add_mul, h]
  simp

/-- Linear sweep for zero-lower-bound blocks (`sol`, `tau`, `az`, `rh`) with early zero exit. -/
theorem closeSeqZeroLo_sound (t : PNTree8) (hi : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (k off gp gn : Nat),
      (∀ j < k, (0 : ℝ) ≤ S * val (off + j) ∧ S * val (off + j) ≤ (hi : ℝ)) →
      let res := closeSeqZeroLo hi k
        (Nat.shiftRight t.accP (128 * off)) (Nat.shiftRight t.accN (128 * off)) gp
      res.1 = Nat.shiftRight t.accP (128 * (off + k)) ∧
      res.2.1 = Nat.shiftRight t.accN (128 * (off + k)) ∧
      ((gp : ℝ) - (gn : ℝ)) -
        S * ((List.range k).map (fun j =>
          let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))).sum ≤
        (res.2.2 : ℝ) - (gn : ℝ) := by
  intro k
  induction k with
  | zero => intro off gp gn _; simp [closeSeqZeroLo]
  | succ k ih =>
    intro off gp gn hb
    unfold closeSeqZeroLo
    by_cases hz : (Nat.beq (Nat.shiftRight t.accP (128 * off)) 0 &&
                   Nat.beq (Nat.shiftRight t.accN (128 * off)) 0) = true
    · rw [ite_eq_left hz]
      simp only [Bool.and_eq_true, Nat.beq_eq] at hz
      have hpz : Nat.shiftRight t.accP (128 * (off + (k + 1))) = 0 := by
        rw [← shr_add_mul, hz.1]; simp
      have hnz : Nat.shiftRight t.accN (128 * (off + (k + 1))) = 0 := by
        rw [← shr_add_mul, hz.2]; simp
      have hsum0 : ((List.range (k + 1)).map (fun j =>
          let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))).sum = 0 := by
        have hmap : ((List.range (k + 1)).map (fun j =>
            let p := t.get3 (off + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (off + j))) =
            (List.range (k + 1)).map (fun _ => (0 : ℝ)) := by
          apply List.map_congr_left
          intro j _
          rw [pnTree8_get3_eq, pnSlot_eq_zero_of_shr_zero hz.1, pnSlot_eq_zero_of_shr_zero hz.2]
          simp
        rw [hmap]
        clear hmap
        induction List.range (k + 1) with
        | nil => simp
        | cons _ _ ih0 => simp [ih0]
      refine ⟨hpz.symm, hnz.symm, ?_⟩
      rw [hsum0]; linarith
    · rw [ite_eq_right hz]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      set pos := Nat.land (Nat.shiftRight t.accP (128 * off)) PN_MASK
      set neg := Nat.land (Nat.shiftRight t.accN (128 * off)) PN_MASK
      set gp' := if Nat.blt pos neg then Nat.add gp (Nat.mul (Nat.sub neg pos) hi) else gp
      have hstep : ((gp : ℝ) - (gn : ℝ)) - S * ((pos : ℝ) - (neg : ℝ)) * val off ≤ (gp' : ℝ) - (gn :
        ℝ) := by
        dsimp only [gp']
        by_cases hlt : Nat.blt pos neg = true
        · rw [ite_eq_left hlt]
          have hpn : pos < neg := Nat.blt_eq.mp hlt
          have hsub : ((Nat.sub neg pos : Nat) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
            rw [nat_sub_eq, Nat.cast_sub (le_of_lt hpn)]
          have hnn : (0 : ℝ) ≤ (neg : ℝ) - (pos : ℝ) := by
            have : (pos : ℝ) ≤ (neg : ℝ) := Nat.cast_le.mpr (le_of_lt hpn); linarith
          simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hsub]
          nlinarith
        · rw [ite_eq_right hlt]
          have hnp : neg ≤ pos := by
            have := Bool.eq_false_iff.mpr hlt
            have : ¬(pos < neg) := fun h => by rw [Nat.blt_eq.mpr h] at this; cases this
            omega
          have hnn : (0 : ℝ) ≤ (pos : ℝ) - (neg : ℝ) := by
            have : (neg : ℝ) ≤ (pos : ℝ) := Nat.cast_le.mpr hnp; linarith
          nlinarith
      have hrec := ih (off + 1) gp' gn (fun j hj => by
        have h := hb (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at h)
      rw [shr_128_step, shr_128_step]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [show off + (k + 1) = off + 1 + k by omega] using hrec.1
      · simpa only [show off + (k + 1) = off + 1 + k by omega] using hrec.2.1
      · rw [range_shift_succ off k (fun j => let p := t.get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j)]
        have hget0 : t.get3 off = (pos, neg) := by
          rw [pnTree8_get3_eq, ← pnSlot_eq_land_shr_mul, ← pnSlot_eq_land_shr_mul]
        rw [hget0]; linarith [hrec.2.2]

/-- Helper: split `List.range (a + b)` sum into `range a` + shifted `range b`. -/
theorem range_add_sum (a b : Nat) (f : Nat → ℝ) :
    ((List.range (a + b)).map f).sum =
      ((List.range a).map f).sum + ((List.range b).map (fun i => f (a + i))).sum := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, ih]
    ring

end Kepler.Text.LP.DenseCore.Sound
