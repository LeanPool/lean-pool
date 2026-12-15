/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.CompressionRecords
public import LeanPool.FiniteStateNormality.Agafonov.FSD.SetDimension
public import Mathlib.Data.List.Induction
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Betting from lossless output lengths

Dai, Lathrop, Lutz and Mayordomo (2004), Construction 7.3 and
Lemmas 7.4–7.7. The compressor state and a clock determine the
conditional continuation weight of either next bit.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

open Classical in
private theorem weightAfter_pos (C : Compressor) (q : Fin C.states) (b : Bool) (k : ℕ) :
    0 < C.blockWeightAfter q b k :=
  mul_pos (by positivity) (C.blockWeight_pos _ _)

open Classical in
private def clockBet (C : Compressor) {k : ℕ} (q : Fin C.states) (i : Fin k) : ℚ :=
  C.blockWeightAfter q true (k-i.val-1) / C.blockWeight q (k-i.val)

open Classical in
private theorem clockBet_mem (C : Compressor) {k : ℕ} (q : Fin C.states) (i : Fin k) :
    0 ≤ clockBet C q i ∧ clockBet C q i ≤ 1 := by
  have he : k-i.val = k-i.val-1+1 := by have := i.isLt; omega
  have hsum : C.blockWeight q (k-i.val) =
      C.blockWeightAfter q false (k-i.val-1) + C.blockWeightAfter q true (k-i.val-1) := by
    conv_lhs => rw [he, C.blockWeight_succ]
  have hp := C.blockWeight_pos q (k-i.val)
  refine ⟨div_nonneg (weightAfter_pos C q true _).le hp.le, (div_le_iff₀ hp).mpr ?_⟩
  rw [one_mul, hsum]
  exact le_add_of_nonneg_left (weightAfter_pos C q false _).le

open Classical in
private def compressorClock (C : Compressor) (k : ℕ) :
    Fin C.states × Fin k ≃ Fin (C.states * k) := finProdFinEquiv

open Classical in
private def encodingBettor (C : Compressor) (k : ℕ) (hk : 0 < k) : Gambler where
  states := C.states * k
  accounts := 1
  positive := Nat.zero_lt_succ 0
  start := compressorClock C k (C.start, ⟨0,hk⟩)
  step p b :=
    let (q,i) := (compressorClock C k).symm p
    compressorClock C k (C.step q b, ⟨(i.val+1)%k,Nat.mod_lt _ hk⟩)
  bet p _ :=
    let (q,i) := (compressorClock C k).symm p
    clockBet C q i
  bet_mem p _ := clockBet_mem C ((compressorClock C k).symm p).1
    ((compressorClock C k).symm p).2
  seed _ := 1
  seed_nonneg _ := zero_le_one

open Classical in
/-- The compressor and clock implement the prescribed rational wagers (DLLM 7.3). -/
theorem compressorGamblerConstruction_holds : compressorGamblerConstructionStatement := by
  intro C k hk
  refine ⟨encodingBettor C k hk, rfl, fun _ => rfl, (compressorClock C k).symm,
    Equiv.symm_apply_apply _ _, ?_, ?_⟩
  · intro q i b
    let e := compressorClock C k
    let f (p : Fin C.states × Fin k) :=
      e (C.step p.1 b, ⟨(p.2.val+1)%k,Nat.mod_lt _ hk⟩)
    change f (e.symm (e (q,i))) = f (q,i)
    exact congrArg f (e.symm_apply_apply (q,i))
  · intro q i _
    let e := compressorClock C k
    let f (p : Fin C.states × Fin k) := clockBet C p.1 p.2
    change f (e.symm (e (q,i))) = f (q,i)
    exact congrArg f (e.symm_apply_apply (q,i))

open Classical in
private theorem clockRun (C : Compressor) {k : ℕ} (hk : 0 < k) (G : Gambler)
    (e : Fin G.states ≃ Fin C.states × Fin k)
    (hs : ∀ (q : Fin C.states) (i : Fin k) (b : Bool), G.step (e.symm (q, i)) b =
      e.symm (C.step q b, ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (q : Fin C.states) (i : Fin k) (w : Word) :
    G.runFrom (e.symm (q,i)) w =
      e.symm (C.endStateFrom q w, ⟨(i.val+w.length)%k,Nat.mod_lt _ hk⟩) := by
  induction w generalizing q i with
  | nil =>
    change e.symm (q,i) = e.symm (q,⟨(i.val+0)%k,_⟩)
    congr 1
    exact Prod.ext rfl (Fin.ext (by simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]))
  | cons b w ih =>
    change G.runFrom (G.step (e.symm (q,i)) b) w = _
    rw [hs, ih]
    congr 1
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change ((i.val+1)%k+w.length)%k = (i.val+(w.length+1))%k
      rw [Nat.mod_add_mod]
      congr 1
      omega

open Classical in
private theorem clock_factor (C : Compressor) {k : ℕ} (G : Gambler)
    (e : Fin G.states ≃ Fin C.states × Fin k)
    (hb : ∀ (q : Fin C.states) (i : Fin k) (j : Fin G.accounts),
      G.bet (e.symm (q, i)) j = clockBet C q i)
    (q : Fin C.states) (i : Fin k) (j : Fin G.accounts) (b : Bool) :
    (if b then G.bet (e.symm (q,i)) j else 1-G.bet (e.symm (q,i)) j) =
      C.blockWeightAfter q b (k-i.val-1) / C.blockWeight q (k-i.val) := by
  rw [hb]
  cases b
  · simp only [Bool.false_eq_true, ite_false, clockBet]
    have hd := (C.blockWeight_pos q (k-i.val)).ne'
    have he : k-i.val = k-i.val-1+1 := by have := i.isLt; omega
    have hsum : C.blockWeight q (k-i.val) =
        C.blockWeightAfter q false (k-i.val-1) + C.blockWeightAfter q true (k-i.val-1) := by
      conv_lhs => rw [he, C.blockWeight_succ]
    field_simp
    linarith
  · rfl

open Classical in
private theorem partial_return (C : Compressor) {k : ℕ} (hk : 0 < k) (G : Gambler)
    (e : Fin G.states ≃ Fin C.states × Fin k)
    (hs : ∀ (q : Fin C.states) (i : Fin k) (b : Bool),
      G.step (e.symm (q, i)) b = e.symm (C.step q b, ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (hb : ∀ (q : Fin C.states) (i : Fin k) (j : Fin G.accounts),
      G.bet (e.symm (q, i)) j = clockBet C q i)
    (q : Fin C.states) (i : Fin k) (j : Fin G.accounts) (u : Word)
    (hu : i.val + u.length ≤ k) :
    G.multiplier j (e.symm (q,i)) u =
      (2 : ℚ)^u.length * ((1 : ℚ)/2)^(C.outputFrom q u).length *
      (C.blockWeight (C.endStateFrom q u) (k-i.val-u.length) /
        C.blockWeight q (k-i.val)) := by
  induction u generalizing q i with
  | nil =>
    simp only [Gambler.multiplier, List.length_nil, pow_zero, one_mul,
      Compressor.outputFrom, Compressor.endStateFrom, Compressor.runFrom, Nat.sub_zero]
    rw [div_self (C.blockWeight_pos _ _).ne']
  | cons b u ih =>
    rw [Gambler.multiplier, clock_factor C G e hb]
    by_cases hlast : i.val+1 < k
    · have hi : (i.val+1)%k = i.val+1 := Nat.mod_eq_of_lt hlast
      have hstep : G.step (e.symm (q,i)) b = e.symm (C.step q b, ⟨i.val+1,hlast⟩) := by
        rw [hs]
        exact congrArg e.symm (Prod.ext rfl (Fin.ext hi))
      rw [hstep, ih _ _ (by simp only [List.length_cons] at hu; exact
        show i.val+1+u.length ≤ k by omega)]
      have hw : (C.outputFrom q (b::u)).length =
          (C.out q b).length + (C.outputFrom (C.step q b) u).length := List.length_append
      have hrem : k-(i.val+1) = k-i.val-1 := by omega
      have hr : k-i.val-(b::u).length = k-i.val-1-u.length := by simp only [List.length_cons]; omega
      have hstate : C.endStateFrom q (b::u) = C.endStateFrom (C.step q b) u := rfl
      rw [hr, hstate, hw]
      simp only [Compressor.blockWeightAfter, List.length_cons, pow_succ, pow_add, hrem]
      field_simp [(C.blockWeight_pos q (k-i.val)).ne',
        (C.blockWeight_pos (C.step q b) (k-i.val-1)).ne']
    · have hzero : u.length = 0 := by simp only [List.length_cons] at hu; omega
      have hunil : u = [] := List.length_eq_zero_iff.mp hzero
      subst u
      have hw : C.outputFrom q [b] = C.out q b := by
        change C.out q b ++ [] = _
        rw [List.append_nil]
      have hrem : k-i.val-1 = 0 := by have := i.isLt; omega
      simp only [Gambler.multiplier, mul_one, Compressor.blockWeightAfter, hw,
        List.length_singleton, pow_one, hrem, Compressor.blockWeight_zero]
      ring

open Classical in
/-- The partial-block capital telescopes to the continuation weight (DLLM 7.4). -/
theorem compressorGamblerPartialBlock_holds : compressorGamblerPartialBlockStatement := by
  intro C k hk G ⟨hone, _, e, hstart, hs, hb⟩ w u hw hu
  let j := G.sole hone
  have hinit : G.start = e.symm (C.start, ⟨0,hk⟩) := by rw [← hstart, Equiv.symm_apply_apply]
  have hrun : G.runFrom G.start w = e.symm (C.endState w, ⟨0,hk⟩) := by
    rw [hinit, clockRun C hk G e hs]
    congr 1
    exact Prod.ext rfl (Fin.ext (by simpa only [Nat.zero_add] using Nat.mod_eq_zero_of_dvd hw))
  have hunit := partial_return C hk G e hs hb (C.endState w) ⟨0,hk⟩ j u
    (by simpa only [Nat.zero_add] using hu)
  have hcapital : G.capital (w++u) = G.capital w * G.multiplier j
      (e.symm (C.endState w, ⟨0,hk⟩)) u := by
    rw [G.capital_single hone, G.multiplier_append, hrun, G.capital_single hone, mul_assoc]
  rw [hcapital, hunit, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_pow]
  push_cast
  simp only [Nat.sub_zero]
  have hstate : C.endStateFrom (C.endState w) u = C.endState (w++u) :=
    (C.endStateFrom_append C.start w u).symm
  rw [hstate, Real.rpow_sub (by norm_num : (0 : ℝ)<2), Real.rpow_natCast, Real.rpow_natCast]
  rw [one_div, inv_pow]
  ring

open Classical in
/-- The concatenation of k-letter blocks has length k times the number of blocks (DLLM 7.5). -/
theorem Compressor.flatMap_blocks_length {k : ℕ} (bs : List (Compressor.Block k)) :
    (bs.flatMap List.ofFn).length = k * bs.length := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm]

open Classical in
private theorem exists_tuple_of_word (u : Word) {k : ℕ} (h : u.length = k) :
    ∃ r : Compressor.Block k, List.ofFn r = u := by
  subst k
  exact ⟨u.get, List.ofFn_get u⟩

open Classical in
/-- A word whose length is a multiple of k is a concatenation of k-letter blocks (DLLM 7.5). -/
theorem Compressor.exists_blocks {k : ℕ} (hk : 0 < k) (w : Word) (hw : k ∣ w.length) :
    ∃ bs : List (Compressor.Block k), bs.flatMap List.ofFn = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨[],rfl⟩
    | cons b w =>
      let v := b::w
      have hv : k ≤ v.length := Nat.le_of_dvd (by simp [v]) hw
      let u := v.take k
      let z := v.drop k
      have hu : u.length = k := by simp only [u, List.length_take, min_eq_left hv]
      have hz : z.length = v.length-k := List.length_drop
      have hvn : v.length = n := hn
      have hlt : z.length < n := by omega
      have hzd : k ∣ z.length := by rw [hz]; exact Nat.dvd_sub hw (dvd_refl k)
      obtain ⟨zs,hzs⟩ := ih z.length hlt z hzd rfl
      obtain ⟨r, hr⟩ := exists_tuple_of_word u hu
      refine ⟨r::zs, ?_⟩
      rw [List.flatMap_cons, hr, hzs]
      exact List.take_append_drop _ _

open Classical in
/-- The full-block product includes the normalizer at each block start (DLLM 7.5). -/
theorem compressorGamblerBlocks_holds : compressorGamblerBlocksStatement := by
  intro C k hk G hG bs
  dsimp only
  induction bs using List.reverseRecOn with
  | nil =>
    have hcap : G.capital [] = 1 := by
      rw [G.capital_single hG.1, hG.2.1, Gambler.multiplier, one_mul]
    simp only [List.flatMap_nil, hcap, Rat.cast_one, List.length_nil, Nat.cast_zero,
      Finset.range_zero,
      Finset.prod_empty, div_one]
    rw [show (C.encode []).length = 0 from rfl, Nat.cast_zero, sub_zero, Real.rpow_zero]
  | append_singleton bs u ih =>
    let w := bs.flatMap List.ofFn
    have hw : k ∣ w.length := ⟨bs.length, Compressor.flatMap_blocks_length bs⟩
    have hu : (List.ofFn u).length ≤ k := List.length_ofFn.le
    have hpart := compressorGamblerPartialBlock_holds C k hk G hG w (List.ofFn u) hw hu
    have hword : (bs++[u]).flatMap List.ofFn = w ++ List.ofFn u := by
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, w]
    have he : C.encode (w++List.ofFn u) = C.encode w ++ C.outputFrom (C.endState w) (List.ofFn u) :=
      C.outputFrom_append C.start w _
    have hp : (∏ i ∈ Finset.range bs.length,
        (C.blockWeight (C.endState (((bs++[u]).take i).flatMap List.ofFn)) k : ℝ)) =
        ∏ i ∈ Finset.range bs.length,
          (C.blockWeight (C.endState ((bs.take i).flatMap List.ofFn)) k : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [List.take_append_of_le_length (Finset.mem_range.mp hi).le]
    have hpw : ((bs++[u]).take bs.length).flatMap List.ofFn = w := by rw [List.take_left]
    rw [hword, hpart, ih, he, List.length_append, List.length_append, Nat.cast_add, Nat.cast_add,
      List.length_ofFn, Nat.sub_self, Compressor.blockWeight_zero, Rat.cast_one, mul_one]
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, hp, hpw]
    rw [show (w.length : ℝ) + k - ((C.encode w).length +
      (C.outputFrom (C.endState w) (List.ofFn u)).length) =
      ((w.length : ℝ) - (C.encode w).length) + ((k : ℝ) -
        (C.outputFrom (C.endState w) (List.ofFn u)).length) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ _), mul_comm (C.blockWeight (C.endState w) k : ℝ)]

open Classical in
private theorem blockPenalty_nonneg (C : Compressor) (hC : C.IL) {k : ℕ} (hk : 0 < k) :
    0 ≤ C.blockPenalty k := by
  have hm : (1 : ℝ) ≤ C.maxOutputLength := by exact_mod_cast C.maxOutputLength_pos hC
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Compressor.blockPenalty
  have hlogm := Real.logb_nonneg (b := (2 : ℝ)) (by norm_num) hm
  have hlogk := Real.logb_nonneg (b := (2 : ℝ)) (by norm_num) hkr
  positivity

open Classical in
private theorem one_block_penalty (C : Compressor) (hC : C.IL) (z : Word)
    {k : ℕ} (hk : 0 < k) : (C.blockWeight (C.endState z) k : ℝ) ≤ 2 ^ C.blockPenalty k := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hs : (0 : ℝ) < C.states := by
    exact_mod_cast (show 0 < C.states by have := C.start.isLt; omega)
  have hm : (0 : ℝ) < C.maxOutputLength := by exact_mod_cast C.maxOutputLength_pos hC
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let l : ℝ := ⌈Real.logb 2 (C.states : ℝ)⌉₊
  have hl : (C.states : ℝ) ≤ (2 : ℝ)^l :=
    (Real.logb_le_iff_le_rpow h2 hs).mp (Nat.le_ceil _)
  have hkm : 1 ≤ (k : ℝ) * C.maxOutputLength := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast hk
    · exact_mod_cast C.maxOutputLength_pos hC
  calc
    _ ≤ (C.states : ℝ) * ((k : ℝ) * C.maxOutputLength + 1) :=
      compressorBlockWeightBound_holds C hC z k
    _ ≤ (2 : ℝ)^l * ((k : ℝ) * C.maxOutputLength + 1) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ (2 : ℝ)^l * (2 * ((k : ℝ) * C.maxOutputLength)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h₂.le _)
    _ = _ := by
      unfold Compressor.blockPenalty
      rw [Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_one,
        Real.rpow_logb h₂ h2.ne' hkr, Real.rpow_logb h₂ h2.ne' hm]
      dsimp only [l]
      ring

open Classical in
/-- The journal block penalty bounds the capital of the induced gambler (DLLM 7.6). -/
theorem compressorGamblerAligned_holds : compressorGamblerAlignedStatement := by
  intro C k hk G hG hC w hw
  obtain ⟨bs,rfl⟩ := Compressor.exists_blocks hk w hw
  let w := bs.flatMap List.ofFn
  let M := ∏ i ∈ Finset.range bs.length,
    (C.blockWeight (C.endState ((bs.take i).flatMap List.ofFn)) k : ℝ)
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hlen : (w.length : ℝ)/(k:ℝ) = bs.length := by
    have he := Compressor.flatMap_blocks_length bs
    change w.length = k * bs.length at he
    rw [he, Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ hkr.ne']
  have hpos : 0 < M := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast C.blockWeight_pos (C.endState ((bs.take i).flatMap List.ofFn)) k
  have hb : M ≤ (2 : ℝ)^((w.length : ℝ)/(k:ℝ) * C.blockPenalty k) := by
    change (∏ i ∈ Finset.range bs.length,
      (C.blockWeight (C.endState ((bs.take i).flatMap List.ofFn)) k : ℝ)) ≤ _
    rw [hlen, mul_comm (bs.length : ℝ), Real.rpow_mul h₂.le, Real.rpow_natCast]
    have hconst : (∏ _i ∈ Finset.range bs.length, (2 : ℝ)^C.blockPenalty k) =
        ((2 : ℝ)^C.blockPenalty k)^bs.length := by
      rw [Finset.prod_const, Finset.card_range]
    rw [← hconst]
    apply Finset.prod_le_prod₀
    · intro i _
      exact_mod_cast (C.blockWeight_pos (C.endState ((bs.take i).flatMap List.ofFn)) k).le
    · intro i _
      exact one_block_penalty C hC _ hk
  have hcap : (G.capital w : ℝ) = (2 : ℝ)^((w.length : ℝ)-(C.encode w).length)/M :=
    compressorGamblerBlocks_holds C k hk G hG bs
  change _ ≤ (G.capital w : ℝ)
  rw [hcap, Real.rpow_sub h₂]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg h₂.le _) hpos hb

open Classical in
/-- The all-word capital estimate follows by padding to a block boundary (DLLM 7.7). -/
theorem compressorGamblerBound_holds : compressorGamblerBoundStatement := by
  intro C k hk G hG hC w
  let j := if w.length%k = 0 then 0 else k - w.length%k
  let z := List.replicate j false
  have hj : j < k := by
    have hm := Nat.mod_lt w.length hk
    dsimp only [j]
    split <;> omega
  have hz : z.length = j := List.length_replicate
  have hd : k ∣ (w++z).length := by
    apply Nat.dvd_of_mod_eq_zero
    rw [List.length_append, hz, ← Nat.mod_add_mod]
    dsimp only [j]
    split
    · rename_i h
      rw [h, Nat.add_zero, Nat.zero_mod]
    · rename_i h
      have hh : w.length%k + (k-w.length%k) = k := by
        have := Nat.mod_lt w.length hk
        omega
      rw [hh, Nat.mod_self]
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hB := blockPenalty_nonneg C hC hk
  have hl := compressorGamblerAligned_holds C k hk G hG hC (w++z) hd
  have hg := extensionBound_holds 1 (G.gale 1) (G.isGale zero_le_one) w z
  simp only [Gambler.gale, sub_self, zero_mul, Real.rpow_zero, one_mul, hz, Real.rpow_natCast] at hg
  have he : C.encode (w++z) = C.encode w ++ C.outputFrom (C.endState w) z :=
    C.outputFrom_append C.start w z
  have ho : ((C.outputFrom (C.endState w) z).length : ℝ) ≤ C.maxOutputLength * (j : ℝ) := by
    have hb := C.output_length_le (C.endState w) z
    rw [hz] at hb
    exact_mod_cast hb
  have hjr : (j : ℝ) ≤ k := by exact_mod_cast hj.le
  have hpart : ((j : ℝ)/(k : ℝ)) * C.blockPenalty k ≤ C.blockPenalty k :=
    mul_le_of_le_one_left hB ((div_le_one hkr).mpr hjr)
  have hexp :
      (w.length : ℝ) - (C.encode w).length - w.length / (k : ℝ) * C.blockPenalty k -
        ((k : ℝ) * C.maxOutputLength + C.blockPenalty k) + j ≤
      ((w++z).length : ℝ) - (C.encode (w++z)).length -
        (w++z).length / (k : ℝ) * C.blockPenalty k := by
    rw [List.length_append, he, List.length_append, Nat.cast_add, Nat.cast_add, hz, add_div,
      add_mul]
    have hcost := mul_le_mul_of_nonneg_left hjr (Nat.cast_nonneg C.maxOutputLength : (0 : ℝ) ≤ _)
    nlinarith
  apply le_of_mul_le_mul_left _ (pow_pos h₂ j)
  rw [mul_comm, ← Real.rpow_natCast, ← Real.rpow_add h₂]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (hl.trans
    (by simpa only [Real.rpow_natCast] using hg))


end Agafonov.FSD
