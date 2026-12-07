/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.StatementsDLLM

/-!
# Finite lossless records

Dai, Lathrop, Lutz and Mayordomo (2004), Section 7 and the counting
estimate in Lemma 7.6. Reachability carries injectivity from the
initial state to every start state used to encode a block.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter
open scoped BigOperators

namespace Compressor

open Classical in
/-- The output is concatenated and the final state is threaded (DLLM, Section 7). -/
theorem runFrom_append (C : Compressor) (q : Fin C.states) (u v : Word) :
    C.runFrom q (u ++ v) =
      ((C.runFrom q u).1 ++ (C.runFrom (C.runFrom q u).2 v).1,
        (C.runFrom (C.runFrom q u).2 v).2) := by
  induction u generalizing q with
  | nil => simp only [List.nil_append, runFrom]
  | cons b u ih => simp only [List.cons_append, runFrom, ih, List.append_assoc]

open Classical in
/-- The output from any state factors at an input concatenation (DLLM, Section 7). -/
theorem outputFrom_append (C : Compressor) (q : Fin C.states) (u v : Word) :
    C.outputFrom q (u ++ v) =
      C.outputFrom q u ++ C.outputFrom (C.endStateFrom q u) v :=
  congrArg Prod.fst (C.runFrom_append q u v)

open Classical in
/-- The state reached after a concatenation is obtained by two runs (DLLM, Section 7). -/
theorem endStateFrom_append (C : Compressor) (q : Fin C.states) (u v : Word) :
    C.endStateFrom q (u ++ v) = C.endStateFrom (C.endStateFrom q u) v :=
  by
    have he := congrArg (fun r : Word × Fin C.states => r.2) (C.runFrom_append q u v)
    exact he

open Classical in
/-- Losslessness holds from any reachable state (DLLM 7.6). -/
theorem injective_runFrom_reachable (C : Compressor) (hC : C.IL) (z : Word) :
    Function.Injective (C.runFrom (C.endState z)) := by
  intro u v he
  have hrecord : C.runFrom C.start (z ++ u) = C.runFrom C.start (z ++ v) := by
    have he' : C.runFrom (C.runFrom C.start z).2 u = C.runFrom (C.runFrom C.start z).2 v := he
    rw [C.runFrom_append, C.runFrom_append, he']
  exact List.append_cancel_left (hC hrecord)

open Classical in
/-- Each edge output has at most the maximum number of letters (DLLM 7.6). -/
theorem out_length_le_max (C : Compressor) (q : Fin C.states) (b : Bool) :
    (C.out q b).length ≤ C.maxOutputLength :=
  Finset.le_sup (f := fun qb : Fin C.states × Bool => (C.out qb.1 qb.2).length)
    (Finset.mem_univ (q,b))

open Classical in
/-- Output length grows by at most the per-letter maximum times input length (DLLM 7.6). -/
theorem output_length_le (C : Compressor) (q : Fin C.states) (w : Word) :
    (C.outputFrom q w).length ≤ C.maxOutputLength * w.length := by
  induction w generalizing q with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    change (C.out q b ++ C.outputFrom (C.step q b) w).length ≤ _
    rw [List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm _ C.maxOutputLength]
    exact Nat.add_le_add (C.out_length_le_max q b) (ih _)

open Classical in
/-- An information-lossless machine has a nonempty output on some edge (DLLM 7.6). -/
theorem maxOutputLength_pos (C : Compressor) (hC : C.IL) : 0 < C.maxOutputLength := by
  by_contra h
  have hm : C.maxOutputLength = 0 := Nat.eq_zero_of_not_pos h
  have hz (w : Word) : C.encode w = [] := by
    apply List.length_eq_zero_iff.mp
    have hb := C.output_length_le C.start w
    change (C.encode w).length ≤ C.maxOutputLength * w.length at hb
    rw [hm, zero_mul] at hb
    exact Nat.eq_zero_of_le_zero hb
  let f (i : Fin (C.states + 1)) := C.endState (List.replicate i.val false)
  have hi : Function.Injective f := by
    intro i j he
    have hrun : C.runFrom C.start (List.replicate i.val false) =
        C.runFrom C.start (List.replicate j.val false) := by
      apply Prod.ext
      · change C.encode _ = C.encode _
        rw [hz, hz]
      · exact he
    apply Fin.ext
    simpa only [List.length_replicate] using congrArg List.length (hC hrun)
  have hb := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at hb
  omega

open Classical in
/-- Copying reproduces the input at every starting state (DLLM, Section 7). -/
theorem copy_output (q : Fin copy.states) (w : Word) : copy.outputFrom q w = w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    change b :: copy.outputFrom (copy.step q b) w = b :: w
    rw [ih]

open Classical in
/-- The copy machine is information-lossless (DLLM, Section 7). -/
theorem copy_il : copy.IL := by
  intro u v he
  have hw : copy.outputFrom copy.start u = copy.outputFrom copy.start v := congrArg Prod.fst he
  simpa only [copy_output] using hw

open Classical in
/-- All prefix compression ratios lie in a fixed finite interval (DLLM, Section 7). -/
theorem prefixRatio_bounds (C : Compressor) (S : Sequence) (n : ℕ) :
    0 ≤ C.prefixRatio S n ∧ C.prefixRatio S n ≤ C.maxOutputLength := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn, ?_⟩
  by_cases hzero : n = 0
  · subst n
    simp only [prefixRatio, Nat.cast_zero, div_zero, Nat.cast_nonneg]
  · apply (div_le_iff₀ (lt_of_le_of_ne hn (by exact_mod_cast Ne.symm hzero))).mpr
    have hb := C.output_length_le C.start (pref S n)
    have hlen : (pref S n).length = n := List.length_ofFn
    rw [hlen] at hb
    exact_mod_cast hb

open Classical in
/-- Every fixed compressor gives a nonnegative lower ratio (DLLM, Section 7). -/
theorem ratio_nonneg (C : Compressor) (S : Sequence) : 0 ≤ C.ratio S :=
  le_liminf_of_le
    (isCoboundedUnder_ge_of_eventually_le atTop
      (Eventually.of_forall (fun n => (C.prefixRatio_bounds S n).2)))
    (Eventually.of_forall (fun n => (C.prefixRatio_bounds S n).1))

open Classical in
/-- Cofinally small prefix ratios upper bound the lower compression ratio (DLLM 7.2). -/
theorem ratio_le_of_cofinal (C : Compressor) (S : Sequence) (t : ℝ)
    (h : ∀ N : ℕ, ∃ n ≥ N, C.prefixRatio S n ≤ t) : C.ratio S ≤ t :=
  liminf_le_of_frequently_le (frequently_atTop.mpr h)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => (C.prefixRatio_bounds S n).1)))

open Classical in
/-- Strictly above the lower compression ratio there are cofinally many prefixes (DLLM 7.2). -/
theorem cofinal_lt_of_ratio_lt (C : Compressor) (S : Sequence) {t : ℝ} (ht : C.ratio S < t) :
    ∀ N : ℕ, ∃ n ≥ N, C.prefixRatio S n < t :=
  frequently_atTop.mp (frequently_lt_of_liminf_lt
    (isCoboundedUnder_ge_of_eventually_le atTop
      (Eventually.of_forall (fun n : ℕ => (C.prefixRatio_bounds S n).2))) ht)

open Classical in
private theorem copy_ratio_le_one (S : Sequence) : copy.ratio S ≤ 1 := by
  apply ratio_le_of_cofinal
  intro N
  let n := max N 1
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨n, le_max_left _ _, ?_⟩
  have hlen : (pref S n).length = n := List.length_ofFn
  unfold prefixRatio encode
  rw [copy_output, hlen, div_self (by exact_mod_cast hn.ne')]

open Classical in
/-- Every summand of the compressor's block weight is positive (DLLM 7.3). -/
theorem blockWeight_pos (C : Compressor) (q : Fin C.states) (k : ℕ) :
    0 < C.blockWeight q k := by
  unfold blockWeight
  apply Finset.sum_pos (fun _ _ => by positivity)
  exact ⟨fun _ => false, Finset.mem_univ _⟩

open Classical in
/-- The empty block has weight one (DLLM 7.4). -/
@[simp] theorem blockWeight_zero (C : Compressor) (q : Fin C.states) :
    C.blockWeight q 0 = 1 := by
  simp [blockWeight, outputFrom, runFrom]

open Classical in
/-- The block-weight sum splits according to the first bit (DLLM 7.3). -/
theorem blockWeight_succ (C : Compressor) (q : Fin C.states) (k : ℕ) :
    C.blockWeight q (k+1) = C.blockWeightAfter q false k + C.blockWeightAfter q true k := by
  rw [blockWeight, ← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk,
    List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  have hw (b : Bool) (u : Fin k → Bool) :
      (C.outputFrom q (b :: List.ofFn u)).length =
        (C.out q b).length + (C.outputFrom (C.step q b) (List.ofFn u)).length :=
    List.length_append
  simp only [hw, pow_add, ← Finset.mul_sum]
  rw [Fintype.sum_bool, add_comm]
  rfl

open Classical in
private theorem tuple_of_length {l : ℕ} (v : Word) (h : v.length = l) :
    List.ofFn (fun i : Fin l => v.get ⟨i.val, h ▸ i.isLt⟩) = v := by
  subst l
  exact List.ofFn_get v

open Classical in
/-- One reachable-state fiber of output length l has at most states times 2^l inputs (DLLM 7.6). -/
theorem output_fiber_card (C : Compressor) (hC : C.IL) (z : Word) (k l : ℕ) :
    ((Finset.univ : Finset (Block k)).filter (fun u =>
      (C.outputFrom (C.endState z) (List.ofFn u)).length = l)).card ≤ C.states * 2^l := by
  let q := C.endState z
  let A := (Finset.univ : Finset (Block k)).filter (fun u =>
    (C.outputFrom q (List.ofFn u)).length = l)
  change A.card ≤ _
  let f (u : A) : Fin C.states × Block l := by
    let v := C.outputFrom q (List.ofFn u.val)
    have hv : v.length = l := (Finset.mem_filter.mp u.property).2
    exact ⟨C.endStateFrom q (List.ofFn u.val), fun i =>
      v.get ⟨i.val, by simpa only [hv] using i.isLt⟩⟩
  have hword (u : A) : List.ofFn (f u).2 = C.outputFrom q (List.ofFn u.val) :=
    tuple_of_length _ (Finset.mem_filter.mp u.property).2
  have hinj : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    apply List.ofFn_injective
    apply C.injective_runFrom_reachable hC z
    apply Prod.ext
    · change C.outputFrom q (List.ofFn u.val) = C.outputFrom q (List.ofFn v.val)
      rw [← hword u, ← hword v, congrArg Prod.snd he]
    · exact congrArg Prod.fst he
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool] using Fintype.card_le_of_injective f hinj

open Classical in
private def decodeRun (final : ℕ) : ℕ → Option ℕ → Word → Word
  | a, none, [] => List.replicate (4*a+final) false
  | _, some _, [] => []
  | a, none, false :: w => decodeRun final (a+1) none w
  | a, some r, false :: w => decodeRun final a (some (r+1)) w
  | a, none, true :: w => decodeRun final a (some 0) w
  | a, some r, true :: w => List.replicate (4*a+r) false ++ true :: decodeRun final 0 none w

open Classical in
private theorem decodeRun_outer (final a n : ℕ) (w : Word) :
    decodeRun final a none (List.replicate n false ++ w) =
      decodeRun final (a+n) none w := by
  induction n generalizing a with
  | zero => rw [List.replicate_zero, List.nil_append, Nat.add_zero]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, decodeRun, ih]
    rw [show a+1+n = a+(n+1) by omega]

open Classical in
private theorem decodeRun_inner (final a r n : ℕ) (w : Word) :
    decodeRun final a (some r) (List.replicate n false ++ w) =
      decodeRun final a (some (r+n)) w := by
  induction n generalizing r with
  | zero => rw [List.replicate_zero, List.nil_append, Nat.add_zero]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, decodeRun, ih]
    rw [show r+1+n = r+(n+1) by omega]

open Classical in
private theorem run_groups (a : ℕ) :
    zeroRun.runFrom (0 : Fin 4) (List.replicate (4*a) false) =
      (List.replicate a false, (0 : Fin 4)) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 4*(a+1) = 4+4*a by omega, List.replicate_add,
      runFrom_append zeroRun (0 : Fin 4) (List.replicate 4 false) (List.replicate (4*a) false)]
    change ([false] ++ (zeroRun.runFrom (0 : Fin 4) (List.replicate (4*a) false)).1,
      (zeroRun.runFrom (0 : Fin 4) (List.replicate (4*a) false)).2) = _
    rw [ih]
    rfl

open Classical in
private theorem run_remainder (r : ℕ) (hr : r < 4) :
    zeroRun.runFrom (0 : Fin 4) (List.replicate r false) = ([], (⟨r,hr⟩ : Fin 4)) := by
  interval_cases r <;> rfl

open Classical in
private theorem zeroRun_zeros (n : ℕ) :
    zeroRun.runFrom (0 : Fin 4) (List.replicate n false) =
      (List.replicate (n/4) false, (⟨n%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)) := by
  have hn : 4*(n/4)+n%4 = n := by omega
  conv_lhs => rw [← hn, List.replicate_add,
    runFrom_append zeroRun (0 : Fin 4) (List.replicate (4*(n/4)) false)
      (List.replicate (n%4) false), run_groups (n/4),
    run_remainder _ (Nat.mod_lt _ (by decide : 0<4))]
  simp only [List.append_nil]
  rfl

open Classical in
private theorem zeroRun_segment (n : ℕ) (w : Word) :
    zeroRun.runFrom (0 : Fin 4) (List.replicate n false ++ true :: w) =
      (List.replicate (n/4) false ++ (true :: (List.replicate (n%4) false ++
        (true :: (zeroRun.runFrom (0 : Fin 4) w).1))), (zeroRun.runFrom (0 : Fin 4) w).2) := by
  rw [runFrom_append zeroRun (0 : Fin 4) (List.replicate n false) (true :: w),
    zeroRun_zeros n]
  change (List.replicate (n/4) false ++
    ((true :: List.replicate (n%4) false ++ [true]) ++
      (zeroRun.runFrom (0 : Fin 4) w).1), (zeroRun.runFrom (0 : Fin 4) w).2) = _
  simp only [List.cons_append, List.append_assoc, List.nil_append]

open Classical in
private theorem split_true (w : Word) :
    ∃ n, w = List.replicate n false ∨ ∃ v, w = List.replicate n false ++ true :: v := by
  induction w with
  | nil => exact ⟨0, Or.inl rfl⟩
  | cons b w ih =>
    cases b
    · obtain ⟨n, hw | ⟨v,hw⟩⟩ := ih
      · exact ⟨n+1, Or.inl (by rw [hw, List.replicate_succ])⟩
      · exact ⟨n+1, Or.inr ⟨v, by rw [hw, List.replicate_succ, List.cons_append]⟩⟩
    · exact ⟨0, Or.inr ⟨w,rfl⟩⟩

open Classical in
private theorem decodeRun_inverse (w : Word) :
    decodeRun (zeroRun.endState w).val 0 none (zeroRun.encode w) = w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    obtain ⟨n, rfl | ⟨v,rfl⟩⟩ := split_true w
    · change decodeRun (zeroRun.runFrom (0 : Fin 4) (List.replicate n false)).2.val 0 none
        (zeroRun.runFrom (0 : Fin 4) (List.replicate n false)).1 = _
      rw [zeroRun_zeros]
      change decodeRun (n%4) 0 none (List.replicate (n/4) false) = _
      rw [← List.append_nil (List.replicate (n/4) false), decodeRun_outer,
        Nat.zero_add, decodeRun, show 4*(n/4)+n%4 = n by omega]
    · have hlt : v.length < len := by
        rw [← hlen, List.length_append, List.length_replicate, List.length_cons]
        omega
      change decodeRun (zeroRun.runFrom (0 : Fin 4) (List.replicate n false ++ true :: v)).2.val
        0 none (zeroRun.runFrom (0 : Fin 4) (List.replicate n false ++ true :: v)).1 = _
      rw [zeroRun_segment]
      change decodeRun (zeroRun.endState v).val 0 none
        (List.replicate (n/4) false ++ (true :: (List.replicate (n%4) false ++
          (true :: zeroRun.encode v)))) = _
      rw [decodeRun_outer, Nat.zero_add, decodeRun, decodeRun_inner, Nat.zero_add, decodeRun]
      change List.replicate (4*(n/4)+n%4) false ++ true ::
        decodeRun (zeroRun.endState v).val 0 none (zeroRun.encode v) = _
      rw [ih v.length hlt v rfl, show 4*(n/4)+n%4 = n by omega]

open Classical in
/-- The four-state zero-run machine is lossless (DLLM 7.1). -/
theorem zeroRun_il : zeroRun.IL := by
  intro u v he
  have ho : zeroRun.encode u = zeroRun.encode v := congrArg Prod.fst he
  have hq : zeroRun.endState u = zeroRun.endState v := congrArg Prod.snd he
  rw [← decodeRun_inverse u, ho, hq, decodeRun_inverse]

end Compressor

open Classical in
/-- The example's record is the codeword and trailing residue printed in DLLM 7.1. -/
theorem zeroRunExample_holds : zeroRunExampleStatement := by
  refine ⟨Compressor.zeroRun_il, ?_, ?_⟩
  · change (Compressor.zeroRun.runFrom (0 : Fin 4)
      (List.replicate 9 false ++ [true] ++ List.replicate 3 false)).1 = _
    rw [List.append_assoc, List.singleton_append, Compressor.zeroRun_segment,
      Compressor.zeroRun_zeros]
    rfl
  · change (Compressor.zeroRun.runFrom (0 : Fin 4)
      (List.replicate 9 false ++ [true] ++ List.replicate 3 false)).2.val = _
    rw [List.append_assoc, List.singleton_append, Compressor.zeroRun_segment,
      Compressor.zeroRun_zeros]

open Classical in
/-- The reachable-state block weight is bounded by the journal counting estimate (DLLM 7.6). -/
theorem compressorBlockWeightBound_holds : compressorBlockWeightBoundStatement := by
  intro C hC z k
  let L := k * C.maxOutputLength
  let q := C.endState z
  let len (u : Compressor.Block k) := (C.outputFrom q (List.ofFn u)).length
  have hlen (u : Compressor.Block k) : len u ≤ L := by
    have hb := C.output_length_le q (List.ofFn u)
    rw [List.length_ofFn, Nat.mul_comm] at hb
    exact hb
  have hgroup : (∑ l ∈ Finset.range (L+1),
      ∑ u ∈ (Finset.univ : Finset (Compressor.Block k)).filter (fun u => len u = l),
        ((1:ℚ)/2)^(len u)) = C.blockWeight q k :=
    Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.range (L+1)) (g := len)
      (fun u _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen u))) _
  have hbound : C.blockWeight q k ≤ (C.states : ℚ) * (L+1 : ℕ) := by
    rw [← hgroup]
    calc
      _ ≤ ∑ _l ∈ Finset.range (L+1), (C.states : ℚ) := by
        apply Finset.sum_le_sum
        intro l _
        let A := (Finset.univ : Finset (Compressor.Block k)).filter (fun u => len u = l)
        have hcount : (A.card : ℚ) ≤ (C.states : ℚ) * (2 : ℚ)^l := by
          exact_mod_cast C.output_fiber_card hC z k l
        have hsame : (∑ u ∈ A, ((1:ℚ)/2)^(len u)) = (A.card : ℚ) * ((1:ℚ)/2)^l := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])
        rw [hsame]
        calc
          _ ≤ ((C.states : ℚ) * (2 : ℚ)^l) * ((1:ℚ)/2)^l :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
          _ = _ := by
            rw [mul_assoc, ← mul_pow]
            norm_num
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  exact_mod_cast hbound

open Classical in
private def compressionRates (S : Sequence) : Set ℝ :=
  {r | ∃ C : Compressor, C.IL ∧ C.ratio S = r}

open Classical in
private theorem compressionRates_nonempty (S : Sequence) : (compressionRates S).Nonempty :=
  ⟨Compressor.copy.ratio S, Compressor.copy, Compressor.copy_il, rfl⟩

open Classical in
private theorem compressionRates_bddBelow (S : Sequence) : BddBelow (compressionRates S) := by
  refine ⟨0, ?_⟩
  rintro r ⟨C, _, rfl⟩
  exact C.ratio_nonneg S

open Classical in
/-- The infimal information-lossless ratio is at most any candidate ratio (DLLM 7.2). -/
theorem fsCompressionRatio_le (S : Sequence) (C : Compressor) (hC : C.IL) :
    fsCompressionRatio S ≤ C.ratio S :=
  csInf_le (compressionRates_bddBelow S) ⟨C,hC,rfl⟩

open Classical in
/-- The infimal information-lossless ratio is nonnegative (DLLM 7.2). -/
theorem fsCompressionRatio_nonneg (S : Sequence) : 0 ≤ fsCompressionRatio S :=
  le_csInf (compressionRates_nonempty S) (by
    rintro r ⟨C, _, rfl⟩
    exact C.ratio_nonneg S)

open Classical in
/-- The copy machine bounds the infimal ratio by one (DLLM 7.2). -/
theorem fsCompressionRatio_le_one (S : Sequence) : fsCompressionRatio S ≤ 1 :=
  (fsCompressionRatio_le S Compressor.copy Compressor.copy_il).trans (Compressor.copy_ratio_le_one
    S)

open Classical in
/-- A strict upper threshold is witnessed by an actual compressor (DLLM 7.2). -/
theorem exists_ratio_lt (S : Sequence) {t : ℝ} (ht : fsCompressionRatio S < t) :
    ∃ C : Compressor, C.IL ∧ C.ratio S < t := by
  obtain ⟨r, ⟨C,hC,he⟩, hr⟩ := exists_lt_of_csInf_lt (compressionRates_nonempty S) ht
  exact ⟨C, hC, he.symm ▸ hr⟩


end Agafonov.FSD
