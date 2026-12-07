/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FullSupportCounterexamples
public import LeanPool.FiniteStateNormality.Agafonov.KamaeWeissTarget
public import LeanPool.FiniteStateNormality.Agafonov.ResidualClasses

/-!
# HLMS Section 5: a countable selector with one accepting state that does not preserve normality

Section 5 of the 2019 manuscript of Huang, Lutz,
  Mayordomo and Stull (HLMS) suggests that selection rules whose selected residual classes are
finite, equivalently automata with countably many states and finitely many accepting states,
preserve normality as Agafonov's theorem does. For merely infinite output this is false.

The selector `sel` has states `q` (the only accepting state), `H m` and `D j`. From `q` it reads
one symbol (the selected one) and goes to `H 0`; in `H m` a `1` moves to `H (m+1)` and a `0`
moves to `D (skip m)`; `D j` skips `j+1` more symbols and returns to `q`. A cycle that starts
with header `0 1^n 0` therefore has length exactly `2^(n+2)`, and it selects only its first
symbol.

Given any `α`-normal binary stream `z`, `forced z` overwrites the first `n+2` symbols of the
`n`-th cycle (which starts at `2^(n+2) - 4`) by `0 1^n 0`. Only `O((log N)^2)` of the first `N`
symbols change, so `forced z` is still `α`-normal (`isWeightedNormal_of_sparse_difference`),
the selector visits `q` exactly at the cycle starts, and its output is `000…`, which is not
simply `α`-normal unless `α(0) = 1`.

* `sel_selectedResiduals`: all selected words of `sel` are right-equivalent, so the selection
  language has a single selected residual class;
* `countable_selector_counterexample`: the counterexample itself;
* `finiteSelectedResiduals_iff`: the representation used in Section 5. A selection language has
  finitely many selected residual classes exactly when some selector with a countable state type
  and a finite set of accepting states recognizes it (the canonical one is the residual-class
  automaton `Agafonov.residualSelector` of `Agafonov.ResidualClasses`).
-/

@[expose] public section



namespace Agafonov
namespace HLMSCountableExample
open Filter Topology

/-- States: the accepting state `q`, header counters `H m`, and skip counters `D j`. -/
inductive St where
  | q : St
  | H : ℕ → St
  | D : ℕ → St
  deriving DecidableEq

/-- After a header of `m` ones, `skip m + 1` symbols are skipped, so the cycle has length
`1 + m + 1 + (skip m + 1) = 2^(m+2)`. -/
def skip (m : ℕ) : ℕ := 2 ^ (m + 2) - m - 3

theorem le_two_pow (m : ℕ) : m + 3 ≤ 2 ^ (m + 2) := by
  have := Nat.lt_two_pow_self (n := m + 2)
  omega

theorem cycle_length (m : ℕ) : 1 + (m + (1 + (skip m + 1))) = 2 ^ (m + 2) := by
  have := le_two_pow m
  unfold skip; omega

/-- Transition of the countable-state selector in the one-accepting-state example. -/
def step : St → Fin 2 → St
  | .q, _ => .H 0
  | .H m, a => if a = 1 then .H (m + 1) else .D (skip m)
  | .D 0, _ => .q
  | .D (j + 1), _ => .D j

/-- The countable selector; it keeps a symbol exactly in state `q`. -/
def sel : Selector (Fin 2) St where
  step := step
  keep s := decide (s = .q)
  start := .q

theorem prefixList_cons {β : Type*} (y : ℕ → β) (k : ℕ) :
    prefixList y (k + 1) = y 0 :: prefixList (fun i => y (i + 1)) k := by
  simp [prefixList, List.ofFn_succ]

theorem run_select_D (j : ℕ) (y : ℕ → Fin 2) :
    sel.run (.D j) (prefixList y (j + 1)) = .q ∧ sel.select (.D j) (prefixList y (j + 1)) = [] := by
  induction j generalizing y with
  | zero => simp [prefixList, Selector.run, Selector.select, sel, step]
  | succ j ih =>
    rw [prefixList_cons]
    simpa [Selector.run, Selector.select, sel, step] using ih (fun i => y (i + 1))

theorem run_select_H (k m : ℕ) (y : ℕ → Fin 2) (hy : ∀ i < k, y i = 1) :
    sel.run (.H m) (prefixList y k) = .H (m + k) ∧ sel.select (.H m) (prefixList y k) = [] := by
  induction k generalizing m y with
  | zero => simp [prefixList]
  | succ k ih =>
    rw [prefixList_cons]
    have h0 : y 0 = 1 := hy 0 (by omega)
    have := ih (m + 1) (fun i => y (i + 1)) (fun i hi => hy (i + 1) (by omega))
    simpa [Selector.run, Selector.select, sel, step, h0, Nat.add_assoc, Nat.add_comm 1 k]
      using this

/-- One cycle with header `0 1^n 0` returns to `q` and selects only its first symbol. -/
theorem run_select_cycle (n : ℕ) (y : ℕ → Fin 2) (h0 : y 0 = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ n → y i = 1) (h2 : y (n + 1) = 0) :
    sel.run .q (prefixList y (2 ^ (n + 2))) = .q ∧
      sel.select .q (prefixList y (2 ^ (n + 2))) = [0] := by
  rw [← cycle_length n, prefix_add, prefix_add, prefix_add]
  have hH := run_select_H n 0 (fun i => y (1 + i)) (fun i hi => h1 (1 + i) (by omega) (by omega))
  rw [zero_add] at hH
  have hD := run_select_D (skip n) (fun i => y (1 + (n + (1 + i))))
  have hz : prefixList (fun i => y (1 + (n + i))) 1 = [0] := by
    simp [prefixList, ← h2, Nat.add_comm n 1]
  have hy0 : prefixList y 1 = [0] := by simp [prefixList, h0]
  have hq : sel.run .q [0] = .H 0 := rfl
  have hsq : sel.select .q [0] = [0] := rfl
  have hHz : sel.run (.H n) [0] = .D (skip n) := rfl
  have hsH : sel.select (.H n) [0] = [] := rfl
  simp only [Selector.run_append, Selector.select_append, hy0, hz, hq, hsq, hH.1, hH.2, hHz,
    hsH, hD.1, hD.2, List.append_nil]
  exact ⟨trivial, trivial⟩

/-! ## The modified stream -/

/-- Cycle `n` starts at `2^(n+2) - 4`. -/
def start (n : ℕ) : ℕ := 2 ^ (n + 2) - 4

theorem four_le (n : ℕ) : 4 ≤ 2 ^ (n + 2) := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem start_succ (n : ℕ) : start (n + 1) = start n + 2 ^ (n + 2) := by
  have := four_le n
  have h : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by ring
  unfold start; rw [h]; omega

theorem le_start (n : ℕ) : n ≤ start n := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  unfold start; omega

/-- The cycle index of position `i`. -/
noncomputable def cycleOf (i : ℕ) : ℕ := Nat.log 2 (i + 4) - 2

/-- The offset of position `i` inside its cycle. -/
noncomputable def offset (i : ℕ) : ℕ := i + 4 - 2 ^ (cycleOf i + 2)

theorem log_start_add {n o : ℕ} (ho : o < 2 ^ (n + 2)) :
    Nat.log 2 (start n + o + 4) = n + 2 := by
  have := four_le n
  rw [Nat.log_eq_iff (by norm_num)]
  unfold start
  constructor
  · omega
  · have h : 2 ^ (n + 2 + 1) = 2 * 2 ^ (n + 2) := by ring
    rw [h]; omega

theorem cycleOf_start_add {n o : ℕ} (ho : o < 2 ^ (n + 2)) : cycleOf (start n + o) = n := by
  unfold cycleOf; rw [log_start_add ho]; omega

theorem offset_start_add {n o : ℕ} (ho : o < 2 ^ (n + 2)) : offset (start n + o) = o := by
  have := four_le n
  unfold offset; rw [cycleOf_start_add ho]; unfold start; omega

/-- Overwrite the header `0 1^n 0` of every cycle `n`. -/
noncomputable def forced (z : ℕ → Fin 2) (i : ℕ) : Fin 2 :=
  if offset i = 0 then 0
  else if offset i ≤ cycleOf i then 1
  else if offset i = cycleOf i + 1 then 0
  else z i

theorem forced_cycle (z : ℕ → Fin 2) (n : ℕ) :
    sel.run .q (prefixList (fun i => forced z (start n + i)) (2 ^ (n + 2))) = .q ∧
      sel.select .q (prefixList (fun i => forced z (start n + i)) (2 ^ (n + 2))) = [0] := by
  have hn := le_two_pow n
  apply run_select_cycle n
  · have ho : 0 < 2 ^ (n + 2) := by positivity
    have h := offset_start_add (n := n) ho
    rw [Nat.add_zero] at h ⊢
    rw [forced, ite_eq_left h]
  · intro i hi1 hin
    have ho : i < 2 ^ (n + 2) := by omega
    rw [forced, offset_start_add ho, cycleOf_start_add ho, ite_eq_right (by omega), ite_eq_left hin]
  · have ho : n + 1 < 2 ^ (n + 2) := by omega
    rw [forced, offset_start_add ho, cycleOf_start_add ho, ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_left rfl]

theorem forced_prefix (z : ℕ → Fin 2) (n : ℕ) :
    sel.run sel.start (prefixList (forced z) (start n)) = .q ∧
      sel.select sel.start (prefixList (forced z) (start n)) = List.replicate n 0 := by
  induction n with
  | zero => simp [start, prefixList, sel]
  | succ n ih =>
    rw [start_succ, prefix_add, Selector.run_append, Selector.select_append, ih.1, ih.2]
    have hc := forced_cycle z n
    refine ⟨hc.1, ?_⟩
    rw [show sel.start = .q from rfl] at *
    rw [hc.2, List.replicate_succ']

theorem forced_produces (z : ℕ → Fin 2) : sel.Produces (forced z) (fun _ => 0) := by
  intro N
  have hN := le_start N
  have hsplit := (forced_prefix z N).2
  rw [show start N = N + (start N - N) by omega, prefix_add, Selector.select_append] at hsplit
  have h := (List.append_eq_replicate_iff.mp hsplit).2.1
  rw [h]
  simp [prefixList, List.ofFn_const]

theorem forced_infiniteOutput (z : ℕ → Fin 2) : sel.InfiniteOutput (forced z) := by
  intro k
  exact ⟨start k, by rw [(forced_prefix z k).2, List.length_replicate]⟩

/-! ## Few positions change -/

theorem forced_eq_of_large (z : ℕ → Fin 2) {i : ℕ} (h : cycleOf i + 1 < offset i) :
    forced z i = z i := by
  unfold forced
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem cycleOf_le {i N : ℕ} (hi : i < N) : cycleOf i ≤ Nat.log 2 (N + 4) := by
  unfold cycleOf
  have := Nat.log_mono_right (b := 2) (show i + 4 ≤ N + 4 by omega)
  omega

/-- Position `i` with `offset i ≤ cycleOf i + 1` equals `2^(cycleOf i + 2) - 4 + offset i`. -/
theorem eq_of_offset (i : ℕ) : i = 2 ^ (cycleOf i + 2) - 4 + offset i := by
  unfold offset cycleOf
  have h4 : i + 4 ≠ 0 := by omega
  have hl := Nat.pow_log_le_self 2 h4
  have hlog : 2 ≤ Nat.log 2 (i + 4) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  rw [Nat.sub_add_cancel hlog]
  have h4' : 4 ≤ 2 ^ Nat.log 2 (i + 4) :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hlog)
  omega

theorem differenceCount_le (z : ℕ → Fin 2) (L N : ℕ) :
    differenceCount (forced z) z L N ≤
      L * ((Nat.log 2 (N + L + 4) + 1) * (Nat.log 2 (N + L + 4) + 3)) := by
  classical
  set K := Nat.log 2 (N + L + 4) with hK
  set S : Finset ℕ := (Finset.range L ×ˢ (Finset.range (K + 1) ×ˢ Finset.range (K + 3))).image
    (fun t => 2 ^ (t.2.1 + 2) - 4 + t.2.2 - t.1) with hS
  have hmem : ∀ i, i < N → (∃ j < L, forced z (i + j) ≠ z (i + j)) → i ∈ S := by
    rintro i hi ⟨j, hj, hne⟩
    have hoff : offset (i + j) ≤ cycleOf (i + j) + 1 := by
      by_contra hc
      exact hne (forced_eq_of_large z (by omega))
    have hcy : cycleOf (i + j) ≤ K := cycleOf_le (show i + j < N + L by omega)
    have he := eq_of_offset (i + j)
    rw [hS, Finset.mem_image]
    refine ⟨(j, cycleOf (i + j), offset (i + j)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · simp only; omega
  unfold differenceCount
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  calc _ ≤ S.card := by
        apply Finset.card_le_card
        intro i hi
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
        exact hmem i hi.1 hi.2
    _ ≤ _ := by
        refine Finset.card_image_le.trans ?_
        simp [Finset.card_product]

theorem tendsto_log_sq_div (c : ℕ) (a : ℝ) :
    Tendsto (fun n : ℕ => (a * Real.log ((n : ℝ) + c) + 3) ^ 2 / n) atTop (𝓝 0) := by
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(c : ℝ)) 2 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (c : ℝ) tendsto_natCast_atTop_atTop)
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(c : ℝ)) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (c : ℝ) tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hsum := ((h2.const_mul (a ^ 2 : ℝ)).add (h1.const_mul (6 * a : ℝ))).add
    (h0.const_mul (9 : ℝ))
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, one_mul, add_neg_cancel_right, pow_one]
  field_simp
  ring

theorem differenceCount_tendsto (z : ℕ → Fin 2) (L : ℕ) :
    Tendsto (fun n : ℕ => (differenceCount (forced z) z L n : ℝ) / n) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf := (tendsto_log_sq_div (L + 4) (1 / Real.log 2)).const_mul (L : ℝ)
  rw [mul_zero] at hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : n + L + 4 ≠ 0 := by omega
  have hc : (differenceCount (forced z) z L n : ℝ) ≤
      L * ((Nat.log 2 (n + L + 4) + 1) * (Nat.log 2 (n + L + 4) + 3)) := by
    exact_mod_cast differenceCount_le z L n
  have hl := HLMSSupportExample.natLog_mul_log_two_le hN
  push_cast at hl
  have hlog : (Nat.log 2 (n + L + 4) : ℝ) ≤ 1 / Real.log 2 * Real.log ((n : ℝ) + ↑(L + 4)) := by
    have heq : (n : ℝ) + ↑(L + 4) = ↑n + ↑L + 4 := by push_cast; ring
    rw [heq, one_div_mul_eq_div, le_div_iff₀ hlog2]; exact hl
  have hK0 : (0 : ℝ) ≤ Nat.log 2 (n + L + 4) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [mul_div_assoc', le_div_iff₀ hnR, div_mul_cancel₀ _ hnR.ne']
  calc (differenceCount (forced z) z L n : ℝ)
      ≤ L * ((Nat.log 2 (n + L + 4) + 1) * (Nat.log 2 (n + L + 4) + 3)) := hc
    _ ≤ L * ((Nat.log 2 (n + L + 4) : ℝ) + 3) ^ 2 := by
        gcongr; nlinarith
    _ ≤ L * (1 / Real.log 2 * Real.log ((n : ℝ) + ↑(L + 4)) + 3) ^ 2 := by
        gcongr

/-! ## The counterexample -/

/-- The constant stream `000…` is simply `α`-normal only if `α(0) = 1`. -/
theorem zero_not_simply (α : LetterDistribution 2) (hα : α.prob 0 ≠ 1) :
    ¬ IsSimplyWeightedNormal α (fun _ => 0) := by
  intro h
  have h0 := h 0
  have hc : (fun n : ℕ => (blockCount (fun _ => (0 : Fin 2)) [0] n : ℝ) / n) =ᶠ[atTop]
      fun _ => (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : blockCount (fun _ => (0 : Fin 2)) [0] n = n := by
      simp [blockCount, prefixList]
    rw [this, div_self (by positivity)]
  exact hα (tendsto_nhds_unique (h0.congr' hc) tendsto_const_nhds)

/-- Every selected word of `sel` leaves it in `q`, so all selected words have the same right
residual: the selection language has one selected residual class. -/
theorem sel_selectedResiduals :
    FiniteSelectedResiduals (fun u : List (Fin 2) => sel.run sel.start u = .q) := by
  refine ⟨[[]], by simp [sel], ?_⟩
  intro u hu
  refine ⟨[], by simp, fun w => ?_⟩
  change sel.run sel.start (u ++ w) = .q ↔ sel.run sel.start ([] ++ w) = .q
  rw [Selector.run_append, hu, List.nil_append]
  rfl

/-- **HLMS Section 5.** For every binary law with `α(0) ≠ 1` and every `α`-normal `z`, the
stream `forced z` is `α`-normal, the one-accepting-state countable selector `sel` has infinite
output on it, and that output is `000…`, which is not simply `α`-normal. -/
theorem countable_selector_counterexample (α : LetterDistribution 2) (hα : α.prob 0 ≠ 1)
    {z : ℕ → Fin 2} (hz : IsWeightedNormal α z) :
    IsWeightedNormal α (forced z) ∧ sel.InfiniteOutput (forced z) ∧
      sel.Produces (forced z) (fun _ => 0) ∧ ¬ IsSimplyWeightedNormal α (fun _ => 0) :=
  ⟨isWeightedNormal_of_sparse_difference α hz (differenceCount_tendsto z),
    forced_infiniteOutput z, forced_produces z, zero_not_simply α hα⟩


/-! ## The representation in Section 5 -/

section Representation
variable {β : Type}

/-- Words that lead a selector to the same state have the same right residual for its
acceptance language. -/
theorem rightEquivalent_of_run_eq {Q : Type} (M : Selector β Q) (F : Finset Q) {u v : List β}
    (h : M.run M.start u = M.run M.start v) :
    RightEquivalent (fun w => M.run M.start w ∈ F) u v := by
  intro w
  simp only [Selector.run_append, h]

/-- A selector with finitely many accepting states has finitely many selected residual classes.
The state type is arbitrary (in particular it may be countably infinite). -/
theorem finiteSelectedResiduals_of_accepting {Q : Type} (M : Selector β Q) (F : Finset Q) :
    FiniteSelectedResiduals (fun w => M.run M.start w ∈ F) := by
  classical
  let pick : Q → Option (List β) := fun f =>
    if h : ∃ u, M.run M.start u = f then some (Classical.choose h) else none
  refine ⟨F.toList.filterMap pick, ?_, ?_⟩
  · intro r hr
    obtain ⟨f, hf, hp⟩ := List.mem_filterMap.mp hr
    by_cases h : ∃ u, M.run M.start u = f
    · simp only [pick, dite_eq_left h, Option.some.injEq] at hp
      rw [← hp, Classical.choose_spec h]
      exact Finset.mem_toList.mp hf
    · simp [pick, dite_eq_right h] at hp
  · intro u hu
    have hex : ∃ v, M.run M.start v = M.run M.start u := ⟨u, rfl⟩
    refine ⟨Classical.choose hex, ?_, ?_⟩
    · exact List.mem_filterMap.mpr ⟨M.run M.start u, Finset.mem_toList.mpr hu,
        by simp [pick, dite_eq_left hex]⟩
    · exact rightEquivalent_of_run_eq M F (Classical.choose_spec hex).symm

/-- **Section 5, representation.** Finitely many selected residual classes is the same as
recognition by a selector with a countable state type and finitely many accepting states. -/
theorem finiteSelectedResiduals_iff [Countable β] (S : List β → Prop) :
    FiniteSelectedResiduals S ↔
      ∃ (Q : Type) (_ : Countable Q) (M : Selector β Q) (F : Finset Q),
        ∀ u, S u ↔ M.run M.start u ∈ F := by
  classical
  constructor
  · rintro ⟨reps, hreps, hcov⟩
    refine ⟨ResidualState S, inferInstance, residualSelector S,
      (reps.map (residualClass S)).toFinset, fun u => ?_⟩
    have hrun : (residualSelector S).run (residualSelector S).start u = residualClass S u := by
      change (residualSelector S).run (residualClass S []) u = _
      rw [residualSelector_run, List.nil_append]
    rw [hrun, List.mem_toFinset, List.mem_map]
    constructor
    · intro hu
      obtain ⟨r, hr, hur⟩ := hcov u hu
      exact ⟨r, hr, ((residualClass_eq_iff S u r).mpr hur).symm⟩
    · rintro ⟨r, hr, hru⟩
      have h : RightEquivalent S r u := (residualClass_eq_iff S r u).mp hru
      exact h.mem_iff.mp (hreps r hr)
  · rintro ⟨Q, _, M, F, hS⟩
    have he : S = fun w => M.run M.start w ∈ F := funext fun u => propext (hS u)
    rw [he]
    exact finiteSelectedResiduals_of_accepting M F

end Representation

end HLMSCountableExample
end Agafonov
