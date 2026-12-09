/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SetDimension

/-!
# Dimension of classes of eventually periodic streams

Dai, Lathrop, Lutz and Mayordomo (2004), Observation 5.1, Lemma 5.2
and Corollaries 5.3–5.4. A periodic pattern is indexed by absolute
residue classes. A finite collection of clocks covers all patterns.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter
open scoped BigOperators

open Classical in
/-- Relative dimension has the same order properties on the rational part (DLLM 5.1). -/
theorem rationalDimensionLaws_holds : rationalDimensionLawsStatement := by
  refine ⟨fun X => ⟨paperDim_nonneg _, paperDim_mono Set.inter_subset_left, paperDim_le_one _⟩,
    fun _ _ h => paperDim_mono h, fun X Y => ?_⟩
  unfold rationalDimension
  rw [Set.union_inter_distrib_right]
  exact unionDimension_holds _ _

open Classical in
private theorem finite_union_dim_zero {α : Type*} (f : α → Set Sequence)
    (I : Finset α) (h : ∀ j ∈ I, paperDim (f j) = 0) :
    paperDim {S | ∃ j ∈ I, S ∈ f j} = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    have he : {S | ∃ j ∈ (∅ : Finset α), S ∈ f j} = ∅ := by ext S; simp
    rw [he, paperDim_empty]
  | insert j J _ ih =>
    have he : {S | ∃ i ∈ insert j J, S ∈ f i} =
        f j ∪ {S | ∃ i ∈ J, S ∈ f i} := by
      ext S
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨i, rfl | hi, hS⟩
        · exact Or.inl hS
        · exact Or.inr ⟨i, hi, hS⟩
      · rintro (hS | ⟨i, hi, hS⟩)
        · exact ⟨j, Or.inl rfl, hS⟩
        · exact ⟨i, Or.inr hi, hS⟩
    rw [he, unionDimension_holds, h j (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), max_self]

open Classical in
private def phase {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n :=
  ⟨t % n, Nat.mod_lt _ hn⟩

open Classical in
private def followsPattern {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) : Set Sequence :=
  {S | ∃ m : ℕ, ∀ t ≥ m, S t = f (phase hn t)}

open Classical in
private theorem periodic_add_multiple {S : Sequence} {m n : ℕ}
    (hS : ∀ j, m ≤ j → S (j + n) = S j) (j : ℕ) (hj : m ≤ j) (k : ℕ) :
    S (j + n*k) = S j := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hS _ (hj.trans (Nat.le_add_right _ _)), ih]

open Classical in
private theorem periodic_follows_pattern {S : Sequence} {n : ℕ} (hn : 0 < n)
    (hS : S ∈ PeriodicTail n) : ∃ f : Fin n → Bool, S ∈ followsPattern hn f := by
  obtain ⟨_, m, hm⟩ := hS
  let f (q : Fin n) := S (n*m + q.val)
  have hn' : 1 ≤ n := hn
  have hb : m ≤ n*m := by simpa only [one_mul] using Nat.mul_le_mul_right m hn'
  refine ⟨f, m, fun t ht => ?_⟩
  have hsame : t + n*m = (n*m + t%n) + n*(t/n) := by
    have h := Nat.mod_add_div t n
    omega
  have h₁ := periodic_add_multiple hm t ht m
  have h₂ := periodic_add_multiple hm (n*m + t%n) (hb.trans (Nat.le_add_right _ _)) (t/n)
  rw [hsame, h₂] at h₁
  exact h₁.symm

open Classical in
private def clock {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (p : ℚ) (hp : 0 < p) (hp' : p < 1) : Gambler where
  states := n
  accounts := 1
  positive := Nat.zero_lt_succ 0
  start := phase hn 0
  step q _ := phase hn (q.val + 1)
  bet q _ := if f q then p else 1 - p
  bet_mem q _ := by
    split
    · exact ⟨hp.le, hp'.le⟩
    · constructor <;> linarith
  seed _ := 1
  seed_nonneg _ := zero_le_one

open Classical in
private theorem clock_position {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (p : ℚ) (hp : 0 < p) (hp' : p < 1) (S : Sequence) (t : ℕ) :
    (clock hn f p hp hp').runFrom (phase hn 0) (pref S t) = phase hn t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hword : pref S (t+1) = pref S t ++ [S t] := List.ofFn_succ_last
    rw [hword, Gambler.runFrom_append, ih]
    apply Fin.ext
    change (t%n+1)%n = (t+1)%n
    exact Nat.mod_add_mod t n 1

open Classical in
private theorem clock_returns_pos {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (p : ℚ) (hp : 0 < p) (hp' : p < 1) (q : Fin n) (w : Word) :
    0 < (clock hn f p hp hp').multiplier (0 : Fin 1) q w := by
  induction w generalizing q with
  | nil => exact zero_lt_one
  | cons b w ih =>
    have h : 0 < (if b then (if f q then p else 1-p) else 1-(if f q then p else 1-p)) := by
      cases f q <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith
    exact mul_pos (mul_pos (by norm_num) h) (ih _)

open Classical in
private theorem clock_capital_pos {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (p : ℚ) (hp : 0 < p) (hp' : p < 1) (w : Word) :
    0 < (clock hn f p hp hp').capital w := by
  rw [Gambler.capital_single _ (by rfl : (clock hn f p hp hp').accounts = 1)]
  change 0 < 1 * (clock hn f p hp hp').multiplier (0 : Fin 1) (phase hn 0) w
  rw [one_mul]
  exact clock_returns_pos hn f p hp hp' _ _

open Classical in
private theorem clock_correct_step {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (p : ℚ) (hp : 0 < p) (hp' : p < 1) (s : ℝ) (S : Sequence) (t : ℕ)
    (ht : S t = f (phase hn t)) :
    let G := clock hn f p hp hp'
    G.gale s (pref S (t+1)) = ((2 : ℝ)^s * (p : ℝ)) * G.gale s (pref S t) := by
  dsimp only
  let G := clock hn f p hp hp'
  have hword : pref S (t+1) = pref S t ++ [S t] := List.ofFn_succ_last
  have hrun : G.runFrom G.start (pref S t) = phase hn t := clock_position hn f p hp hp' S t
  have hc : G.capital (pref S (t+1)) = G.capital (pref S t) * (2*p) := by
    rw [hword, G.capital_single rfl, Gambler.multiplier_append, hrun, G.capital_single rfl]
    have hbit : G.multiplier (G.sole rfl) (phase hn t) [S t] = 2*p := by
      change 2 * (if S t then (if f (phase hn t) then p else 1-p)
        else 1-(if f (phase hn t) then p else 1-p)) * 1 = 2*p
      rw [mul_one]
      congr 1
      rw [ht]
      cases f (phase hn t) <;> simp only [Bool.false_eq_true, ite_false, ite_true, sub_sub_cancel]
    erw [hbit]
    ring
  change G.gale s (pref S (t+1)) = _
  have hpos : (0 : ℝ) < 2 := by norm_num
  have he : (2 : ℝ) ^ (s - 1) * 2 = (2 : ℝ)^s := by
    calc
      _ = (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]
  rw [Gambler.gale, Gambler.gale, hc, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat]
  have hlen (n : ℕ) : (pref S n).length = n := List.length_ofFn
  simp only [hlen, Nat.cast_succ, mul_add, mul_one, Real.rpow_add hpos]
  calc
    _ = ((2 : ℝ) ^ (s-1) * 2) * (p : ℝ) *
        ((2 : ℝ) ^ ((s-1)*t) * (G.capital (pref S t) : ℝ)) := by ring
    _ = _ := by rw [he]

open Classical in
private theorem pattern_dim_zero {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) :
    paperDim (followsPattern hn f) = 0 := by
  apply le_antisymm ?_ (paperDim_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  suffices ε ∈ exponents (followsPattern hn f) by
    rw [zero_add]
    exact paperDim_le_of_mem this
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hlo : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hlo
  have hpQ : 0 < p := by exact_mod_cast (Real.rpow_pos_of_pos h₂ _).trans hp
  have hpQ' : p < 1 := by exact_mod_cast hp'
  let G := clock hn f p hpQ hpQ'
  let ρ := (2 : ℝ) ^ ε * (p : ℝ)
  have hρ : 1 < ρ := by
    have ht := mul_lt_mul_of_pos_left hp (Real.rpow_pos_of_pos h₂ ε)
    rw [← Real.rpow_add h₂, add_neg_cancel, Real.rpow_zero] at ht
    exact ht
  refine ⟨hε.le, G, fun S hS M N => ?_⟩
  obtain ⟨m, hm⟩ := hS
  have hpos : 0 < G.gale ε (pref S m) :=
    mul_pos (Real.rpow_pos_of_pos h₂ _) (by exact_mod_cast clock_capital_pos hn f p hpQ hpQ' (pref
      S m))
  have hterm (k : ℕ) : G.gale ε (pref S (m+k)) = G.gale ε (pref S m) * ρ^k := by
    induction k with
    | zero => simp only [Nat.add_zero, pow_zero, mul_one]
    | succ k ih =>
      rw [show m+(k+1) = (m+k)+1 by omega,
        clock_correct_step hn f p hpQ hpQ' ε S (m+k) (hm _ (Nat.le_add_right _ _)), ih,
        pow_succ]
      change ρ * (G.gale ε (pref S m) * ρ^k) = _
      ring
  have ht : Tendsto (fun k : ℕ => ρ^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hρ
  obtain ⟨k, hk, hM⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (eventually_gt_atTop (M / G.gale ε (pref S m))))).exists
  refine ⟨m+k, hk.trans (Nat.le_add_left _ _), ?_⟩
  rw [hterm, mul_comm]
  exact (div_lt_iff₀ hpos).mp hM

open Classical in
private theorem relative_of_rational {X : Set Sequence} (h : X ⊆ RationalSequences) :
    rationalDimension X = paperDim X := by
  unfold rationalDimension
  rw [Set.inter_eq_left.mpr h]

open Classical in
/-- Every class of a fixed positive eventual period has dimension zero (DLLM 5.2). -/
theorem fixedPeriodDimension_holds : fixedPeriodDimensionStatement := by
  intro n hn
  refine ⟨relative_of_rational (fun _ h => ⟨n,h⟩), ?_⟩
  apply le_antisymm _ (paperDim_nonneg _)
  have hsub : PeriodicTail n ⊆ {S | ∃ f ∈ (Finset.univ : Finset (Fin n → Bool)),
      S ∈ followsPattern hn f} := by
    intro S hS
    obtain ⟨f, hf⟩ := periodic_follows_pattern hn hS
    exact ⟨f, Finset.mem_univ _, hf⟩
  exact (paperDim_mono hsub).trans_eq (finite_union_dim_zero (followsPattern hn) _
    (fun f _ => pattern_dim_zero hn f))

open Classical in
/-- A finite bound on eventual periods still gives dimension zero (DLLM 5.3). -/
theorem boundedPeriodDimension_holds : boundedPeriodDimensionStatement := by
  intro n _
  refine ⟨relative_of_rational (by rintro S ⟨k, _, hk⟩; exact ⟨k,hk⟩), ?_⟩
  have he : BoundedPeriods n = {S | ∃ k ∈ Finset.range (n+1), S ∈ PeriodicTail k} := by
    ext S
    simp only [BoundedPeriods, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff]
  rw [he]
  apply finite_union_dim_zero
  intro k _
  by_cases hk : 0 < k
  · exact (fixedPeriodDimension_holds k hk).2
  · have hz : PeriodicTail k = ∅ := by ext S; simp [PeriodicTail, hk]
    rw [hz, paperDim_empty]

open Classical in
/-- A finite class of eventual periodic streams has dimension zero (DLLM 5.4). -/
theorem finiteRationalPartDimension_holds : finiteRationalPartDimensionStatement := by
  intro X hX
  let F := hX.toFinset
  have he : X ∩ RationalSequences = {T | ∃ S ∈ F, T ∈ ({S} : Set Sequence)} := by
    ext T
    simp [F]
  unfold rationalDimension
  rw [he]
  apply finite_union_dim_zero
  intro S hS
  obtain ⟨k,hk⟩ : S ∈ RationalSequences := (hX.mem_toFinset.mp hS).2
  apply le_antisymm _ (paperDim_nonneg _)
  have hsub : ({S} : Set Sequence) ⊆ PeriodicTail k := Set.singleton_subset_iff.mpr hk
  exact (paperDim_mono hsub).trans_eq (fixedPeriodDimension_holds k hk.1).2


end Agafonov.FSD
