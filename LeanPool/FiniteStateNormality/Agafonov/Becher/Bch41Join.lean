/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import LeanPool.FiniteStateNormality.Agafonov.UniformFrequency
public import LeanPool.FiniteStateNormality.Agafonov.RealNormality
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Aligned blocks of a join

Becher, Carton and Heiber, *Finite-state independence*, Theory of
Computing Systems 62 (2018), Section 4, Proposition 4.2 and Theorem 4.1.

Aligned blocks of even length in a join correspond bijectively to pairs
of equally long coordinate blocks. Uniform frequencies project to uniform
marginals. Conversely, a nonuniform joint frequency and a uniform second
marginal yield two different limiting frequencies in the same column.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology
open scoped BigOperators

/-- The aligned block number i of length r of a stream. -/
def alignedBlock {b : ℕ} (r : ℕ) (x : ℕ → Fin b) (i : ℕ) : Fin r → Fin b :=
  fun s => x (i * r + s.val)

private def sampleCount {A : Type*} [DecidableEq A]
    (z : ℕ → A) (a : A) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => z i = a)).card

private noncomputable def sampleFrequency {A : Type*} [DecidableEq A]
    (z : ℕ → A) (a : A) (n : ℕ) : ℝ :=
  (sampleCount z a n : ℝ) / n

private noncomputable def pairFrequency {A B : Type*} [DecidableEq A] [DecidableEq B]
    (u : ℕ → A) (v : ℕ → B) (c : A) (d : B) (n : ℕ) : ℝ :=
  sampleFrequency (fun i => (u i, v i)) (c, d) n

/-- A sample count is bounded by the number of sampled positions. -/
private theorem sampleCount_le {A : Type*} [DecidableEq A]
    (z : ℕ → A) (a : A) (n : ℕ) :
    sampleCount z a n ≤ n := by
  calc
    sampleCount z a n ≤ (Finset.range n).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_range n

/-- Sample counts grow by at most one per additional position. -/
private theorem sampleCount_gap {A : Type*} [DecidableEq A]
    (z : ℕ → A) (a : A) (m n : ℕ) (hmn : m ≤ n) :
    sampleCount z a m ≤ sampleCount z a n ∧
      sampleCount z a n ≤ sampleCount z a m + (n - m) := by
  simp only [sampleCount, Finset.card_filter]
  apply indicator_sum_gap _ _ m n hmn
  intro i
  split_ifs <;> omega

private theorem sampleFrequency_mem_Icc {A : Type*} [DecidableEq A]
    (z : ℕ → A) (a : A) (n : ℕ) :
    sampleFrequency z a n ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · subst n
      simp [sampleFrequency]
    · have hnR : 0 < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      change (sampleCount z a n : ℝ) / n ≤ 1
      apply (div_le_iff₀ hnR).mpr
      rw [one_mul]
      exact_mod_cast sampleCount_le z a n

/-- Summing joint counts over the second coordinate gives the first marginal. -/
private theorem sampleCount_pair_left {A B : Type*}
    [DecidableEq A] [DecidableEq B] [Fintype B]
    (u : ℕ → A) (v : ℕ → B) (c : A) (n : ℕ) :
    (∑ d : B, sampleCount (fun i => (u i, v i)) (c, d) n) =
      sampleCount u c n := by
  simp only [sampleCount, Finset.card_filter, Prod.mk.injEq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u i = c <;> simp [h]

/-- Summing joint counts over the first coordinate gives the second marginal. -/
private theorem sampleCount_pair_right {A B : Type*}
    [DecidableEq A] [DecidableEq B] [Fintype A]
    (u : ℕ → A) (v : ℕ → B) (d : B) (n : ℕ) :
    (∑ c : A, sampleCount (fun i => (u i, v i)) (c, d) n) =
      sampleCount v d n := by
  simp only [sampleCount, Finset.card_filter, Prod.mk.injEq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i = d <;> simp [h]

private theorem pairFrequency_left {A B : Type*}
    [DecidableEq A] [DecidableEq B] [Fintype B]
    (u : ℕ → A) (v : ℕ → B) (c : A) (n : ℕ) :
    (∑ d : B, pairFrequency u v c d n) = sampleFrequency u c n := by
  simp only [pairFrequency, sampleFrequency, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sampleCount_pair_left]

private theorem pairFrequency_right {A B : Type*}
    [DecidableEq A] [DecidableEq B] [Fintype A]
    (u : ℕ → A) (v : ℕ → B) (d : B) (n : ℕ) :
    (∑ c : A, pairFrequency u v c d n) = sampleFrequency v d n := by
  simp only [pairFrequency, sampleFrequency, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sampleCount_pair_right]

/-- Each complete pair of positions contributes its two individual observations. -/
private theorem sampleCount_even {A : Type*} [DecidableEq A]
    (z : ℕ → A) (a : A) (n : ℕ) :
    sampleCount z a (n * 2) =
      sampleCount (fun i => z (i * 2)) a n +
        sampleCount (fun i => z (i * 2 + 1)) a n := by
  simp only [sampleCount, Finset.card_filter]
  rw [sum_range_mul_eq_blocks (fun i => if z i = a then 1 else 0) n 2,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]

/-- Function-valued aligned blocks use exactly the repository's sampled starts. -/
private theorem aligned_count_eq_step {b : ℕ}
    (x : ℕ → Fin b) (r : ℕ) (w : Fin r → Fin b) (n : ℕ) :
    sampleCount (alignedBlock r x) w n =
      stepBlockCount x (List.ofFn w) r 0 n := by
  simp only [sampleCount, Finset.card_filter, stepBlockCount]
  apply Finset.sum_congr rfl
  intro i _
  simp [blockIndicator, prefixList]
  rfl

/-- Normality gives uniform frequencies at all positive aligned block lengths. -/
private theorem normal_aligned_frequency {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) {r : ℕ} (hr : 0 < r)
    (w : Fin r → Fin b) :
    Tendsto (fun n => sampleFrequency (alignedBlock r x) w n)
      atTop (𝓝 (((b : ℝ) ^ r)⁻¹)) := by
  have h := IsNormal.stepBlockFrequency_tendsto hb hx (List.ofFn w)
    (by simpa only [List.length_ofFn] using hr) 0
  simpa only [sampleFrequency, aligned_count_eq_step, List.length_ofFn] using h

/-- The blocking characterization also gives normality from aligned frequencies. -/
private theorem normal_of_aligned_frequency {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b}
    (h : ∀ (r : ℕ), 0 < r → ∀ w : Fin r → Fin b,
      Tendsto (fun n => sampleFrequency (alignedBlock r x) w n)
        atTop (𝓝 (((b : ℝ) ^ r)⁻¹))) :
    IsNormal x := by
  apply (isWeightedNormal_uniform_iff hb x).mp
  apply (isWeightedNormal_iff_blocking (LetterDistribution.uniform b hb) x).mpr
  intro w hw
  simpa only [sampleFrequency, aligned_count_eq_step, List.ofFn_get,
    LetterDistribution.uniform_wordMass] using h w.length hw w.get

/-- Summing the uniform probability of a double-length word over all words
of one coordinate gives the probability of the other coordinate. -/
private theorem sum_uniform_even {b : ℕ} (hb : 0 < b) (r : ℕ) :
    (∑ _a : Fin r → Fin b, ((b : ℝ) ^ (2 * r))⁻¹) = ((b : ℝ) ^ r)⁻¹ := by
  have htotal : (∑ _a : Fin r → Fin b, ((b : ℝ) ^ r)⁻¹) = 1 := by
    simpa only [LetterDistribution.uniform_wordMass, List.length_ofFn] using
      (LetterDistribution.uniform b hb).sum_wordMass r
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have hpow : (b : ℝ) ^ r ≠ 0 := pow_ne_zero _ hbR
  have heq : ((b : ℝ) ^ (2 * r))⁻¹ =
      ((b : ℝ) ^ r)⁻¹ * ((b : ℝ) ^ r)⁻¹ := by
    rw [two_mul, pow_add]
    field_simp
  simp_rw [heq]
  rw [← Finset.sum_mul, htotal, one_mul]

private theorem uniform_pair_left {b r : ℕ} (hb : 0 < b)
    (u v : ℕ → Fin r → Fin b)
    (h : ∀ c d : Fin r → Fin b,
      Tendsto (fun n => pairFrequency u v c d n)
        atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹)))
    (c : Fin r → Fin b) :
    Tendsto (fun n => sampleFrequency u c n) atTop (𝓝 (((b : ℝ) ^ r)⁻¹)) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin r → Fin b))
    (fun d _ => h c d)
  simpa only [pairFrequency_left, sum_uniform_even hb r] using hsum

private theorem uniform_pair_right {b r : ℕ} (hb : 0 < b)
    (u v : ℕ → Fin r → Fin b)
    (h : ∀ c d : Fin r → Fin b,
      Tendsto (fun n => pairFrequency u v c d n)
        atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹)))
    (d : Fin r → Fin b) :
    Tendsto (fun n => sampleFrequency v d n) atTop (𝓝 (((b : ℝ) ^ r)⁻¹)) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin r → Fin b))
    (fun c _ => h c d)
  simpa only [pairFrequency_right, sum_uniform_even hb r] using hsum

/-! ### Refinement from even block lengths -/

private def concatenatedWord {b : ℕ} (r : ℕ)
    (c d : Fin r → Fin b) (j : Fin (2 * r)) : Fin b :=
  if h : j.val < r then c ⟨j.val, h⟩
  else d ⟨j.val - r, by have hj := j.isLt; omega⟩

/-- A concatenation determines both of its equally long halves. -/
private theorem concatenatedWord_eq_iff {b : ℕ} (r : ℕ)
    (c d c' d' : Fin r → Fin b) :
    concatenatedWord r c d = concatenatedWord r c' d' ↔ c = c' ∧ d = d' := by
  constructor
  · intro h
    constructor
    · funext j
      have hj := congrFun h (⟨j.val, by have hj := j.isLt; omega⟩ : Fin (2 * r))
      simpa only [concatenatedWord, dite_eq_left j.isLt] using hj
    · funext j
      have hge : ¬ r + j.val < r := by omega
      have hs : r + j.val - r = j.val := by omega
      have hj := congrFun h (⟨r + j.val, by have hj := j.isLt; omega⟩ : Fin (2 * r))
      simpa only [concatenatedWord, dite_eq_right hge, hs] using hj
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem alignedBlock_halves {b : ℕ}
    (z : ℕ → Fin b) (r i : ℕ) :
    alignedBlock (2 * r) z i =
      concatenatedWord r (alignedBlock r z (i * 2)) (alignedBlock r z (i * 2 + 1)) := by
  funext j
  by_cases h : j.val < r
  · simp only [alignedBlock, concatenatedWord, dite_eq_left h]
    apply congrArg z
    ring
  · simp only [alignedBlock, concatenatedWord, dite_eq_right h]
    apply congrArg z
    have hs : r + (j.val - r) = j.val := by omega
    calc
      i * (2 * r) + j.val = i * (2 * r) + (r + (j.val - r)) := by rw [hs]
      _ = (i * 2 + 1) * r + (j.val - r) := by ring

private theorem pairFrequency_halves {b : ℕ}
    (z : ℕ → Fin b) (r : ℕ) (c d : Fin r → Fin b) (n : ℕ) :
    pairFrequency (fun i => alignedBlock r z (i * 2))
      (fun i => alignedBlock r z (i * 2 + 1)) c d n =
    sampleFrequency (alignedBlock (2 * r) z) (concatenatedWord r c d) n := by
  have hc :
      sampleCount (fun i => (alignedBlock r z (i * 2), alignedBlock r z (i * 2 + 1)))
        (c, d) n =
      sampleCount (alignedBlock (2 * r) z) (concatenatedWord r c d) n := by
    unfold sampleCount
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Prod.mk.injEq, alignedBlock_halves,
      concatenatedWord_eq_iff]
  unfold pairFrequency sampleFrequency
  rw [hc]

/-- Uniform aligned frequencies at all positive even lengths suffice for
normality. Both halves of a double block contribute to the shorter
frequency, and the bounded-increment interpolation handles every cutoff. -/
private theorem normal_of_even_aligned_frequency {b : ℕ} (hb : 0 < b)
    {z : ℕ → Fin b}
    (h : ∀ (r : ℕ), 0 < r → ∀ w : Fin (2 * r) → Fin b,
      Tendsto (fun n => sampleFrequency (alignedBlock (2 * r) z) w n)
        atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹))) :
    IsNormal z := by
  apply normal_of_aligned_frequency hb
  intro r hr w
  have hpair (c d : Fin r → Fin b) :
      Tendsto (fun n => pairFrequency (fun i => alignedBlock r z (i * 2))
        (fun i => alignedBlock r z (i * 2 + 1)) c d n)
        atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹)) := by
    simpa only [pairFrequency_halves] using h r hr (concatenatedWord r c d)
  have hl := uniform_pair_left hb
    (fun i => alignedBlock r z (i * 2)) (fun i => alignedBlock r z (i * 2 + 1))
    hpair w
  have hh := uniform_pair_right hb
    (fun i => alignedBlock r z (i * 2)) (fun i => alignedBlock r z (i * 2 + 1))
    hpair w
  have hlim : Tendsto (fun n : ℕ =>
      (sampleCount (alignedBlock r z) w (n * 2) : ℝ) / n) atTop
      (𝓝 (((b : ℝ) ^ r)⁻¹ + ((b : ℝ) ^ r)⁻¹)) := by
    simpa only [sampleCount_even, Nat.cast_add, add_div, sampleFrequency] using hl.add hh
  have hall := frequency_tendsto_of_multiples (sampleCount (alignedBlock r z) w)
    (by decide : 0 < (2 : ℕ)) (((b : ℝ) ^ r)⁻¹ + ((b : ℝ) ^ r)⁻¹)
    (sampleCount_gap (alignedBlock r z) w) hlim
  have he : (((b : ℝ) ^ r)⁻¹ + ((b : ℝ) ^ r)⁻¹) / ((2 : ℕ) : ℝ) =
      ((b : ℝ) ^ r)⁻¹ := by ring
  simpa only [sampleFrequency, he] using hall

/-! ### Interleaving and coordinate projections -/

private def wovenWord {b : ℕ} (r : ℕ)
    (c d : Fin r → Fin b) (j : Fin (2 * r)) : Fin b :=
  if j.val % 2 = 0 then c ⟨j.val / 2, by have hj := j.isLt; omega⟩
  else d ⟨j.val / 2, by have hj := j.isLt; omega⟩

private def evenPart {b : ℕ} (r : ℕ) (w : Fin (2 * r) → Fin b) : Fin r → Fin b :=
  fun j => w ⟨2 * j.val, by have hj := j.isLt; omega⟩

private def oddPart {b : ℕ} (r : ℕ) (w : Fin (2 * r) → Fin b) : Fin r → Fin b :=
  fun j => w ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩

private theorem evenPart_woven {b : ℕ} (r : ℕ) (c d : Fin r → Fin b) :
    evenPart r (wovenWord r c d) = c := by
  funext j
  have hm : (2 * j.val) % 2 = 0 := by omega
  have hv : (2 * j.val) / 2 = j.val := by omega
  simp only [evenPart, wovenWord, ite_eq_left hm]
  exact congrArg c (Fin.ext hv)

private theorem oddPart_woven {b : ℕ} (r : ℕ) (c d : Fin r → Fin b) :
    oddPart r (wovenWord r c d) = d := by
  funext j
  have hm : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hv : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [oddPart, wovenWord, ite_eq_right hm]
  exact congrArg d (Fin.ext hv)

private theorem wovenWord_parts {b : ℕ} (r : ℕ) (w : Fin (2 * r) → Fin b) :
    wovenWord r (evenPart r w) (oddPart r w) = w := by
  funext j
  by_cases h : j.val % 2 = 0
  · simp only [wovenWord, ite_eq_left h, evenPart]
    exact congrArg w (Fin.ext (by
      change 2 * (j.val / 2) = j.val
      omega))
  · simp only [wovenWord, ite_eq_right h, oddPart]
    exact congrArg w (Fin.ext (by
      change 2 * (j.val / 2) + 1 = j.val
      omega))

/-- Interleaving is a bijective description of the two coordinate words. -/
private theorem wovenWord_eq_iff {b : ℕ} (r : ℕ) (c d c' d' : Fin r → Fin b) :
    wovenWord r c d = wovenWord r c' d' ↔ c = c' ∧ d = d' := by
  constructor
  · intro h
    constructor
    · simpa only [evenPart_woven] using congrArg (evenPart r) h
    · simpa only [oddPart_woven] using congrArg (oddPart r) h
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem join_at_even {b : ℕ} (x y : ℕ → Fin b) (n : ℕ) :
    join x y (2 * n) = x n := by
  unfold join
  rw [ite_eq_left (show (2 * n) % 2 = 0 by omega),
    show (2 * n) / 2 = n by omega]

private theorem join_at_odd {b : ℕ} (x y : ℕ → Fin b) (n : ℕ) :
    join x y (2 * n + 1) = y n := by
  unfold join
  rw [ite_eq_right (show ¬ (2 * n + 1) % 2 = 0 by omega),
    show (2 * n + 1) / 2 = n by omega]

/-- The double-length aligned block of the join is the interleaving of the
two coordinate blocks at the very same block rank. -/
private theorem alignedBlock_join {b : ℕ} (x y : ℕ → Fin b) (r i : ℕ) :
    alignedBlock (2 * r) (join x y) i =
      wovenWord r (alignedBlock r x i) (alignedBlock r y i) := by
  funext j
  by_cases h : j.val % 2 = 0
  · have he : i * (2 * r) + j.val = 2 * (i * r + j.val / 2) := by
      rw [show i * (2 * r) = 2 * (i * r) by ring]
      omega
    simp only [alignedBlock, wovenWord, ite_eq_left h]
    rw [he, join_at_even]
  · have he : i * (2 * r) + j.val = 2 * (i * r + j.val / 2) + 1 := by
      rw [show i * (2 * r) = 2 * (i * r) by ring]
      omega
    simp only [alignedBlock, wovenWord, ite_eq_right h]
    rw [he, join_at_odd]

/-- Each joint occurrence is exactly one occurrence of the woven word. -/
private theorem pairFrequency_join {b : ℕ} (x y : ℕ → Fin b)
    (r : ℕ) (c d : Fin r → Fin b) (n : ℕ) :
    pairFrequency (alignedBlock r x) (alignedBlock r y) c d n =
      sampleFrequency (alignedBlock (2 * r) (join x y)) (wovenWord r c d) n := by
  have hc :
      sampleCount (fun i => (alignedBlock r x i, alignedBlock r y i)) (c, d) n =
      sampleCount (alignedBlock (2 * r) (join x y)) (wovenWord r c d) n := by
    unfold sampleCount
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Prod.mk.injEq, alignedBlock_join, wovenWord_eq_iff]
  unfold pairFrequency sampleFrequency
  rw [hc]

private theorem normal_join_pair {b : ℕ} (hb : 0 < b)
    {x y : ℕ → Fin b} (h : IsNormal (join x y)) {r : ℕ} (hr : 0 < r)
    (c d : Fin r → Fin b) :
    Tendsto (fun n => pairFrequency (alignedBlock r x) (alignedBlock r y) c d n)
      atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹)) := by
  simpa only [pairFrequency_join] using
    normal_aligned_frequency hb h (show 0 < 2 * r by omega) (wovenWord r c d)

/-- Odd and even projections of a normal join are normal (first coordinate). -/
theorem isNormal_join_left {b : ℕ} (hb : 0 < b) {x y : ℕ → Fin b}
    (h : IsNormal (join x y)) : IsNormal x := by
  apply normal_of_aligned_frequency hb
  intro r hr c
  exact uniform_pair_left hb (alignedBlock r x) (alignedBlock r y)
    (normal_join_pair hb h hr) c

/-- Second coordinate. -/
theorem isNormal_join_right {b : ℕ} (hb : 0 < b) {x y : ℕ → Fin b}
    (h : IsNormal (join x y)) : IsNormal y := by
  apply normal_of_aligned_frequency hb
  intro r hr d
  exact uniform_pair_right hb (alignedBlock r x) (alignedBlock r y)
    (normal_join_pair hb h hr) d

/-! ### A defective column of joint block frequencies -/

/-- Failure of a real limit gives positive cutoffs separated from the
proposed limit by a fixed positive distance. -/
private theorem exists_separated_cutoffs {f : ℕ → ℝ} {p : ℝ}
    (h : ¬ Tendsto f atTop (𝓝 p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ n, 1 ≤ m n ∧ ε ≤ dist (f (m n)) p := by
  classical
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  have hfreq : ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ ε ≤ dist (f n) p := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, hd⟩ := hbad (max 1 N)
    exact ⟨n, (le_max_right 1 N).trans hn, (le_max_left 1 N).trans hn, hd⟩
  obtain ⟨m, hm, hsep⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨ε, hε, m, hm, hsep⟩

/-- If all the aligned pair frequencies at every positive length are uniform,
the even-length characterization makes the join normal. -/
private theorem normal_join_of_uniform_pairs {b : ℕ} (hb : 0 < b)
    {x y : ℕ → Fin b}
    (h : ∀ (r : ℕ), 0 < r → ∀ c d : Fin r → Fin b,
      Tendsto (fun n => pairFrequency (alignedBlock r x) (alignedBlock r y) c d n)
        atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹))) :
    IsNormal (join x y) := by
  apply normal_of_even_aligned_frequency hb
  intro r hr w
  simpa only [pairFrequency_join, wovenWord_parts] using
    h r hr (evenPart r w) (oddPart r w)

/-- A nonuniform column entry cannot be the common value of a column
whose total equals its uniform marginal. -/
private theorem exists_distinct_column_entry {b : ℕ} (hb : 0 < b)
    (r : ℕ) (π : (Fin r → Fin b) → ℝ) (c : Fin r → Fin b)
    (hmass : (∑ a, π a) = ((b : ℝ) ^ r)⁻¹)
    (hbad : π c ≠ ((b : ℝ) ^ (2 * r))⁻¹) :
    ∃ c' : Fin r → Fin b, π c ≠ π c' := by
  classical
  by_contra h
  have hconst (a : Fin r → Fin b) : π a = π c := by
    by_contra ha
    exact h ⟨a, Ne.symm ha⟩
  have heq := hmass.trans (sum_uniform_even hb r).symm
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at heq
  have hcard : (Fintype.card (Fin r → Fin b) : ℝ) ≠ 0 := by
    have hc : 0 < Fintype.card (Fin r → Fin b) := Fintype.card_pos_iff.mpr ⟨c⟩
    exact_mod_cast Nat.ne_of_gt hc
  exact hbad (mul_left_cancel₀ hcard heq)

/-- If y is normal and the join is not, some aligned block pair frequency fails to be
uniform: there are a block length r ≥ 1, aligned blocks c, c', d of length r, and a strictly
increasing sequence of cutoffs m along which the joint frequencies of (c, d) and (c', d) in
(x, y) converge to two different limits. -/
theorem join_not_normal_defect {b : ℕ} (hb : 2 ≤ b) {x y : ℕ → Fin b}
    (hy : IsNormal y) (hxy : ¬ IsNormal (join x y)) :
    ∃ (r : ℕ) (c c' d : Fin r → Fin b) (m : ℕ → ℕ), 1 ≤ r ∧ StrictMono m ∧
      ∃ l l' : ℝ, l ≠ l' ∧
        Tendsto (fun n => (((Finset.range (m n)).filter
          (fun i => alignedBlock r x i = c ∧ alignedBlock r y i = d)).card : ℝ) / (m n : ℝ))
          atTop (𝓝 l) ∧
        Tendsto (fun n => (((Finset.range (m n)).filter
          (fun i => alignedBlock r x i = c' ∧ alignedBlock r y i = d)).card : ℝ) / (m n : ℝ))
          atTop (𝓝 l') := by
  classical
  have hb' : 0 < b := by omega
  have hbad : ¬ ∀ (r : ℕ), 0 < r → ∀ c d : Fin r → Fin b,
      Tendsto (fun n => pairFrequency (alignedBlock r x) (alignedBlock r y) c d n)
        atTop (𝓝 (((b : ℝ) ^ (2 * r))⁻¹)) :=
    fun h => hxy (normal_join_of_uniform_pairs hb' h)
  obtain ⟨r, hrbad⟩ := not_forall.mp hbad
  obtain ⟨hr, hbad'⟩ := Classical.not_imp.mp hrbad
  obtain ⟨c, hc⟩ := not_forall.mp hbad'
  obtain ⟨d, hd⟩ := not_forall.mp hc
  obtain ⟨ε, hε, m, hm, hsep⟩ := exists_separated_cutoffs hd
  let f : ℕ → (Fin r → Fin b) → ℝ :=
    fun n a => pairFrequency (alignedBlock r x) (alignedBlock r y) a d (m n)
  have hcompact :
      IsCompact {v : (Fin r → Fin b) → ℝ | ∀ a, v a ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hf (n : ℕ) : f n ∈ {v : (Fin r → Fin b) → ℝ | ∀ a, v a ∈ Set.Icc (0 : ℝ) 1} := by
    intro a
    exact sampleFrequency_mem_Icc
      (fun i => (alignedBlock r x i, alignedBlock r y i)) (a, d) (m n)
  obtain ⟨π, _hπ, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hf
  let k : ℕ → ℕ := m ∘ φ
  have hk : StrictMono k := hm.comp hφ
  have hcell (a : Fin r → Fin b) :
      Tendsto (fun n => pairFrequency (alignedBlock r x) (alignedBlock r y) a d (k n))
        atTop (𝓝 (π a)) :=
    (tendsto_pi_nhds.mp hlim) a
  have hbadπ : π c ≠ ((b : ℝ) ^ (2 * r))⁻¹ := by
    intro he
    have h := hcell c
    rw [he] at h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
    exact (not_lt_of_ge (hsep (φ N)).2) (hN N le_rfl)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin r → Fin b))
    (fun a _ => hcell a)
  have hymarginal := (normal_aligned_frequency hb' hy hr d).comp hk.tendsto_atTop
  have hsum' : Tendsto (fun n =>
      ∑ a : Fin r → Fin b, pairFrequency (alignedBlock r x) (alignedBlock r y) a d (k n))
      atTop (𝓝 (((b : ℝ) ^ r)⁻¹)) := by
    simpa only [pairFrequency_right, Function.comp_def] using hymarginal
  have hmass : (∑ a, π a) = ((b : ℝ) ^ r)⁻¹ :=
    tendsto_nhds_unique hsum hsum'
  obtain ⟨c', hne⟩ := exists_distinct_column_entry hb' r π c hmass hbadπ
  refine ⟨r, c, c', d, k, by omega, hk, π c, π c', hne, ?_, ?_⟩
  · simpa only [pairFrequency, sampleFrequency, sampleCount, Prod.mk.injEq] using hcell c
  · simpa only [pairFrequency, sampleFrequency, sampleCount, Prod.mk.injEq] using hcell c'

end Agafonov.Becher
