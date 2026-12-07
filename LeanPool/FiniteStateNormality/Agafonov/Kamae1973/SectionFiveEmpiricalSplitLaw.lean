/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveShiftedEmpiricalLaw
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splitting sliding empirical block laws

A sampled block of length m + n decomposes into its initial m letters and
its subsequent n letters.  The two marginals of the resulting finite joint
law are the ordinary empirical m-block law and the empirical n-block law of
the m-shifted sequence.  This is the finite entropy splitting step in
Kamae (1973), Lemma 5.1, pp. 147–148.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Joint empirical law of the initial m-block and the subsequent n-block.
This is the sampled pair construction in Kamae (1973), Lemma 5.1. -/
noncomputable def empiricalSplitLaw
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N m n : ℕ) :
    ((Fin m → C) × (Fin n → C)) → ℝ :=
  fun uv => empiricalLaw x N (m + n) (Fin.append uv.1 uv.2)

/-- The block read from the start i, including positions past a finite cutoff. -/
private def sampledWindow {C : Type*}
    (x : ℕ → C) (i n : ℕ) : Fin n → C :=
  fun j => x (i + j.val)

/-- Indicator of a fixed word at one sampled starting position. -/
private def sampledHit {C : Type*} [DecidableEq C]
    (x : ℕ → C) (i n : ℕ) (w : Fin n → C) : ℕ :=
  if w = sampledWindow x i n then 1 else 0

/-- The same one-start point mass regarded as a real array. -/
private def sampledMass {C : Type*} [DecidableEq C]
    (x : ℕ → C) (i n : ℕ) (w : Fin n → C) : ℝ :=
  (sampledHit x i n w : ℝ)

/-- Adding one sampled starting position increments exactly the matching word. -/
private theorem sampledWordCount_succ {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N + sampledHit x N n w := by
  simp [wordCount, List.range_succ, sampledHit, prefixList, eq_comm]
  rfl

/-- Sliding counts are sums of the individual starting-position hits. -/
private theorem sampledWordCount_eq_sum {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    wordCount x (List.ofFn w) N =
      ∑ i ∈ Finset.range N, sampledHit x i n w := by
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      rw [sampledWordCount_succ, Finset.sum_range_succ, ih]

/-- Every empirical mass is the average of its one-start point masses,
also when N is zero. -/
private theorem empiricalLaw_eq_sampledMass_average
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    empiricalLaw x N n w =
      (∑ i ∈ Finset.range N, sampledMass x i n w) / (N : ℝ) := by
  unfold empiricalLaw
  apply congrArg (fun z : ℝ => z / (N : ℝ))
  simp only [sampledMass]
  rw [← Nat.cast_sum, sampledWordCount_eq_sum]

/-- A sampled long word is the concatenation of its sampled prefix
and the following block of the shifted sequence. -/
private theorem sampledWindow_append
    {C : Type*} (x : ℕ → C) (i m n : ℕ) :
    sampledWindow x i (m + n) =
      Fin.append (sampledWindow x i m)
        (sampledWindow (shiftSequence x m) i n) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [sampledWindow]
  · simp [sampledWindow, shiftSequence, Nat.add_left_comm]

/-- A concatenated word hits at one start exactly when both its prefix and
shifted suffix hit at that start. -/
private theorem sampledHit_append
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (i m n : ℕ)
    (u : Fin m → C) (v : Fin n → C) :
    sampledHit x i (m + n) (Fin.append u v) =
      if u = sampledWindow x i m ∧
          v = sampledWindow (shiftSequence x m) i n then 1 else 0 := by
  unfold sampledHit
  rw [sampledWindow_append]
  have hiff :
      (Fin.append u v =
        Fin.append (sampledWindow x i m)
          (sampledWindow (shiftSequence x m) i n)) ↔
      (u = sampledWindow x i m ∧
        v = sampledWindow (shiftSequence x m) i n) := by
    constructor
    · intro heq
      have hpair :
          (u, v) =
            (sampledWindow x i m, sampledWindow (shiftSequence x m) i n) :=
        (Fin.appendEquiv (α := C) m n).injective heq
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [hiff]

/-- Summing the suffix coordinate of a one-start law leaves precisely
the initial word indicator. -/
private theorem sampledMass_sum_suffix
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (i m n : ℕ) (u : Fin m → C) :
    (∑ v : Fin n → C,
      sampledMass x i (m + n) (Fin.append u v)) =
        sampledMass x i m u := by
  classical
  simp only [sampledMass]
  simp_rw [sampledHit_append]
  by_cases hu : u = sampledWindow x i m
  · simp [sampledHit, hu]
  · simp [sampledHit, hu]

/-- Summing the initial coordinate of a one-start law leaves precisely
the following word indicator in the m-shifted sequence. -/
private theorem sampledMass_sum_prefix
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (i m n : ℕ) (v : Fin n → C) :
    (∑ u : Fin m → C,
      sampledMass x i (m + n) (Fin.append u v)) =
        sampledMass (shiftSequence x m) i n v := by
  classical
  simp only [sampledMass]
  simp_rw [sampledHit_append]
  by_cases hv : v = sampledWindow (shiftSequence x m) i n
  · simp [sampledHit, hv]
  · simp [sampledHit, hv]

/-- Exchanging a finite coordinate sum and a finite sample average requires
no positivity of the cutoff; real division is totalized. -/
private theorem sum_averages_swap
    {D : Type*} [Fintype D] (f : D → ℕ → ℝ) (N : ℕ) :
    (∑ d : D, (∑ i ∈ Finset.range N, f d i) / (N : ℝ)) =
      (∑ i ∈ Finset.range N, ∑ d : D, f d i) / (N : ℝ) := by
  classical
  calc
    (∑ d : D, (∑ i ∈ Finset.range N, f d i) / (N : ℝ)) =
        (∑ d : D, ∑ i ∈ Finset.range N, f d i) / (N : ℝ) := by
          simp only [div_eq_mul_inv]
          conv_rhs => rw [Finset.sum_mul]
    _ = (∑ i ∈ Finset.range N, ∑ d : D, f d i) / (N : ℝ) := by
          rw [Finset.sum_comm]

/-- Each sampled joint block mass is nonnegative. -/
theorem empiricalSplitLaw_nonneg
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N m n : ℕ)
    (uv : (Fin m → C) × (Fin n → C)) :
    0 ≤ empiricalSplitLaw x N m n uv := by
  exact empiricalLaw_nonneg x N (m + n) (Fin.append uv.1 uv.2)

/-- At a positive cutoff the joint masses sum to one, by the
concatenation equivalence. -/
theorem empiricalSplitLaw_sum_eq_one
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    ∑ uv, empiricalSplitLaw x N m n uv = 1 := by
  classical
  calc
    (∑ uv, empiricalSplitLaw x N m n uv) =
        ∑ uv : (Fin m → C) × (Fin n → C),
          empiricalLaw x N (m + n)
            ((Fin.appendEquiv (α := C) m n) uv) := by
              rfl
    _ = ∑ w : Fin (m + n) → C, empiricalLaw x N (m + n) w := by
          exact (Fin.appendEquiv (α := C) m n).sum_comp
            (fun w => empiricalLaw x N (m + n) w)
    _ = 1 := empiricalLaw_sum_eq_one x hN (m + n)

/-- The first joint marginal is exactly the empirical prefix law, at
every cutoff including zero. -/
theorem finiteFstMarginal_empiricalSplitLaw
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N m n : ℕ) :
    finiteFstMarginal (empiricalSplitLaw x N m n) =
      empiricalLaw x N m := by
  classical
  funext u
  change (∑ v : Fin n → C, empiricalSplitLaw x N m n (u, v)) =
    empiricalLaw x N m u
  calc
    (∑ v : Fin n → C, empiricalSplitLaw x N m n (u, v)) =
        (∑ v : Fin n → C,
          (∑ i ∈ Finset.range N,
            sampledMass x i (m + n) (Fin.append u v)) / (N : ℝ)) := by
          apply Finset.sum_congr rfl
          intro v _
          exact empiricalLaw_eq_sampledMass_average
            x N (m + n) (Fin.append u v)
    _ = (∑ i ∈ Finset.range N,
          ∑ v : Fin n → C,
            sampledMass x i (m + n) (Fin.append u v)) / (N : ℝ) := by
          exact sum_averages_swap
            (fun (v : Fin n → C) i =>
              sampledMass x i (m + n) (Fin.append u v)) N
    _ = (∑ i ∈ Finset.range N, sampledMass x i m u) / (N : ℝ) := by
          apply congrArg (fun z : ℝ => z / (N : ℝ))
          apply Finset.sum_congr rfl
          intro i _
          exact sampledMass_sum_suffix x i m n u
    _ = empiricalLaw x N m u :=
      (empiricalLaw_eq_sampledMass_average x N m u).symm

/-- The second joint marginal is exactly the empirical suffix law of
the sequence shifted by m, at every cutoff including zero. -/
theorem finiteSndMarginal_empiricalSplitLaw
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N m n : ℕ) :
    finiteSndMarginal (empiricalSplitLaw x N m n) =
      empiricalLaw (shiftSequence x m) N n := by
  classical
  funext v
  change (∑ u : Fin m → C, empiricalSplitLaw x N m n (u, v)) =
    empiricalLaw (shiftSequence x m) N n v
  calc
    (∑ u : Fin m → C, empiricalSplitLaw x N m n (u, v)) =
        (∑ u : Fin m → C,
          (∑ i ∈ Finset.range N,
            sampledMass x i (m + n) (Fin.append u v)) / (N : ℝ)) := by
          apply Finset.sum_congr rfl
          intro u _
          exact empiricalLaw_eq_sampledMass_average
            x N (m + n) (Fin.append u v)
    _ = (∑ i ∈ Finset.range N,
          ∑ u : Fin m → C,
            sampledMass x i (m + n) (Fin.append u v)) / (N : ℝ) := by
          exact sum_averages_swap
            (fun (u : Fin m → C) i =>
              sampledMass x i (m + n) (Fin.append u v)) N
    _ = (∑ i ∈ Finset.range N,
          sampledMass (shiftSequence x m) i n v) / (N : ℝ) := by
          apply congrArg (fun z : ℝ => z / (N : ℝ))
          apply Finset.sum_congr rfl
          intro i _
          exact sampledMass_sum_prefix x i m n v
    _ = empiricalLaw (shiftSequence x m) N n v :=
      (empiricalLaw_eq_sampledMass_average (shiftSequence x m) N n v).symm

/-- Concatenation preserves the entropy of the sampled finite law. -/
theorem finiteLawEntropy_empiricalSplitLaw
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N m n : ℕ) :
    finiteLawEntropy (empiricalSplitLaw x N m n) =
      finiteLawEntropy (empiricalLaw x N (m + n)) := by
  classical
  unfold finiteLawEntropy
  calc
    (∑ uv, Real.negMulLog (empiricalSplitLaw x N m n uv)) =
        ∑ uv : (Fin m → C) × (Fin n → C),
          Real.negMulLog
            (empiricalLaw x N (m + n)
              ((Fin.appendEquiv (α := C) m n) uv)) := by
                rfl
    _ = ∑ w : Fin (m + n) → C,
          Real.negMulLog (empiricalLaw x N (m + n) w) := by
            exact (Fin.appendEquiv (α := C) m n).sum_comp
              (fun w => Real.negMulLog (empiricalLaw x N (m + n) w))

/-- At a positive cutoff, block entropy is at most the sum of the
initial-block entropy and the shifted suffix-block entropy.  This is the
finite entropy inequality in Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem finiteLawEntropy_empirical_add_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    finiteLawEntropy (empiricalLaw x N (m + n)) ≤
      finiteLawEntropy (empiricalLaw x N m) +
        finiteLawEntropy (empiricalLaw (shiftSequence x m) N n) := by
  have hbound := finiteLawEntropy_le_add_marginals
    (empiricalSplitLaw x N m n)
    (empiricalSplitLaw_nonneg x N m n)
    (empiricalSplitLaw_sum_eq_one x hN m n)
  simpa only [finiteLawEntropy_empiricalSplitLaw,
    finiteFstMarginal_empiricalSplitLaw,
    finiteSndMarginal_empiricalSplitLaw] using hbound

end

end Agafonov.Kamae1973
