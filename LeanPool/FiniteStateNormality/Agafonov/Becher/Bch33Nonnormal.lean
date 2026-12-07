/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStationary

/-!
# Nonnormality and aligned block frequencies

The aligned characterization below is the uniform specialization of
Agafonov's weighted Niven equivalence: weighted sliding normality is equivalent
to aligned blocking normality.  The extraction of a nonuniform limiting block
law is the compactness step in the nonnormal-to-compression argument.

The intended compression conclusion is the nonnormal direction of Becher and
Heiber, “Normal numbers and finite automata,” Theoretical Computer Science 477
(2013), and Becher, Carton, and Heiber, “Finite-state independence,” Theory of
Computing Systems 62 (2018), Section 3.  The prefix-code and one-to-one
transducer interfaces required for the remaining steps are not present in the
checked project tree.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology
open scoped BigOperators

/-- Classical normality is equivalent to uniform frequencies of aligned
nonoverlapping blocks, normalized by the number of sampled blocks. -/
theorem isNormal_iff_alignedBlockFrequency_tendsto {b : ℕ} (hb : 0 < b)
    (x : ℕ → Fin b) :
    IsNormal x ↔
      ∀ k : ℕ, 0 < k → ∀ w : Fin k → Fin b,
        Tendsto
          (fun n : ℕ =>
            (stepBlockCount x (List.ofFn w) k 0 n : ℝ) / n)
          atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
  calc
    IsNormal x ↔ IsWeightedNormal (LetterDistribution.uniform b hb) x :=
      (isWeightedNormal_uniform_iff hb x).symm
    _ ↔ IsWeightedBlockingNormal (LetterDistribution.uniform b hb) x :=
      isWeightedNormal_iff_blocking _ _
    _ ↔ _ := by
      simp only [IsWeightedBlockingNormal, LetterDistribution.uniform_wordMass]
      constructor
      · intro h k hk w
        have hw : 0 < (List.ofFn w).length := by simpa using hk
        have h' := h (List.ofFn w) hw
        simpa only [List.length_ofFn] using h'
      · intro h w hw
        simpa [List.ofFn_get] using h w.length hw w.get

/-- Failure of convergence of a real sequence gives a fixed positive
deviation at arbitrarily large indices. -/
theorem exists_deviation_of_not_tendsto {f : ℕ → ℝ} {p : ℝ}
    (h : ¬ Tendsto f atTop (𝓝 p)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ |f n - p| := by
  classical
  by_contra hbad
  push Not at hbad
  apply h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hbad ε hε
  refine ⟨N, ?_⟩
  intro n hn
  rw [Real.dist_eq]
  simpa only [not_le] using hN n hn

/-- A recurrent deviation can be sampled along a strictly increasing,
cofinal sequence of positive cutoffs. -/
theorem exists_strictlyIncreasing_bad_cutoffs
    {f : ℕ → ℝ} {p ε : ℝ}
    (hbad : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ |f n - p|) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto m atTop atTop ∧
      (∀ n : ℕ, 1 ≤ m n) ∧
      ∀ n : ℕ, ε ≤ |f (m n) - p| := by
  classical
  let m : ℕ → ℕ := Nat.rec (Classical.choose (hbad 1))
    (fun _ prev => Classical.choose (hbad (prev + 1)))
  have hm0 : m 0 = Classical.choose (hbad 1) := rfl
  have hmsucc (n : ℕ) :
      m (n + 1) = Classical.choose (hbad (m n + 1)) := rfl
  have hzero : 1 ≤ m 0 ∧ ε ≤ |f (m 0) - p| := by
    rw [hm0]
    exact Classical.choose_spec (hbad 1)
  have hsucc (n : ℕ) :
      m n + 1 ≤ m (n + 1) ∧ ε ≤ |f (m (n + 1)) - p| := by
    rw [hmsucc]
    exact Classical.choose_spec (hbad (m n + 1))
  have hprop : ∀ n : ℕ, 1 ≤ m n ∧ ε ≤ |f (m n) - p| := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      obtain ⟨hm, hfreq⟩ := hsucc n
      exact ⟨le_trans (Nat.succ_le_succ (Nat.zero_le (m n))) hm, hfreq⟩
  have hstep : ∀ n : ℕ, m n < m (n + 1) := by
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_self (m n)) (hsucc n).1
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hstep
  have hcof : ∀ n : ℕ, n ≤ m n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact le_trans (Nat.succ_le_succ ih) (hsucc n).1
  have hcofinal : Tendsto m atTop atTop :=
    tendsto_atTop_mono hcof tendsto_id
  exact ⟨m, hmono, hcofinal, fun n => (hprop n).1, fun n => (hprop n).2⟩

/-- On a fixed finite block alphabet, the empirical aligned frequency vectors
have a coordinatewise convergent subsequence. -/
theorem exists_aligned_block_limit_subsequence {b k : ℕ}
    (x : ℕ → Fin b) (m : ℕ → ℕ)
    (hmpos : ∀ n : ℕ, 1 ≤ m n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ π : (Fin k → Fin b) → ℝ,
        (∀ w, 0 ≤ π w) ∧
        (∑ w, π w = 1) ∧
        ∀ w : Fin k → Fin b,
          Tendsto
            (fun n : ℕ =>
              (stepBlockCount x (List.ofFn w) k 0 (m (φ n)) : ℝ) /
                m (φ n))
            atTop (𝓝 (π w)) := by
  classical
  let f : ℕ → (Fin k → Fin b) → ℝ :=
    fun n w =>
      (stepBlockCount x (List.ofFn w) k 0 (m n) : ℝ) / m n
  have hf (n : ℕ) : f n ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex (Fin k →
    Fin b) := by
    constructor
    · intro w
      dsimp [f]
      positivity
    · change
        (∑ w : Fin k → Fin b,
          (stepBlockCount x (List.ofFn w) k 0 (m n) : ℝ) / (m n : ℝ)) = 1
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hcounts :
          (∑ w : Fin k → Fin b,
            (stepBlockCount x (List.ofFn w) k 0 (m n) : ℝ)) = (m n : ℝ) := by
        have h := sampledWindowSum_eq_counts x k 0 k (m n) (fun _ => (1 : ℝ))
        simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
        exact h.symm
      rw [hcounts]
      have hmR : (m n : ℝ) ≠ 0 := by
        exact_mod_cast
          (Nat.ne_of_gt
            (lt_of_lt_of_le (by decide : 0 < 1) (hmpos n)))
      simp [hmR]
  obtain ⟨π, hπ, φ, hφ, hlim⟩ :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex (Fin k →
      Fin b)).tendsto_subseq hf
  refine ⟨φ, hφ, π, hπ.1, hπ.2, ?_⟩
  intro w
  exact hlim.apply_nhds w

/-- A nonnormal stream has a nonuniform limiting probability law for aligned
blocks along a strictly increasing cofinal sequence of positive cutoffs. -/
theorem exists_nonuniform_aligned_limit_of_not_normal {b : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : ¬ IsNormal x) :
    ∃ k : ℕ, 0 < k ∧
      ∃ u : Fin k → Fin b, ∃ ε : ℝ, 0 < ε ∧
        ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto m atTop atTop ∧
          (∀ n : ℕ, 1 ≤ m n) ∧
          ∃ π : (Fin k → Fin b) → ℝ,
            (∀ v, 0 ≤ π v) ∧
            (∑ v, π v = 1) ∧
            (∀ v : Fin k → Fin b,
              Tendsto
                (fun n : ℕ =>
                  (stepBlockCount x (List.ofFn v) k 0 (m n) : ℝ) / m n)
                atTop (𝓝 (π v))) ∧
            ε ≤ |π u - ((b : ℝ) ^ k)⁻¹| := by
  have hb0 : 0 < b :=
    lt_of_lt_of_le (by decide : 0 < 2) hb
  have hex : ∃ k : ℕ, 0 < k ∧
      ∃ w : Fin k → Fin b,
        ¬ Tendsto
          (fun n : ℕ =>
            (stepBlockCount x (List.ofFn w) k 0 n : ℝ) / n)
          atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
    by_contra h
    push Not at h
    exact hx ((isNormal_iff_alignedBlockFrequency_tendsto hb0 x).2 h)
  obtain ⟨k, hk, u, hnot⟩ := hex
  obtain ⟨ε, hε, hdev⟩ := exists_deviation_of_not_tendsto hnot
  obtain ⟨m, hmstrict, hmcof, hmpos, hmdev⟩ :=
    exists_strictlyIncreasing_bad_cutoffs hdev
  obtain ⟨φ, hφ, π, hπnonneg, hπsum, hlim⟩ :=
    haveI : NeZero b := ⟨hb0.ne'⟩
    exists_aligned_block_limit_subsequence x m hmpos
  let mSub : ℕ → ℕ := fun n => m (φ n)
  have hmSubStrict : StrictMono mSub := hmstrict.comp hφ
  have hmSubCof : Tendsto mSub atTop atTop := by
    exact hmcof.comp hφ.tendsto_atTop
  have hmSubPos : ∀ n : ℕ, 1 ≤ mSub n := fun n => hmpos (φ n)
  have hlimSub (v : Fin k → Fin b) :
      Tendsto
        (fun n : ℕ =>
          (stepBlockCount x (List.ofFn v) k 0 (mSub n) : ℝ) / mSub n)
        atTop (𝓝 (π v)) := by
    simpa [mSub] using hlim v
  let p : ℝ := ((b : ℝ) ^ k)⁻¹
  let F : ℕ → ℝ := fun n =>
    (stepBlockCount x (List.ofFn u) k 0 (mSub n) : ℝ) / mSub n
  have hlimF : Tendsto F atTop (𝓝 (π u)) := by
    simpa [F] using hlimSub u
  have hdevF (n : ℕ) : ε ≤ |F n - p| := by
    dsimp [F, p, mSub]
    exact hmdev (φ n)
  have hpiGap : ε ≤ |π u - p| := by
    by_contra h
    have hgap : |π u - p| < ε := lt_of_not_ge h
    let δ : ℝ := (ε - |π u - p|) / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      exact div_pos (sub_pos.mpr hgap) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlimF δ hδ
    have hclose : |F N - π u| < δ := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq] at hdist
      exact hdist
    have hdecomp : F N - p = (F N - π u) + (π u - p) := by ring
    have htriangle : |F N - p| ≤ |F N - π u| + |π u - p| := by
      rw [hdecomp]
      exact abs_add_le _ _
    have hlt : |F N - p| < ε := by
      calc
        |F N - p| ≤ |F N - π u| + |π u - p| := htriangle
        _ < δ + |π u - p| := by linarith
        _ < ε := by
          dsimp [δ]
          linarith
    exact (not_lt_of_ge (hdevF N)) hlt
  refine ⟨k, hk, u, ε, hε, mSub, hmSubStrict, hmSubCof, hmSubPos,
    π, hπnonneg, hπsum, hlimSub, ?_⟩
  simpa [p] using hpiGap

end Agafonov.Becher
