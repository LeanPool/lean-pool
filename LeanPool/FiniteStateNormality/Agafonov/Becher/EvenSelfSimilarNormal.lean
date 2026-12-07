/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Normality
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormalAlmostSure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# A normal word fixed by even-position extraction

Becher–Carton–Heiber, *Finite-state independence*, Theorem 4.4.
Use independent fair bits on the odd parts of the positive positions.
Rather than estimating covariance across different dyadic intervals,
use the injectivity of the odd-part map within each interval of the
form [a+1, 2a+1]. Aligned word counts on such intervals have the usual
iid law. Square-time concentration and a deterministic interpolation
argument then give normality at all times.
-/

@[expose] public section



namespace Agafonov.Becher

open MeasureTheory Filter
open Topology
open scoped BigOperators ENNReal

noncomputable section

/-- The zero-based representative of the odd part of a positive position.
The positive position corresponding to n is n+1. -/
private def rootIndex (n : ℕ) : ℕ :=
  if _h : n % 2 = 1 then rootIndex (n / 2) else n
termination_by n
decreasing_by omega

/-- Removing one factor of two does not change the representative. -/
private theorem rootIndex_of_odd {n : ℕ} (hn : n % 2 = 1) :
    rootIndex n = rootIndex (n / 2) := by
  rw [rootIndex]
  simp [hn]

/-- The zero-based form of invariance under doubling. -/
private theorem rootIndex_even (n : ℕ) :
    rootIndex (2 * n + 1) = rootIndex n := by
  have hodd : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [rootIndex_of_odd hodd, hdiv]

/-- Each positive position is a power of two times its representative's
positive position. -/
private theorem rootIndex_factor (n : ℕ) :
    ∃ k : ℕ, n + 1 = 2 ^ k * (rootIndex n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n % 2 = 1
    · obtain ⟨k, hk⟩ := ih (n / 2) (by omega)
      refine ⟨k + 1, ?_⟩
      calc
        n + 1 = 2 * (n / 2 + 1) := by omega
        _ = 2 * (2 ^ k * (rootIndex (n / 2) + 1)) :=
          congrArg (fun v : ℕ => 2 * v) hk
        _ = 2 ^ (k + 1) * (rootIndex n + 1) := by
          rw [pow_succ, rootIndex_of_odd hn]
          ring
    · have he : rootIndex n = n := by
        rw [rootIndex]
        simp [hn]
      exact ⟨0, by simp [he]⟩

/-- Two distinct positive positions with the same representative are
separated by a multiplicative factor of at least two. -/
private theorem rootIndex_gap {a b : ℕ} (hab : a < b)
    (he : rootIndex a = rootIndex b) :
    2 * (a + 1) ≤ b + 1 := by
  obtain ⟨k, hk⟩ := rootIndex_factor a
  obtain ⟨l, hl⟩ := rootIndex_factor b
  rw [← he] at hl
  have hkl : k < l := by
    by_contra h
    have hp : 2 ^ l ≤ (2 : ℕ) ^ k :=
      Nat.pow_le_pow_of_le (by decide : 1 < 2) (by omega)
    have hm := Nat.mul_le_mul_right (rootIndex a + 1) hp
    omega
  have hp : 2 ^ (k + 1) ≤ (2 : ℕ) ^ l :=
    Nat.pow_le_pow_of_le (by decide : 1 < 2) (by omega)
  have hm := Nat.mul_le_mul_right (rootIndex a + 1) hp
  calc
    2 * (a + 1) = 2 ^ (k + 1) * (rootIndex a + 1) := by
      rw [hk, pow_succ]
      ring
    _ ≤ b + 1 := by
      rw [hl]
      exact hm

/-- A window of length at most a+1 starting at a has pairwise distinct
representatives. This is the dyadic-shell observation for Theorem 4.4. -/
private theorem rootIndex_injective_interval (a t : ℕ) (ht : t ≤ a + 1) :
    Function.Injective (fun i : Fin t => rootIndex (a + i.val)) := by
  intro i j hij
  apply Fin.ext
  change rootIndex (a + i.val) = rootIndex (a + j.val) at hij
  have hi := i.isLt
  have hj := j.isLt
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hg := rootIndex_gap
      (show a + i.val < a + j.val by omega) hij
    omega
  · have hg := rootIndex_gap
      (show a + j.val < a + i.val by omega) hij.symm
    omega

/-- The stream obtained by copying the independent root letters. -/
private def evenStream (z : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  z (rootIndex n)

/-- Any injective finite choice of coordinates under an iid law has the
same finite-dimensional law as the initial coordinates. -/
private theorem measure_injective_predicate
    (α : LetterDistribution 2) {t : ℕ} (e : Fin t → ℕ)
    (he : Function.Injective e) (P : (Fin t → Fin 2) → Prop) :
    α.bernoulli {z | P (fun i => z (e i))} =
      α.bernoulli {z | P (fun i => z i)} := by
  let ν : Measure (Fin 2) := α.toPMF.toMeasure
  let μ : Measure (ℕ → Fin 2) := α.bernoulli
  let : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  let : ∀ _ : ℕ, IsProbabilityMeasure ν := fun _ => inferInstance
  let : ∀ _ : Fin t, IsProbabilityMeasure ν := fun _ => inferInstance
  have hμ : μ = Measure.infinitePi (fun _ : ℕ => ν) := rfl
  have hmap (f : Fin t → ℕ) (hf : Function.Injective f) :
      μ.map (fun z i => z (f i)) =
        Measure.infinitePi (fun _ : Fin t => ν) := by
    rw [hμ]
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => ν) hf
  have hm (f : Fin t → ℕ) :
      Measurable (fun (z : ℕ → Fin 2) (i : Fin t) => z (f i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (f i))
  let S : Set (Fin t → Fin 2) := {u | P u}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  change μ ((fun (z : ℕ → Fin 2) (i : Fin t) => z (e i)) ⁻¹' S) =
    μ ((fun (z : ℕ → Fin 2) (i : Fin t) => z i) ⁻¹' S)
  rw [← Measure.map_apply (hm e) hS,
    ← Measure.map_apply (hm (fun i : Fin t => (i : ℕ))) hS,
    hmap e he, hmap (fun i : Fin t => (i : ℕ)) Fin.val_injective]

/-- Count aligned starts with block indices n+1 through 2n, inclusive.
The unused initial block gives enough room for the full finite window
in the existing iid concentration theorem. -/
private def shellCount (x : ℕ → Fin 2) (w : List (Fin 2)) (n : ℕ) : ℕ :=
  stepBlockCount (fun j => x ((n + 1) * w.length + j)) w w.length 0 n

/-- A shell count is the difference of two initial aligned counts. -/
private theorem shellCount_cast_eq (x : ℕ → Fin 2)
    (w : List (Fin 2)) (n : ℕ) :
    (shellCount x w n : ℝ) =
      (stepBlockCount x w w.length 0 (2 * n + 1) : ℝ) -
      (stepBlockCount x w w.length 0 (n + 1) : ℝ) := by
  have h :
      stepBlockCount x w w.length 0 ((n + 1) + n) =
        stepBlockCount x w w.length 0 (n + 1) + shellCount x w n := by
    simp only [shellCount, stepBlockCount, Nat.zero_add]
    rw [Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hf :
        (fun j => x (((n + 1) + i) * w.length + j)) =
          (fun j => x ((n + 1) * w.length + (i * w.length + j))) := by
      funext j
      rw [Nat.add_mul, Nat.add_assoc]
    unfold blockIndicator
    rw [hf]
  have hidx : (n + 1) + n = 2 * n + 1 := by omega
  rw [hidx] at h
  have hr :
      (stepBlockCount x w w.length 0 (2 * n + 1) : ℝ) =
        (stepBlockCount x w w.length 0 (n + 1) : ℝ) +
          (shellCount x w n : ℝ) := by exact_mod_cast h
  linarith

/-- Each additional aligned block contributes either zero or one. -/
private theorem aligned_step_bounds (x : ℕ → Fin 2)
    (w : List (Fin 2)) (n : ℕ) :
    0 ≤ (stepBlockCount x w w.length 0 (n + 1) : ℝ) -
        (stepBlockCount x w w.length 0 n : ℝ) ∧
    (stepBlockCount x w w.length 0 (n + 1) : ℝ) -
        (stepBlockCount x w w.length 0 n : ℝ) ≤ 1 := by
  have hcast :
      (stepBlockCount x w w.length 0 (n + 1) : ℝ) =
        (stepBlockCount x w w.length 0 n : ℝ) +
          (blockIndicator x w (n * w.length) : ℝ) := by
    simp only [stepBlockCount, Finset.sum_range_succ, Nat.zero_add, Nat.cast_add]
  have hlo : 0 ≤ (blockIndicator x w (n * w.length) : ℝ) := by positivity
  have hhi : (blockIndicator x w (n * w.length) : ℝ) ≤ 1 := by
    unfold blockIndicator
    split <;> norm_num
  rw [hcast]
  constructor <;> linarith

/-- A shell in the even-fixed stream has the same aligned-count deviation
probability as an ordinary iid prefix. Hence the existing Chebyshev
bound applies without an estimate of cross-shell covariance. -/
private theorem measure_shell_deviation_le (α : LetterDistribution 2)
    (w : List (Fin 2)) (hw : 0 < w.length) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    α.bernoulli {z | ε ≤ |(shellCount (evenStream z) w m : ℝ) / m -
        α.wordMass w|} ≤ ENNReal.ofReal (1 / (m : ℝ) / ε ^ 2) := by
  let t := m * w.length + (w.length - 1)
  let a := (m + 1) * w.length
  let e : Fin t → ℕ := fun i => rootIndex (a + i.val)
  have ht : t ≤ a + 1 := by
    change m * w.length + (w.length - 1) ≤ (m + 1) * w.length + 1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have he : Function.Injective e := rootIndex_injective_interval a t ht
  let P : (Fin t → Fin 2) → Prop := fun u =>
    ε ≤ |(finiteResidueCount w (List.ofFn u) 0 : ℝ) / m - α.wordMass w|
  have hleft :
      {z : ℕ → Fin 2 | ε ≤ |(shellCount (evenStream z) w m : ℝ) / m -
          α.wordMass w|} = {z | P (fun i => z (e i))} := by
    ext z
    change (ε ≤ |(stepBlockCount (fun j => evenStream z (a + j))
      w w.length 0 m : ℝ) / m - α.wordMass w|) ↔
      (ε ≤ |(finiteResidueCount w
        (prefixList (fun j => evenStream z (a + j)) t) 0 : ℝ) / m -
        α.wordMass w|)
    rw [finiteResidueCount_prefix_window
      (fun j => evenStream z (a + j)) w m 0 hw]
  have hright :
      {z : ℕ → Fin 2 | P (fun i => z i)} =
        {z | ε ≤ |(stepBlockCount z w w.length 0 m : ℝ) / m -
          α.wordMass w|} := by
    ext z
    change (ε ≤ |(finiteResidueCount w (prefixList z t) 0 : ℝ) / m -
      α.wordMass w|) ↔
      (ε ≤ |(stepBlockCount z w w.length 0 m : ℝ) / m - α.wordMass w|)
    rw [finiteResidueCount_prefix_window z w m 0 hw]
  rw [hleft, measure_injective_predicate α e he P, hright]
  exact α.measure_stepBlockCount_deviation_le w m 0 hw hm ε hε

/-- Adding the length to a difference of two prefix counts makes the
shell count monotone. This allows square-subsequence interpolation even
though the shell count itself need not be monotone. -/
private theorem shell_frequency_from_squares (u : ℕ → ℝ) (p : ℝ)
    (hu : ∀ n, 0 ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ 1)
    (h : Tendsto (fun n : ℕ =>
      (u (2 * (n + 1) ^ 2 + 1) - u ((n + 1) ^ 2 + 1)) /
        ((n + 1) ^ 2 : ℕ)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (u (2 * n + 1) - u (n + 1)) / n)
      atTop (𝓝 p) := by
  let v : ℕ → ℝ := fun n => u (2 * n + 1) - u (n + 1) + (n : ℝ)
  have hv : Monotone v := by
    apply monotone_nat_of_le_succ
    intro n
    change u (2 * n + 1) - u (n + 1) + (n : ℝ) ≤
      u (2 * (n + 1) + 1) - u (n + 1 + 1) + ((n + 1 : ℕ) : ℝ)
    have hidx : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [hidx, Nat.cast_add, Nat.cast_one]
    linarith [(hu (2 * n + 1)).1, (hu (2 * n + 1 + 1)).1, (hu (n + 1)).2]
  have hratio (n : ℕ) (hn : n ≠ 0) :
      v n / (n : ℝ) = (u (2 * n + 1) - u (n + 1)) / (n : ℝ) + 1 := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    change (u (2 * n + 1) - u (n + 1) + (n : ℝ)) / (n : ℝ) =
      (u (2 * n + 1) - u (n + 1)) / (n : ℝ) + 1
    rw [add_div, div_self hnR]
  have hs :
      Tendsto (fun n : ℕ => v ((n + 1) ^ 2) / ((n + 1) ^ 2 : ℕ))
        atTop (𝓝 (p + 1)) := by
    have he :
        (fun n : ℕ => v ((n + 1) ^ 2) / ((n + 1) ^ 2 : ℕ)) =
          (fun n : ℕ =>
            (u (2 * (n + 1) ^ 2 + 1) - u ((n + 1) ^ 2 + 1)) /
              ((n + 1) ^ 2 : ℕ) + 1) := by
      funext n
      exact hratio _ (by positivity)
    rw [he]
    exact h.add_const 1
  have hall := tendsto_div_of_square_subsequence v (p + 1) hv hs
  have hsub : Tendsto (fun n : ℕ => v n / (n : ℝ) - 1) atTop (𝓝 p) := by
    simpa only [add_sub_cancel_right] using hall.sub_const (1 : ℝ)
  refine (tendsto_congr' ?_).mp hsub
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [hratio n (by omega), add_sub_cancel_right]

/-- A count with increments in [0,1] is between zero and its length. -/
private theorem count_bounds (u : ℕ → ℝ) (hzero : u 0 = 0)
    (hu : ∀ n, 0 ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ 1)
    (n : ℕ) : 0 ≤ u n ∧ u n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    have hs := hu n
    simp only [Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]

/-- A limiting frequency on the second half of every prefix determines
the limiting frequency of the full prefix. The proof bounds the
centered discrepancy by induction on the halved length. -/
private theorem prefix_frequency_of_shell_frequency
    (u : ℕ → ℝ) (p : ℝ) (hzero : u 0 = 0)
    (hu : ∀ n, 0 ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Tendsto (fun n : ℕ => (u (2 * n + 1) - u (n + 1)) / n)
      atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 p) := by
  let D : ℕ → ℝ := fun n => u n - (n : ℝ) * p
  have hdstep (n : ℕ) : |D (n + 1) - D n| ≤ 1 := by
    change |u (n + 1) - ((n + 1 : ℕ) : ℝ) * p -
      (u n - (n : ℝ) * p)| ≤ 1
    rw [abs_le, Nat.cast_add, Nat.cast_one]
    have hs := hu n
    constructor <;> linarith [hs.1, hs.2]
  have htrivial (n : ℕ) : |D n| ≤ (n : ℝ) := by
    change |u n - (n : ℝ) * p| ≤ (n : ℝ)
    rw [abs_le]
    have hb := count_bounds u hzero hu n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpl := mul_nonneg hn hp0
    have hpu := mul_le_mul_of_nonneg_left hp1 hn
    constructor <;> linarith [hb.1, hb.2]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by
    change 0 < ε / 4
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
  let K := max (max N M) 1
  have hK : 1 ≤ K := le_max_right _ _
  have hlarge (m : ℕ) (hm : K ≤ m) : 2 ≤ δ * (m : ℝ) := by
    have hmM : M ≤ m :=
      le_trans (le_trans (le_max_right N M) (le_max_left (max N M) 1)) hm
    have hmR : (M : ℝ) ≤ m := by exact_mod_cast hmM
    have hh := (div_lt_iff₀ hδ).mp hM
    have hmul := mul_le_mul_of_nonneg_right hmR hδ.le
    linarith
  have hshell (m : ℕ) (hm : K ≤ m) :
      |D (2 * m + 1) - D (m + 1)| ≤ δ * (m : ℝ) := by
    have hmN : N ≤ m :=
      le_trans (le_trans (le_max_left N M) (le_max_left (max N M) 1)) hm
    have hmpos : 0 < m := by omega
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
    have hh := hN m hmN
    rw [Real.dist_eq] at hh
    have he :
        (u (2 * m + 1) - u (m + 1)) / (m : ℝ) - p =
          (D (2 * m + 1) - D (m + 1)) / (m : ℝ) := by
      dsimp [D]
      push_cast
      field_simp [hmR.ne']
      ring
    rw [he, abs_div, abs_of_pos hmR] at hh
    exact ((div_lt_iff₀ hmR).mp hh).le
  have hhalf (m : ℕ) (hm : K ≤ m) :
      |D (2 * m + 1) - D m| ≤ δ * (m : ℝ) + 1 := by
    calc
      _ = |(D (2 * m + 1) - D (m + 1)) + (D (m + 1) - D m)| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hshell m hm) (hdstep m))
  have hbound : ∀ n : ℕ, |D n| ≤ 2 * δ * (n : ℝ) + ((2 * K : ℕ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < 2 * K
      · have hnR : (n : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast hn.le
        have hnn : 0 ≤ 2 * δ * (n : ℝ) := by positivity
        linarith [htrivial n]
      · let m := n / 2
        have hm : K ≤ m := by
          change K ≤ n / 2
          omega
        have hmn : m < n := by
          change n / 2 < n
          omega
        have hi := ih m hmn
        have hdiff : |D n - D m| ≤ δ * (m : ℝ) + 2 := by
          have hcase : n = 2 * m ∨ n = 2 * m + 1 := by
            change n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1
            omega
          rcases hcase with he | he
          · have hrev : |D (2 * m) - D (2 * m + 1)| ≤ 1 := by
              rw [abs_sub_comm]
              exact hdstep (2 * m)
            calc
              |D n - D m| = |D (2 * m) - D m| :=
                congrArg (fun k : ℕ => |D k - D m|) he
              _ = |(D (2 * m) - D (2 * m + 1)) +
                    (D (2 * m + 1) - D m)| := by
                congr 1
                ring
              _ ≤ _ := by
                have hsum := (abs_add_le
                  (D (2 * m) - D (2 * m + 1))
                  (D (2 * m + 1) - D m)).trans (add_le_add hrev (hhalf m hm))
                linarith
          · calc
              |D n - D m| = |D (2 * m + 1) - D m| :=
                congrArg (fun k : ℕ => |D k - D m|) he
              _ ≤ _ := by linarith [hhalf m hm]
        have hD : |D n| ≤ |D m| + (δ * (m : ℝ) + 2) := by
          calc
            _ = |D m + (D n - D m)| := by
              congr 1
              ring
            _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hdiff)
        have hmnR : 2 * (m : ℝ) ≤ (n : ℝ) := by
          have hn' : 2 * m ≤ n := by
            change 2 * (n / 2) ≤ n
            omega
          exact_mod_cast hn'
        have hmul := mul_le_mul_of_nonneg_left hmnR
          (show 0 ≤ 2 * δ by positivity)
        linarith [hlarge m hm]
  have hden : 0 < ε / 2 := by linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (((2 * K : ℕ) : ℝ) / (ε / 2))
  refine ⟨max L 1, fun n hn => ?_⟩
  have hnL : L ≤ n := le_trans (le_max_left _ _) hn
  have hnR : (L : ℝ) ≤ n := by exact_mod_cast hnL
  have hnpos : 0 < (n : ℝ) := by
    have hn' : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (show 0 < n by omega)
  have hsmall : ((2 * K : ℕ) : ℝ) < ε / 2 * (n : ℝ) := by
    have hh := (div_lt_iff₀ hden).mp hL
    have hmul := mul_le_mul_of_nonneg_right hnR hden.le
    linarith
  have hb := hbound n
  change |D n| ≤ 2 * (ε / 4) * (n : ℝ) + ((2 * K : ℕ) : ℝ) at hb
  have hstrict : |D n| < ε * (n : ℝ) := by linarith
  have he : u n / (n : ℝ) - p = D n / (n : ℝ) := by
    dsimp [D]
    field_simp [hnpos.ne']
  rw [Real.dist_eq, he, abs_div, abs_of_pos hnpos]
  exact (div_lt_iff₀ hnpos).2 hstrict

/-- For each nonempty word, the aligned block frequency in the fixed
stream converges almost surely to its iid word mass. Square-time
Chebyshev and Borel–Cantelli are the existing repository results. -/
private theorem ae_aligned_frequency (α : LetterDistribution 2)
    (w : List (Fin 2)) (hw : 0 < w.length) :
    ∀ᵐ z ∂α.bernoulli,
      Tendsto (fun n : ℕ =>
        (stepBlockCount (evenStream z) w w.length 0 n : ℝ) / n)
        atTop (𝓝 (α.wordMass w)) := by
  have hsquare : ∀ᵐ z ∂α.bernoulli,
      Tendsto (fun n : ℕ => (shellCount (evenStream z) w ((n + 1) ^ 2) : ℝ) /
        ((n + 1) ^ 2 : ℕ)) atTop (𝓝 (α.wordMass w)) := by
    apply ae_tendsto_of_quadratic_tail α.bernoulli _ _ 1
    intro n ε hε
    have h := measure_shell_deviation_le α w hw ((n + 1) ^ 2)
      (by positivity) ε hε
    push_cast at h ⊢
    exact h
  filter_upwards [hsquare] with z hz
  let u : ℕ → ℝ := fun n => (stepBlockCount (evenStream z) w w.length 0 n : ℝ)
  have hu (n : ℕ) : 0 ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ 1 :=
    aligned_step_bounds (evenStream z) w n
  have hzero : u 0 = 0 := by
    change (stepBlockCount (evenStream z) w w.length 0 0 : ℝ) = 0
    simp [stepBlockCount]
  have hs : Tendsto (fun n : ℕ =>
      (u (2 * (n + 1) ^ 2 + 1) - u ((n + 1) ^ 2 + 1)) /
        ((n + 1) ^ 2 : ℕ)) atTop (𝓝 (α.wordMass w)) := by
    change Tendsto (fun n : ℕ =>
      ((stepBlockCount (evenStream z) w w.length 0 (2 * (n + 1) ^ 2 + 1) : ℝ) -
        (stepBlockCount (evenStream z) w w.length 0 ((n + 1) ^ 2 + 1) : ℝ)) /
          ((n + 1) ^ 2 : ℕ)) atTop (𝓝 (α.wordMass w))
    simpa only [shellCount_cast_eq] using hz
  exact prefix_frequency_of_shell_frequency u (α.wordMass w) hzero hu
    (α.wordMass_nonneg w) (α.wordMass_le_one w)
    (shell_frequency_from_squares u (α.wordMass w) hu hs)

/-- Becher–Carton–Heiber, Theorem 4.4: a binary Borel-normal word
fixed by extraction of its even one-based positions. In zero-based
coordinates the fixed-point equation is x(2n+1)=x(n). -/
theorem exists_normal_even_self_similar :
    ∃ x : ℕ → Fin 2, Agafonov.IsNormal x ∧
      ∀ n : ℕ, x (2 * n + 1) = x n := by
  let α := LetterDistribution.uniform 2 (by decide)
  have h : ∀ᵐ z ∂α.bernoulli, IsWeightedBlockingNormal α (evenStream z) := by
    apply ae_all_iff.mpr
    intro w
    by_cases hw : 0 < w.length
    · filter_upwards [ae_aligned_frequency α w hw] with z hz
      exact fun _ => hz
    · exact Filter.Eventually.of_forall (fun _ hpos => False.elim (hw hpos))
  obtain ⟨z, hz⟩ := h.exists
  refine ⟨evenStream z, ?_, ?_⟩
  · exact (isWeightedNormal_uniform_iff (by decide : 0 < 2) (evenStream z)).mp
      hz.isWeightedNormal
  · intro n
    change z (rootIndex (2 * n + 1)) = z (rootIndex n)
    rw [rootIndex_even]

end

end Agafonov.Becher
