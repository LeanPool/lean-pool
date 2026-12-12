/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCantorCoordinates
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The centers of the lower Cantor arches

The first nonzero branch bit selects one of pairwise disjoint shrinking
horizontal intervals. A uniformly summable series of clopen indicators
defines their centers continuously, including the all-zero sequence. The
reflected Cantor coordinate lies in its selected interval.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerCantor

/-- Prefix a sequence by a specified number of zero bits. -/
def zeroPrefix : ℕ → (ℕ → Bool) → (ℕ → Bool)
  | 0, s => s
  | n + 1, s => prepend false (zeroPrefix n s)

/-- A zero prefix has the specified value at every later coordinate. -/
theorem zeroPrefix_add (n k : ℕ) (s : ℕ → Bool) : zeroPrefix n s (n + k) = s k := by
  induction n with
  | zero => simp [zeroPrefix]
  | succ n ih => simpa [zeroPrefix, prepend, Nat.succ_add] using ih

/-- Every earlier coordinate of a zero prefix vanishes. -/
theorem zeroPrefix_lt {n k : ℕ} (s : ℕ → Bool) (hk : k < n) : zeroPrefix n s k = false := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by omega)

/-- Prefixing zero bits rescales the reflected Cantor coordinate. -/
theorem coordinate_zeroPrefix (n : ℕ) (s : ℕ → Bool) :
    coordinate (zeroPrefix n s) = (1 / 3 : ℝ) ^ n * coordinate s := by
  induction n with
  | zero => simp [zeroPrefix]
  | succ n ih =>
    rw [zeroPrefix, coordinate_prepend_false, ih, pow_succ]
    ring

/-- The first true bit occurs at the specified coordinate. -/
def FirstTrue (s : ℕ → Bool) (n : ℕ) : Prop := s n = true ∧ ∀ k < n, s k = false

/-- The first true coordinate, when present, is unique. -/
theorem FirstTrue.unique {s : ℕ → Bool} {n m : ℕ} (hn : FirstTrue s n)
    (hm : FirstTrue s m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · have := hm.2 n h
    rw [hn.1] at this
    contradiction
  · exact h
  · have := hn.2 m h
    rw [hm.1] at this
    contradiction

/-- A sequence with a first true bit has its exact zero-prefix decomposition. -/
theorem FirstTrue.decomposition {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) :
    s = zeroPrefix n (prepend true (fun k ↦ s (n + 1 + k))) := by
  funext k
  by_cases hk : k < n
  · rw [zeroPrefix_lt _ hk]
    exact hn.2 k hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    rw [zeroPrefix_add]
    cases j with
    | zero => simpa [prepend] using hn.1
    | succ j => simp [prepend, Nat.add_comm, Nat.add_left_comm]

/-- Every nonzero binary sequence has a first true bit. -/
theorem exists_firstTrue {s : ℕ → Bool} (hs : s ≠ fun _ ↦ false) : ∃ n, FirstTrue s n := by
  have h : ∃ n, s n = true := by
    by_contra hn
    apply hs
    funext n
    have he : s n ≠ true := fun he ↦ hn ⟨n, he⟩
    exact Bool.eq_false_iff.mpr he
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro k hk
  exact Bool.eq_false_iff.mpr (Nat.find_min h hk)

/-- Each finite zero-prefix condition is clopen in binary sequence space. -/
theorem isClopen_zeroPrefix_condition (n : ℕ) :
    IsClopen {s : ℕ → Bool | ∀ k < n, s k = false} := by
  induction n with
  | zero => simpa using (isClopen_univ : IsClopen (univ : Set (ℕ → Bool)))
  | succ n ih =>
    have hc : IsClopen {s : ℕ → Bool | s n = false} :=
      (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply n)
    convert ih.inter hc using 1
    ext s
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact Nat.forall_lt_succ_right

/-- A specified first-true-bit condition is clopen. -/
theorem isClopen_firstTrue (n : ℕ) : IsClopen {s | FirstTrue s n} :=
  ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n)).inter
    (isClopen_zeroPrefix_condition n)

/-- The center coefficient of the nth shrinking horizontal interval. -/
def centerCoefficient (n : ℕ) : ℝ := (5 / 6) * (1 / 3) ^ n

/-- The lower-arch center, including its zero value at the exceptional sequence. -/
def center (s : ℕ → Bool) : ℝ := by
  classical
  exact ∑' n, if FirstTrue s n then centerCoefficient n else 0

/-- The actual center function is continuous, including at the all-zero sequence. -/
theorem continuous_center : Continuous center := by
  classical
  unfold center
  apply continuous_tsum (u := centerCoefficient)
  · intro n
    apply Continuous.if _ continuous_const continuous_const
    intro s hs
    rw [(isClopen_firstTrue n).frontier_eq] at hs
    exact hs.elim
  · exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 3 : ℝ)| < 1)).mul_left (5 / 6)
  · intro n s
    have hn : 0 ≤ centerCoefficient n := by unfold centerCoefficient; positivity
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hn, hn]

/-- At a sequence with a first true bit, the center is its prescribed coefficient. -/
theorem center_of_firstTrue {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) :
    center s = centerCoefficient n := by
  classical
  rw [center, tsum_eq_single n]
  · exact ite_eq_left hn
  · intro m hmn
    exact ite_eq_right fun hm ↦ hmn (hm.unique hn)

/-- The exceptional sequence has center zero. -/
theorem center_zero : center (fun _ ↦ false) = 0 := by
  simp [center, FirstTrue]

/-- The exceptional sequence has Cantor coordinate zero. -/
theorem coordinate_zero : coordinate (fun _ ↦ false) = 0 := by
  have he : prepend false (fun _ ↦ false) = (fun _ ↦ false) := by
    funext n
    cases n <;> rfl
  have hc := coordinate_prepend_false (fun _ ↦ false)
  rw [he] at hc
  linarith

/-- The first true bit locates the Cantor coordinate in one shrinking horizontal interval. -/
theorem coordinate_firstTrue_bounds {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) :
    coordinate s ∈ Icc ((2 / 3) * (1 / 3 : ℝ) ^ n) ((1 / 3 : ℝ) ^ n) := by
  have hb := coordinate_mem_unitInterval (fun k ↦ s (n + 1 + k))
  have hp : 0 < (1 / 3 : ℝ) ^ n := by positivity
  have hc := congrArg coordinate hn.decomposition
  rw [coordinate_zeroPrefix, coordinate_prepend_true] at hc
  rw [hc]
  constructor <;> nlinarith [mul_nonneg hp.le hb.1,
    mul_nonneg hp.le (sub_nonneg.mpr hb.2)]

/-- The selected center belongs to the same shrinking horizontal interval. -/
theorem center_firstTrue_bounds {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) :
    center s ∈ Icc ((2 / 3) * (1 / 3 : ℝ) ^ n) ((1 / 3 : ℝ) ^ n) := by
  rw [center_of_firstTrue hn]
  have hp : 0 < (1 / 3 : ℝ) ^ n := by positivity
  dsimp [centerCoefficient]
  constructor <;> linarith

/-- Distinct first-true indices select disjoint horizontal intervals. -/
theorem disjoint_firstTrue_intervals {n m : ℕ} (hnm : n < m) :
    Disjoint (Icc ((2 / 3) * (1 / 3 : ℝ) ^ n) ((1 / 3 : ℝ) ^ n))
      (Icc ((2 / 3) * (1 / 3 : ℝ) ^ m) ((1 / 3 : ℝ) ^ m)) := by
  apply disjoint_left.mpr
  intro x hx hn
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) ≤ 1) (show n + 1 ≤ m by omega)
  have hpos : 0 < (1 / 3 : ℝ) ^ n := by positivity
  rw [pow_succ] at hp
  linarith [hx.1, hn.2]

end TopologyByExample.MillerCantor
