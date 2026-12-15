/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveDensity
public import LeanPool.FiniteStateNormality.Agafonov.FiniteOutput
public import Mathlib.Order.Filter.ENNReal

/-!
# Proper Times
-/

@[expose] public section

open scoped ENNReal
open Filter

namespace Agafonov.Selector
variable {α : Type u} {Q : Type v} {M : Selector α Q} {x : ℕ → α}

/-- The first input-prefix length at which `k` output symbols have appeared. -/
noncomputable def outputTime (h : M.InfiniteOutput x) (k : ℕ) : ℕ := Nat.find (h k)

theorem outputTime_spec (h : M.InfiniteOutput x) (k : ℕ) :
    k ≤ (M.select M.start (prefixList x (outputTime h k))).length := Nat.find_spec (h k)

theorem outputTime_le_iff (h : M.InfiniteOutput x) (k n : ℕ) :
    outputTime h k ≤ n ↔ k ≤ (M.select M.start (prefixList x n)).length := by
  constructor
  · intro hn
    exact le_trans (outputTime_spec h k) (M.select_prefix_length_mono M.start x hn)
  · intro hn
    exact Nat.find_min' (h k) hn

theorem outputTime_exact (h : M.InfiniteOutput x) (k : ℕ) :
    (M.select M.start (prefixList x (outputTime h k))).length = k := by
  obtain ⟨m, hm, he⟩ := M.exists_prefix_output_length M.start x k (outputTime h k)
    (outputTime_spec h k)
  have hm' := (outputTime_le_iff h k m).mpr (le_of_eq he.symm)
  have ht : m = outputTime h k := le_antisymm hm hm'
  simpa only [ht] using he

theorem le_outputTime (h : M.InfiniteOutput x) (k : ℕ) : k ≤ outputTime h k := by
  have hb := M.select_length_le M.start (prefixList x (outputTime h k))
  simpa only [outputTime_exact, prefix_length] using hb

theorem outputTime_strictMono (h : M.InfiniteOutput x) : StrictMono (outputTime h) := by
  intro k l hkl
  by_contra hbad
  have ht : outputTime h l ≤ outputTime h k := by omega
  have hf := (outputTime_le_iff h l (outputTime h k)).mp ht
  rw [outputTime_exact] at hf
  omega

/-- Immediately before the `(k+1)`st selected position, exactly `k` letters were kept. -/
theorem outputTime_pred_exact (h : M.InfiniteOutput x) (k : ℕ) :
    (M.select M.start (prefixList x (outputTime h (k + 1) - 1))).length = k := by
  have ht : 1 ≤ outputTime h (k + 1) := le_trans (by omega) (le_outputTime h (k + 1))
  have hs : outputTime h (k + 1) - 1 + 1 = outputTime h (k + 1) := by omega
  have hj := M.select_prefix_length_succ_le M.start x (outputTime h (k + 1) - 1)
  rw [hs, outputTime_exact] at hj
  have hlt : (M.select M.start (prefixList x (outputTime h (k + 1) - 1))).length < k + 1 := by
    by_contra hh
    have he := (outputTime_le_iff h (k + 1) (outputTime h (k + 1) - 1)).mpr (by omega)
    omega
  omega

/-- The one-based `outputTime h (k+1)` really is a kept input position. -/
theorem keep_at_outputTime (h : M.InfiniteOutput x) (k : ℕ) :
    M.keep (M.run M.start (prefixList x (outputTime h (k + 1) - 1))) = true := by
  have ht : 1 ≤ outputTime h (k + 1) := le_trans (by omega) (le_outputTime h (k + 1))
  have hs : outputTime h (k + 1) - 1 + 1 = outputTime h (k + 1) := by omega
  have hj := M.select_prefix_length_jump M.start x (outputTime h (k + 1) - 1)
  rw [hs, outputTime_exact, outputTime_pred_exact] at hj
  cases hk : M.keep (M.run M.start (prefixList x (outputTime h (k + 1) - 1)))
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hj
    omega
  · rfl

/-- The stream output agrees with the input at the source's one-based selected positions. -/
theorem Produces.apply_eq_at_outputTime {y : ℕ → α} (hy : M.Produces x y)
    (h : M.InfiniteOutput x) (k : ℕ) : y k = x (outputTime h (k + 1) - 1) := by
  let n := outputTime h (k + 1) - 1
  have ht : 1 ≤ outputTime h (k + 1) := le_trans (by omega) (le_outputTime h (k + 1))
  have hs : n + 1 = outputTime h (k + 1) := by dsimp [n]; omega
  have he := hy (n + 1)
  rw [hs, outputTime_exact, ← hs, prefix_add, select_append, hy n] at he
  have hn : (M.select M.start (prefixList x n)).length = k := outputTime_pred_exact h k
  rw [hn] at he
  have hk : M.keep (M.run M.start (prefixList x n)) = true := keep_at_outputTime h k
  have hl : prefixList (fun i => x (n + i)) 1 = [x n] := by simp [prefixList]
  rw [hl] at he
  simp only [select, hk, ↓reduceIte] at he
  have hyk : prefixList y (k + 1) = prefixList y k ++ [y k] := by
    rw [prefix_add]
    simp [prefixList]
  rw [hyk] at he
  exact (List.cons.inj (List.append_cancel_left he)).1.symm

/-- The increasing times enumerate every pre-read keep position, with the source's offset. -/
theorem outputTime_succ_eq_iff (h : M.InfiniteOutput x) (k n : ℕ) :
    outputTime h (k + 1) = n + 1 ↔
      (M.select M.start (prefixList x n)).length = k ∧
      M.keep (M.run M.start (prefixList x n)) = true := by
  constructor
  · intro he
    have hc := outputTime_pred_exact h k
    have hk := keep_at_outputTime h k
    simpa only [he, Nat.add_sub_cancel] using And.intro hc hk
  · rintro ⟨hc, hk⟩
    have hj := M.select_prefix_length_jump M.start x n
    rw [hc, hk, ite_eq_left rfl] at hj
    have hle := (outputTime_le_iff h (k + 1) (n + 1)).mpr (le_of_eq hj.symm)
    have hgt : n < outputTime h (k + 1) := by
      by_contra hbad
      have hbad' := (outputTime_le_iff h (k + 1) n).mp (by omega)
      rw [hc] at hbad'
      omega
    omega

/-- The exact prefix semantics are equivalent to the paper's indexed subsequence equation. -/
theorem produces_iff_eq_at_outputTime (h : M.InfiniteOutput x) (y : ℕ → α) :
    M.Produces x y ↔ ∀ k, y k = x (outputTime h (k + 1) - 1) := by
  constructor
  · exact fun hy k => hy.apply_eq_at_outputTime h k
  · intro hy
    obtain ⟨z, hz⟩ := h.exists_produces
    have he : z = y := funext fun k => (hz.apply_eq_at_outputTime h k).trans (hy k).symm
    exact he ▸ hz

/-- The source's directly indexed selected stream, with Lean's zero-based output index. -/
noncomputable def selectedStream (h : M.InfiniteOutput x) (k : ℕ) : α :=
  x (outputTime h (k + 1) - 1)

theorem produces_selectedStream (h : M.InfiniteOutput x) : M.Produces x (selectedStream h) :=
  (produces_iff_eq_at_outputTime h _).mpr (fun _ => rfl)

/-- Properness is equivalent to an eventual linear bound on the first output times. -/
theorem properOutput_iff_outputTime_linear (h : M.InfiniteOutput x) :
    ProperOutput M x ↔ ∃ c : ℕ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      outputTime h k ≤ c * k := by
  constructor
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c, hc, N, fun k hk => ?_⟩
    have ht := hN (outputTime h k) (le_trans hk (le_outputTime h k))
    simpa only [outputTime_exact] using ht
  · rintro ⟨c, hc, K, hK⟩
    refine ⟨2 * c, by omega, outputTime h (K + 1), fun n hn => ?_⟩
    let k := (M.select M.start (prefixList x n)).length
    have hk : K + 1 ≤ k := (outputTime_le_iff h (K + 1) n).mp hn
    have hn' : n < outputTime h (k + 1) := by
      by_contra ht
      have hf := (outputTime_le_iff h (k + 1) n).mp (by omega)
      change k + 1 ≤ k at hf
      omega
    have hb := hK (k + 1) (by omega)
    have hk1 : 1 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left c (show k + 1 ≤ 2 * k by omega)
    change n ≤ (2 * c) * k
    calc n ≤ outputTime h (k + 1) := le_of_lt hn'
         _ ≤ c * (k + 1) := hb
         _ ≤ c * (2 * k) := hmul
         _ = (2 * c) * k := by simp [Nat.mul_left_comm, Nat.mul_assoc]

/-- Ratio of the one-based input position of output symbol `k+1` to its output index.
The extended nonnegative reals make an infinite upper limit explicit. -/
noncomputable def selectedIndexRatio (h : M.InfiniteOutput x) (k : ℕ) : ℝ≥0∞ :=
  (outputTime h (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)

/-- The source's finite upper selected-index ratio is precisely proper output. -/
theorem properOutput_iff_limsup_selectedIndexRatio (h : M.InfiniteOutput x) :
    ProperOutput M x ↔ Filter.limsup (selectedIndexRatio h) Filter.atTop < ∞ := by
  rw [properOutput_iff_outputTime_linear h]
  constructor
  · rintro ⟨c, hc, K, hK⟩
    have he : ∀ᶠ k : ℕ in Filter.atTop, selectedIndexRatio h k ≤ (c : ℝ≥0∞) := by
      apply Filter.eventually_atTop.mpr
      refine ⟨K, fun k hk => ?_⟩
      apply (ENNReal.div_le_iff (by simp) (by simp)).mpr
      exact_mod_cast hK (k + 1) (by omega)
    exact lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault) he) (by simp)
  · intro hlim
    obtain ⟨c, hc⟩ := ENNReal.exists_nat_gt (ne_of_lt hlim)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hc)
    refine ⟨c + 1, by omega, K + 1, fun k hk => ?_⟩
    have hkp : k - 1 + 1 = k := by omega
    have hd := le_of_lt (hK (k - 1) (by omega))
    dsimp [selectedIndexRatio] at hd
    rw [hkp] at hd
    have hm := (ENNReal.div_le_iff (by exact_mod_cast (show k ≠ 0 by omega))
      (by simp)).mp hd
    have hn : outputTime h k ≤ c * k := by exact_mod_cast hm
    exact le_trans hn (Nat.mul_le_mul_right k (by omega))

end Agafonov.Selector
