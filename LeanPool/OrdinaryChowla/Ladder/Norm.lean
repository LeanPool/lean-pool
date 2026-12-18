/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Raise

/-! # Uniform harmonic estimates in the ladder -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {S : Finset ℕ} {d m j : ℕ}

/-- Split an interval at its dyadic boundaries. Every shell contributes
at most one and the leftmost integer contributes at most one. -/
theorem dyadic_harmonic (hm : 0 < m)
    (hs : ∀ n ∈ S, m ≤ n ∧ n ≤ 2 ^ j * m) :
    ∑ n ∈ S, 1 / (n : ℝ) ≤ (j : ℝ) + 1 := by
  induction j generalizing S with
  | zero =>
    have hsub : S ⊆ {m} := by
      intro n hn
      have h := hs n hn
      simp only [pow_zero, one_mul] at h
      exact Finset.mem_singleton.mpr (le_antisymm h.2 h.1)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_singleton, Nat.cast_zero, zero_add]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by exact_mod_cast hm : (1 : ℝ) ≤ m) |>.trans_eq (by norm_num)
  | succ j ih =>
    let a := 2 ^ j * m
    let T := S.filter (fun n => a < n)
    have hsub : T ⊆ Finset.Ioc a (2 * a) := by
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_Ioc.mpr ⟨h₁, ?_⟩
      simpa only [a, pow_succ', mul_assoc] using (hs n h₀).2
    have hcard : T.card ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at this
      omega
    have hpos : 0 < (a : ℝ) := by unfold a; positivity
    have hhi : ∑ n ∈ T, 1 / (n : ℝ) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ T, 1 / (a : ℝ) := Finset.sum_le_sum fun n hn =>
          one_div_le_one_div_of_le hpos (by exact_mod_cast (Finset.mem_filter.mp hn).2.le)
        _ = (T.card : ℝ) / a := by simp [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hcard)
    have hlo : ∑ n ∈ S.filter (fun n => ¬ a < n), 1 / (n : ℝ) ≤ (j : ℝ) + 1 := by
      apply ih
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_filter.mp hn
      exact ⟨(hs n h₀).1, le_of_not_gt h₁⟩
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => a < n), Nat.cast_succ]
    change (∑ n ∈ T, 1 / (n : ℝ)) + _ ≤ _
    linarith

theorem window_harmonic (hs : Window S (2 ^ j)) :
    ∑ n ∈ S, 1 / (n : ℝ) ≤ (j : ℝ) + 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h, Finset.sum_empty]
    positivity
  · exact dyadic_harmonic (hs.positive _ (S.min'_mem h))
      (fun n hn => ⟨S.min'_le n hn, hs.ratio n hn _ (S.min'_mem h)⟩)

/-- Multiples of d inherit the same multiplicative diameter after division. -/
theorem window_multiples (hs : Window S (2 ^ j)) (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1 : ℝ) else 0) / (n : ℝ) ≤ ((j : ℝ) + 1) / d := by
  let T := S.filter (fun n => d ∣ n)
  let V := T.image (fun n => n / d)
  have he (n : ℕ) (hn : n ∈ T) : d * (n / d) = n :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n => n / d) (↑T) := by
    intro n hn m hm hnm
    change n / d = m / d at hnm
    rw [← he n hn, ← he m hm, hnm]
  have hv : Window V (2 ^ j) := by
    constructor
    · intro n hn
      obtain ⟨n, hnt, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hn₀, hn₁⟩ := Finset.mem_filter.mp hnt
      exact Nat.div_pos (Nat.le_of_dvd (hs.positive n hn₀) hn₁) hd
    · intro n hn m hm
      obtain ⟨n, hnt, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨m, hmt, rfl⟩ := Finset.mem_image.mp hm
      apply le_of_mul_le_mul_left _ hd
      rw [he n hnt, mul_left_comm, he m hmt]
      exact hs.ratio _ (Finset.mem_filter.mp hnt).1 _ (Finset.mem_filter.mp hmt).1
  calc
    _ = ∑ n ∈ T, 1 / (n : ℝ) := by simp [T, Finset.sum_filter, ite_div]
    _ = (∑ n ∈ V, 1 / (n : ℝ)) / d := by
      rw [Finset.sum_div, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← div_mul_eq_div_div]
      have hn' : (n : ℝ) = (↑(n / d) : ℝ) * d := by
        exact_mod_cast (he n hn).symm.trans (mul_comm ..)
      rw [hn']
    _ ≤ _ := div_le_div_of_nonneg_right (window_harmonic hv) (Nat.cast_nonneg _)

theorem size_sq_le_five {a : Word} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ^ 2 ≤ 5 := by
  obtain ⟨S, h, hs⟩ := ha
  rw [size_eq_sum hs]
  refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1 / (n : ℝ)) ?_) ?_
  · intro n _
    rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
  · have ht := window_harmonic (j := 4) h
    norm_num at ht
    simpa only [one_div] using ht

theorem NormBound.le_ten {f a : Word} (hf : NormBound f) (ha : Supported a 256) :
    ‖ip f a‖ ≤ 10 * size a := by
  obtain ⟨S, h, hs⟩ := ha
  have he : ip f a = ∑ n ∈ S, f n * conj (a n) / (n : ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hsq : (∑ n ∈ S, ‖f n * conj (a n) / (n : ℂ)‖) ^ 2 ≤
      (∑ n ∈ S, ‖f n‖^2 / (n : ℝ)) * size a ^ 2 := by
    rw [size_eq_sum hs]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun n _ => term_nonneg _ n) ?_
    intro n _
    rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_conj, div_pow, mul_pow, div_mul_div_comm, sq (n : ℝ)]
  have hb := hsq.trans (mul_le_mul_of_nonneg_right (hf S h) (sq_nonneg _))
  nlinarith only [hb, size_nonneg a]

end Chowla.Ladder
