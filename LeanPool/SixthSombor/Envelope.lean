/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Slopes

/-!
For integer arguments we only need one supporting line at the cut size.
If the last integer step is positive, that step gives its slope. If the
step is nonpositive, one of the smaller split graphs already does better.
-/

@[expose] public section

noncomputable section
namespace SixthSombor
open Finset

theorem exists_best {n : ℕ} (hn : 3 ≤ n) : ∃ b, Best n b := by
  obtain ⟨b, hb, h⟩ := exists_max_image (Ico 1 n) (candidate n)
    ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact ⟨b, (mem_Ico.mp hb).1, (mem_Ico.mp hb).2,
    fun j hj hj' => h j (mem_Ico.mpr ⟨hj, hj'⟩)⟩

theorem best_pos {n b : ℕ} (hn : 3 ≤ n) (hb : Best n b) : 0 < candidate n b := by
  apply lt_of_lt_of_le _ (hb.2.2 1 (by omega) (by omega))
  have hd : (1 : ℝ) < (n : ℝ) - 1 := by
    have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq := Q_strict zero_le_one hd le_rfl
  have he : Q ((n : ℝ) - 1) ((n : ℝ) - 1) = 0 := by simp [Q, F]
  rw [he] at hq
  simpa only [candidate, g, Nat.cast_one, one_mul] using mul_pos (zero_lt_one.trans hd) hq

private theorem supporting_line {D : ℝ} {k c : ℕ} (h₀ : 0 < k) (hk : (k : ℝ) ≤ D)
    (hc : (c : ℝ) ≤ D) (hs : g D ((k : ℝ) - 1) < g D k) :
    g D c ≤ g D k + (g D k - g D ((k : ℝ) - 1)) * ((c : ℝ) - k) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast h₀
  rcases lt_trichotomy c k with hck | hck | hck
  · have t : (c : ℝ) + 1 ≤ k := by exact_mod_cast hck
    rcases (show (c : ℝ) ≤ k - 1 by linarith).eq_or_lt with he | hl
    · rw [he]
      linarith
    have hu := slopes (by positivity) hl (sub_lt_self _ zero_lt_one) hk hs
    linarith
  · rw [hck]
    simp
  · have t : (k : ℝ) < c := by exact_mod_cast hck
    rcases le_or_gt (g D c) (g D k) with hn | hu
    · exact hn.trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr t.le)))
    have hr := slopes (sub_nonneg.mpr h) (sub_lt_self _ zero_lt_one) t hc hu
    linarith

private theorem low_step {n k b c : ℕ} (hn : 3 ≤ n) (hb : Best n b)
    (hk : 0 < k) (hkn : k < n) (hc : c < n)
    (hs : g ((n : ℝ) - 1) k ≤ g ((n : ℝ) - 1) ((k : ℝ) - 1)) :
    ((n : ℝ) - k) * g ((n : ℝ) - 1) c < candidate n b := by
  let D := (n : ℝ) - 1
  have h₀ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have prev : ∀ i : ℕ, i < k → ((n : ℝ) - k) * g D i < candidate n b := by
    intro i hi
    have hi' : (i : ℝ) < k := by exact_mod_cast hi
    by_cases h : 0 < g D i
    · have hpos : 1 ≤ i := by
        by_contra! hneg
        rw [show i = 0 by omega] at h
        simp [g] at h
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (sub_lt_sub_left hi' (n : ℝ)) h)
        (hb.2.2 i hpos (by omega))
    · have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt h))
        (best_pos hn hb)
  by_cases hck : c < k
  · exact prev c hck
  have hg : g D c ≤ g D k := by
    by_contra! hu
    have hl : k < c := by
      have : k ≠ c := by rintro rfl; exact lt_irrefl _ hu
      omega
    have hl' : (k : ℝ) < c := by exact_mod_cast hl
    have hc' : (c : ℝ) + 1 ≤ n := by exact_mod_cast hc
    have hi := slopes (sub_nonneg.mpr h₀) (sub_lt_self _ zero_lt_one) hl'
      (show (c : ℝ) ≤ D by unfold D; linarith) hu
    have hnn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hl'.le)
    change g D _ ≤ g D _ at hs
    change (g D _ - g D _) * _ ≤ _ at hnn
    linarith
  have hu := prev (k-1) (by omega)
  rw [Nat.cast_sub hk, Nat.cast_one] at hu
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hg.trans hs) (sub_nonneg.mpr hkn'.le)) hu

/-- The expected score bound for a list of vertex balances. Equality forces
    both an optimal cut size and saturation of the cut. -/
theorem envelope {V : Type} (s : Finset V) (c : V → ℕ) {n k b : ℕ}
    (hn : 3 ≤ n) (hb : Best n b) (hsize : s.card + k = n)
    (hd : ∀ v ∈ s, c v < n) (hcut : ∑ v ∈ s, c v ≤ s.card * k) :
    (∑ v ∈ s, g ((n : ℝ) - 1) (c v)) ≤ candidate n b ∧
    ((∑ v ∈ s, g ((n : ℝ) - 1) (c v)) = candidate n b →
      Best n k ∧ (∑ v ∈ s, c v) = s.card * k) := by
  by_cases he : s = ∅
  · simp [he, (best_pos hn hb).le, (best_pos hn hb).ne]
  have hcard := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hkn : k < n := by omega
  by_cases h₀ : k = 0
  · have hz : (∑ v ∈ s, c v) = 0 := by simpa [h₀] using hcut
    have hz' := sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le (c v)) |>.mp hz
    have heq : ∑ v ∈ s, g ((n : ℝ) - 1) (c v) = 0 :=
      sum_eq_zero fun v hv => by simp [hz' v hv, g]
    simp [heq, (best_pos hn hb).le, (best_pos hn hb).ne]
  have hk : 0 < k := by omega
  let D := (n : ℝ) - 1
  have hs : (s.card : ℝ) = (n : ℝ) - k := by
    have h : (s.card : ℝ) + k = n := by exact_mod_cast hsize
    linarith
  rcases lt_or_ge (g D ((k : ℝ) - 1)) (g D k) with hstep | hstep
  · let d := g D k - g D ((k : ℝ) - 1)
    have hdp : 0 < d := sub_pos.mpr hstep
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have hu : ∑ v ∈ s, g D (c v) ≤
        candidate n k + d * ((↑(∑ v ∈ s, c v) : ℝ) - ↑(s.card * k)) := by
      calc
        _ ≤ ∑ v ∈ s, (g D k + d * ((c v : ℝ) - k)) := by
          apply sum_le_sum
          intro v hv
          have ht : (c v : ℝ) + 1 ≤ n := by exact_mod_cast hd v hv
          exact supporting_line hk (by unfold D; linarith) (by unfold D; linarith) hstep
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const]
          simp only [nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, hs, candidate, D]
    have hc : (↑(∑ v ∈ s, c v) : ℝ) ≤ ↑(s.card * k) := by exact_mod_cast hcut
    have hm := hb.2.2 k hk hkn
    have hle := mul_nonpos_of_nonneg_of_nonpos hdp.le (sub_nonpos.mpr hc)
    refine ⟨hu.trans (by linarith), fun h => ?_⟩
    change (∑ v ∈ s, g D (c v)) = _ at h
    have heq : candidate n k = candidate n b := by linarith
    refine ⟨⟨hk, hkn, fun j hj hj' => (hb.2.2 j hj hj').trans_eq heq.symm⟩, ?_⟩
    by_contra hne
    have hl : (↑(∑ v ∈ s, c v) : ℝ) < ↑(s.card * k) := by
      exact_mod_cast lt_of_le_of_ne hcut hne
    linarith [mul_neg_of_pos_of_neg hdp (sub_neg.mpr hl)]
  · have ht : (s.card : ℝ) * (∑ v ∈ s, g D (c v)) < (s.card : ℝ) * candidate n b := by
      rw [mul_sum]
      have h := sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.mpr he)
        (fun v hv => low_step hn hb hk hkn (hd v hv) hstep)
      rw [sum_const, nsmul_eq_mul, ← hs] at h
      exact h
    have hr := lt_of_mul_lt_mul_left ht (by positivity)
    exact ⟨hr.le, fun h => (hr.ne h).elim⟩
end SixthSombor
