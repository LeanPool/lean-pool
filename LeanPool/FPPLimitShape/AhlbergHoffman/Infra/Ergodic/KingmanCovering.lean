/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Deterministic covering estimates for subadditive sequences

These are the combinatorial steps of Steele's proof of Kingman's subadditive ergodic theorem,
stated for a fixed orbit.

* `AhlbergHoffman.le_mul_sub_of_covering`: let `a n j` (the value of the process of length `n`
  started at time `j`) be subadditive, `a (n + m) j ≤ a n j + a m (j + n)`, and nonpositive. If
  `c ≤ 0` and every time `j` which is not *bad* starts a block of some length `k ∈ [1, N]` with
  `a k j ≤ c k`, then `a n j ≤ c (n - N - #bad)`, where `#bad` counts the bad times in
  `[j, j + n)`.
* `AhlbergHoffman.le_birkhoffSum_iterate`: `g (n k) ≤ ∑_{i < n} g k ∘ T^[i k]` for a subadditive
  process with `g 0 ≤ 0`.
* `AhlbergHoffman.exists_tendsto_div_of_eventually_le`: a real criterion for the convergence of
  `a n / n`, used to pass from Steele's estimate to a limit.
-/

public section

namespace AhlbergHoffman

open Finset Filter Topology

/-- **Steele's covering estimate.** -/
theorem le_mul_sub_of_covering {a : ℕ → ℕ → ℝ} {bad : ℕ → Prop} [DecidablePred bad] {c : ℝ}
    (hc : c ≤ 0) {N : ℕ} (hsub : ∀ n m j, a (n + m) j ≤ a n j + a m (j + n))
    (hnp : ∀ n j, a n j ≤ 0) (hgood : ∀ j, ¬ bad j → ∃ k, 1 ≤ k ∧ k ≤ N ∧ a k j ≤ c * k)
    (n j : ℕ) :
    a n j ≤ c * (n - N - ∑ i ∈ range n, if bad (j + i) then (1 : ℝ) else 0) := by
  have hcnt_nonneg : ∀ n j, 0 ≤ ∑ i ∈ range n, if bad (j + i) then (1 : ℝ) else 0 :=
    fun n j ↦ sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have hcnt_add : ∀ k m j, (∑ i ∈ range (k + m), if bad (j + i) then (1 : ℝ) else 0) =
      (∑ i ∈ range k, if bad (j + i) then (1 : ℝ) else 0) +
        ∑ i ∈ range m, if bad (j + k + i) then (1 : ℝ) else 0 := fun k m j ↦ by
    rw [sum_range_add]
    simp only [add_assoc]
  induction n using Nat.strong_induction_on generalizing j
  next n ih =>
  rcases le_or_gt n N with hnN | hNn
  · have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have := hcnt_nonneg n j
    exact (hnp n j).trans (mul_nonneg_of_nonpos_of_nonpos hc (by linarith))
  by_cases hb : bad j
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
    have h2 := ih m (by omega) (j + 1)
    have h3 := hcnt_add 1 m j
    simp only [range_one, sum_singleton, add_zero, hb, ite_true] at h3
    rw [h3]
    calc a (1 + m) j ≤ a 1 j + a m (j + 1) := hsub 1 m j
      _ ≤ 0 + c * (m - N - ∑ i ∈ range m, if bad (j + 1 + i) then (1 : ℝ) else 0) :=
          add_le_add (hnp 1 j) h2
      _ = c * (((1 + m : ℕ) : ℝ) - N -
          (1 + ∑ i ∈ range m, if bad (j + 1 + i) then (1 : ℝ) else 0)) := by
          push_cast; ring
  · obtain ⟨k, hk1, hkN, hk⟩ := hgood j hb
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have h2 := ih m (by omega) (j + k)
    have h3 := hcnt_add k m j
    have h4 := hcnt_nonneg k j
    have h5 : 0 ≤ -c * ∑ i ∈ range k, if bad (j + i) then (1 : ℝ) else 0 :=
      mul_nonneg (neg_nonneg.2 hc) h4
    rw [h3]
    calc a (k + m) j ≤ a k j + a m (j + k) := hsub k m j
      _ ≤ c * k + c * (m - N - ∑ i ∈ range m, if bad (j + k + i) then (1 : ℝ) else 0) :=
          add_le_add hk h2
      _ ≤ _ := by push_cast; linarith

/-- For a subadditive process along the orbit of `x` with `g 0 x ≤ 0`, the process over `n k`
steps is at most the Birkhoff sum of `g k` under `T^[k]`. -/
theorem le_birkhoffSum_iterate {α : Type*} {T : α → α} {g : ℕ → α → ℝ} {x : α}
    (hsub : ∀ n m, g (n + m) x ≤ g n x + g m (T^[n] x)) (h0 : g 0 x ≤ 0) (k n : ℕ) :
    g (n * k) x ≤ birkhoffSum T^[k] (g k) n x := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ← Function.iterate_mul, add_mul, one_mul, mul_comm k n]
    linarith [hsub (n * k) k]

/-- Let `a n ≤ 0`, suppose `a n / n ≥ -R` infinitely often, and suppose that whenever
`a n < q n` infinitely often for a rational `q < c < 0`, eventually `a n ≤ (c + ε) n` for every
rational `ε > 0`. Then `a n / n` converges. -/
theorem exists_tendsto_div_of_eventually_le {a : ℕ → ℝ} (hnp : ∀ n, a n ≤ 0)
    (hR : ∃ R : ℝ, ∃ᶠ n in atTop, -R ≤ a n / n)
    (hkey : ∀ c ε : ℚ, (c : ℝ) < 0 → (0 : ℝ) < ε →
      (∃ q : ℚ, (q : ℝ) < c ∧ ∃ᶠ n in atTop, a n < q * n) → ∀ᶠ n in atTop, a n ≤ (c + ε) * n) :
    ∃ ℓ, Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 ℓ) := by
  have hs_np : ∀ n : ℕ, a n / n ≤ 0 := fun n ↦ div_nonpos_of_nonpos_of_nonneg (hnp n) n.cast_nonneg
  have hfreq : ∀ q : ℚ, (∃ᶠ n in atTop, a n / n < q) → ∃ᶠ n in atTop, a n < q * n := by
    intro q hf
    refine (hf.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rwa [div_lt_iff₀ hpos] at hn
  have hev : ∀ b : ℝ, (∀ᶠ n in atTop, a n ≤ b * n) → ∀ᶠ n in atTop, a n / n ≤ b := by
    intro b hb
    filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rwa [div_le_iff₀ hpos]
  obtain ⟨R, hRf⟩ := hR
  obtain ⟨c₀, hc₀⟩ := exists_rat_lt (min (-R - 1) 0)
  have hc₀R : (c₀ : ℝ) < -R - 1 := lt_of_lt_of_le hc₀ (min_le_left _ _)
  have hc₀0 : (c₀ : ℝ) < 0 := lt_of_lt_of_le hc₀ (min_le_right _ _)
  have hlow : ∀ᶠ n in atTop, (c₀ : ℝ) - 1 ≤ a n / n := by
    by_contra hcon
    rw [not_eventually] at hcon
    have hf : ∃ᶠ n in atTop, a n / n < ((c₀ - 1 : ℚ) : ℝ) :=
      hcon.mono fun n hn ↦ by push_cast; exact not_le.1 hn
    have h1 := hev _ (hkey c₀ (1 / 2) hc₀0 (by norm_num)
      ⟨c₀ - 1, by push_cast; linarith, hfreq _ hf⟩)
    obtain ⟨n, hn1, hn2⟩ := (hRf.and_eventually h1).exists
    push_cast at hn2
    linarith
  have hbelow : IsBoundedUnder (· ≥ ·) atTop fun n : ℕ ↦ a n / n :=
    isBoundedUnder_of_eventually_ge hlow
  refine ⟨liminf (fun n : ℕ ↦ a n / n) atTop,
    tendsto_order.2 ⟨fun b hb ↦ eventually_lt_of_lt_liminf hb hbelow, fun b hb ↦ ?_⟩⟩
  rcases le_or_gt b 0 with hb0 | hb0
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hq2
    obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (sub_pos.2 hc2)
    have hfq : ∃ᶠ n in atTop, a n / n < q :=
      frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop hs_np) hq1
    have h1 := hev _ (hkey c ε (by linarith) hε1 ⟨q, hc1, hfreq q hfq⟩)
    exact h1.mono fun n hn ↦ by linarith
  · exact Eventually.of_forall fun n ↦ (hs_np n).trans_lt hb0

end AhlbergHoffman
