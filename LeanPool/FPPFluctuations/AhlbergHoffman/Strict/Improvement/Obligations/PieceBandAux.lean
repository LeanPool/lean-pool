/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Helpers for `pieceBand`

Elementary combinatorics of a chain of fine intervals `[ι a, ι (a+1)]` all of whose members meeting
the piece `[c, c']` are good:

* `exists_interval`, `mono_of_lt`: every index lies in some fine interval; the marks are monotone.
* `chain`: across consecutive good intervals the first coordinate is nondecreasing and the second is
controlled by `κ` times the first.
* `two_point`: for `c ≤ k ≤ k' ≤ c'` the first coordinate falls by at most `4ϱ` and the second one
moves by at most
  `4ϱ + κ (Δξ₁ + 4ϱ)`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.PieceBandAux

/-- Every `k` with `ι m ≤ k ≤ ι n`, `m < n`, lies in some interval `[ι a, ι (a+1)]` with `m ≤ a <
n`.
-/
theorem exists_interval (ι : ℕ → ℕ) (m n k : ℕ) (hmn : m < n) (h1 : ι m ≤ k) (h2 : k ≤ ι n) :
    ∃ a, m ≤ a ∧ a < n ∧ ι a ≤ k ∧ k ≤ ι (a + 1) := by
  induction n, Nat.succ_le_of_lt hmn using Nat.le_induction with
  | base => exact ⟨m, le_rfl, Nat.lt_succ_self m, h1, h2⟩
  | succ n hn ih =>
    by_cases hk : k ≤ ι n
    · obtain ⟨a, ha1, ha2, ha3, ha4⟩ := ih (by omega) hk
      exact ⟨a, ha1, by omega, ha3, ha4⟩
    · exact ⟨n, by omega, Nat.lt_succ_self n, by omega, h2⟩

/-- The marks are monotone up to the index `T`. -/
theorem mono_of_lt (ι : ℕ → ℕ) (T : ℕ) (hι : ∀ a, a < T → ι a < ι (a + 1)) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ T) : ι m ≤ ι n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact (ih (by omega)).trans (hι n (by omega)).le

/-- The two coordinates of a vector of norm at most `r`. -/
theorem coord_le {x y : Fin 2 → ℝ} {r : ℝ} (h : ‖x - y‖ ≤ r) : |x 0 - y 0| ≤ r ∧ |x 1 - y 1| ≤ r :=
  by
  refine ⟨?_, ?_⟩
  · simpa using (norm_le_pi_norm (x - y) 0).trans h
  · simpa using (norm_le_pi_norm (x - y) 1).trans h

/-- Across a run of good fine intervals meeting the piece, the first coordinate is nondecreasing and
the second one is
controlled by `κ` times the increase of the first. -/
theorem chain (ξ : ℕ → Fin 2 → ℝ) (κ : ℝ) (T : ℕ) (ι : ℕ → ℕ) (hι : ∀ a, a < T → ι a < ι (a + 1))
    (c c' : ℕ)
    (hfine : ∀ a, a < T → c ≤ ι (a + 1) → ι a ≤ c' →
      0 ≤ ξ (ι (a + 1)) 0 - ξ (ι a) 0 ∧
      |ξ (ι (a + 1)) 1 - ξ (ι a) 1| ≤ κ * (ξ (ι (a + 1)) 0 - ξ (ι a) 0))
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ T) (hc : c ≤ ι m) (hc' : ι n ≤ c') :
    0 ≤ ξ (ι n) 0 - ξ (ι m) 0 ∧ |ξ (ι n) 1 - ξ (ι m) 1| ≤ κ * (ξ (ι n) 0 - ξ (ι m) 0) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hnT : n < T := by omega
    have h1 : ι n ≤ ι (n + 1) := (hι n hnT).le
    have h2 : ι m ≤ ι (n + 1) := mono_of_lt ι T hι (by omega) hn
    obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
    obtain ⟨g1, g2⟩ := hfine n hnT (by omega) (by omega)
    refine ⟨by linarith, ?_⟩
    calc |ξ (ι (n + 1)) 1 - ξ (ι m) 1|
        ≤ |ξ (ι (n + 1)) 1 - ξ (ι n) 1| + |ξ (ι n) 1 - ξ (ι m) 1| := abs_sub_le _ _ _
      _ ≤ κ * (ξ (ι (n + 1)) 0 - ξ (ι n) 0) + κ * (ξ (ι n) 0 - ξ (ι m) 0) := add_le_add g2 ih2
      _ = κ * (ξ (ι (n + 1)) 0 - ξ (ι m) 0) := by ring

/-- For `c ≤ k ≤ k' ≤ c'` the first coordinate falls by at most `4ϱ` and the second one moves by at
most
`4ϱ + κ (Δξ₁ + 4ϱ)`. -/
theorem two_point (ξ : ℕ → Fin 2 → ℝ) (ϱ κ : ℝ) (hϱ : 0 < ϱ) (hκ0 : 0 ≤ κ) (T : ℕ) (ι : ℕ → ℕ)
    (hι : ∀ a, a < T → ι a < ι (a + 1)) (c c' : ℕ) (hcover : ι 0 ≤ c ∧ c' ≤ ι T)
    (hfine : ∀ a, a < T → c ≤ ι (a + 1) → ι a ≤ c' →
      (∀ k k', ι a ≤ k → k ≤ ι (a + 1) → ι a ≤ k' → k' ≤ ι (a + 1) → ‖ξ k - ξ k'‖ ≤ 2 * ϱ) ∧
      0 ≤ ξ (ι (a + 1)) 0 - ξ (ι a) 0 ∧
      |ξ (ι (a + 1)) 1 - ξ (ι a) 1| ≤ κ * (ξ (ι (a + 1)) 0 - ξ (ι a) 0))
    {k k' : ℕ} (hck : c ≤ k) (hkk' : k ≤ k') (hk'c' : k' ≤ c') :
    ξ k 0 - 4 * ϱ ≤ ξ k' 0 ∧ |ξ k' 1 - ξ k 1| ≤ 4 * ϱ + κ * (ξ k' 0 - ξ k 0 + 4 * ϱ) := by
  rcases eq_or_lt_of_le hkk' with rfl | hlt
  · have : 0 ≤ κ * (ξ k 0 - ξ k 0 + 4 * ϱ) := mul_nonneg hκ0 (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [sub_self, abs_zero]
    linarith
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; omega
    · exact h
  obtain ⟨a, -, haT, ha1, ha2⟩ := exists_interval ι 0 T k hT (by omega) (by omega)
  have hA := hfine a haT (by omega) (by omega)
  have hιa : ι a ≤ ι (a + 1) := (hι a haT).le
  by_cases hcase : k' ≤ ι (a + 1)
  · obtain ⟨t0, t1⟩ := coord_le (hA.1 k k' ha1 ha2 (by omega) hcase)
    obtain ⟨t0a, t0b⟩ := abs_le.mp t0
    obtain ⟨t1a, t1b⟩ := abs_le.mp t1
    have : 0 ≤ κ * (ξ k' 0 - ξ k 0 + 4 * ϱ) := mul_nonneg hκ0 (by linarith)
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · replace hcase := not_le.mp hcase
    have hlt' : a + 1 < T := by
      by_contra h
      have h' : a + 1 = T := by omega
      rw [h'] at hcase
      omega
    obtain ⟨a', ha'1, ha'2, hb1, hb2⟩ := exists_interval ι (a + 1) T k' hlt' (by omega) (by omega)
    have hB := hfine a' ha'2 (by omega) (by omega)
    have hιb : ι a' ≤ ι (a' + 1) := (hι a' ha'2).le
    obtain ⟨c0, c1⟩ := chain ξ κ T ι hι c c' (fun a ha h1 h2 => ⟨(hfine a ha h1 h2).2.1, (hfine a ha
    h1 h2).2.2⟩)
      ha'1 ha'2.le (by omega) (by omega)
    obtain ⟨t0, t1⟩ := coord_le (hA.1 k (ι (a + 1)) ha1 ha2 hιa le_rfl)
    obtain ⟨u0, u1⟩ := coord_le (hB.1 (ι a') k' le_rfl hιb hb1 hb2)
    obtain ⟨t0a, t0b⟩ := abs_le.mp t0
    obtain ⟨u0a, u0b⟩ := abs_le.mp u0
    have hX : κ * (ξ (ι a') 0 - ξ (ι (a + 1)) 0) ≤ κ * (ξ k' 0 - ξ k 0 + 4 * ϱ) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ0
    refine ⟨by linarith, ?_⟩
    have e : |ξ k' 1 - ξ k 1| ≤ |ξ k' 1 - ξ (ι a') 1| + |ξ (ι a') 1 - ξ (ι (a + 1)) 1| +
        |ξ (ι (a + 1)) 1 - ξ k 1| := by
      calc |ξ k' 1 - ξ k 1|
          ≤ |ξ k' 1 - ξ (ι (a + 1)) 1| + |ξ (ι (a + 1)) 1 - ξ k 1| := abs_sub_le _ _ _
        _ ≤ (|ξ k' 1 - ξ (ι a') 1| + |ξ (ι a') 1 - ξ (ι (a + 1)) 1|) + |ξ (ι (a + 1)) 1 - ξ k 1| :=
        by
          gcongr
          exact abs_sub_le _ _ _
    have p1 : |ξ k' 1 - ξ (ι a') 1| ≤ 2 * ϱ := by rw [abs_sub_comm]; exact u1
    have p2 : |ξ (ι (a + 1)) 1 - ξ k 1| ≤ 2 * ϱ := by rw [abs_sub_comm]; exact t1
    linarith

end AhlbergHoffman.Strict.Improvement.PieceBandAux
