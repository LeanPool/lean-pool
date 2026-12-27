/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Basic

/-! # Critical angle interface: sine ramp evolution

The incident sine ramps by a declared increment per
step; it crosses the critical sine in finite steps
and stays past it, the margin sign flips at the
crossing, and accumulated transmitted sine has an
exact closed form below the sharp accumulation.

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only.
Greg D. Partin's C19 foundation is credited
distinctly; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.CriticalAngleInterface

public section

theorem ramp_zero (s0 delta : Rat) : ramp s0 delta 0 = s0 :=
  rfl

theorem nat_cast_le_of_le {m n : Nat} (h : m ≤ n) :
    (m : Rat) ≤ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hcast : (((m + k : Nat)) : Rat)
      = (m : Rat) + (k : Rat) := by simp
  rw [hcast]
  have hk := nat_cast_nonneg k
  grind

theorem nat_cast_pos_of_pos {n : Nat} (h : 0 < n) :
    (0 : Rat) < n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
    simp
  rw [hcast]
  have hk := nat_cast_nonneg k
  grind

theorem ramp_succ (s0 delta : Rat) (n : Nat) :
    ramp s0 delta (n + 1) = ramp s0 delta n + delta := rfl

theorem ramp_closed (s0 delta : Rat) (n : Nat) :
    ramp s0 delta n = s0 + (n : Rat) * delta := by
  induction n with
  | zero => simp only [ramp]; grind
  | succ k ih =>
    rw [ramp_succ, ih]
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    grind

theorem ramp_step_diff (s0 delta : Rat) (n : Nat) :
    ramp s0 delta (n + 1) - ramp s0 delta n = delta := by
  rw [ramp_succ]
  grind

theorem ramp_mono_step {s0 delta : Rat} (hd : 0 < delta)
    (n : Nat) : ramp s0 delta n < ramp s0 delta (n + 1) := by
  rw [ramp_succ]
  grind

theorem ramp_crosses {s0 delta Y : Rat} (hd : 0 < delta) :
    ∃ n : Nat, Y < ramp s0 delta n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((Y - s0) / delta)
  refine ⟨n, ?_⟩
  rw [ramp_closed]
  rw [div_lt_iff_of_pos hd] at hn
  have hcast : (0:Rat) ≤ n := nat_cast_nonneg n
  grind

theorem ramp_crosses_stays {s0 delta Y : Rat}
    (hd : 0 < delta) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → Y < ramp s0 delta n := by
  obtain ⟨N, hN⟩ := ramp_crosses (s0 := s0) (Y := Y) hd
  refine ⟨N, fun n hn => ?_⟩
  rw [ramp_closed] at hN ⊢
  have hcast : (N : Rat) ≤ n := nat_cast_le_of_le hn
  have h2 := Rat.mul_le_mul_of_nonneg_right hcast
    (by grind : (0:Rat) ≤ delta)
  grind

theorem ramp_margin_sign {r H sigma s0 delta : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    (0 ≤ margin r H sigma (ramp s0 delta n)
      ↔ ramp s0 delta n ≤ critSine r H sigma)
      ∧ (margin r H sigma (ramp s0 delta n) < 0
        ↔ critSine r H sigma < ramp s0 delta n) := by
  refine ⟨margin_nonneg_iff hr hH hs, ?_⟩
  have h := feasible_iff hr hH hs (s := ramp s0 delta n)
  simp only [margin]
  constructor <;> intro hh <;> grind

theorem rampSum_zero (r H sigma s0 delta : Rat) :
    rampSum r H sigma s0 delta 0 = 0 := rfl

theorem rampSum_succ (r H sigma s0 delta : Rat) (n : Nat) :
    rampSum r H sigma s0 delta (n + 1)
      = rampSum r H sigma s0 delta n
        + transSine r H sigma (ramp s0 delta n) := rfl

theorem rampSum_closed (r H sigma s0 delta : Rat)
    (n : Nat) :
    2 * rampSum r H sigma s0 delta n
      = effRatio r H sigma
        * (2 * (n : Rat) * s0
          + delta * (n : Rat) * ((n : Rat) - 1)) := by
  induction n with
  | zero => simp only [rampSum]; grind
  | succ k ih =>
    rw [rampSum_succ, ramp_closed]
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    simp only [transSine]
    grind

theorem rampSum_soft_mul_sharp (r H sigma s0 delta : Rat)
    (n : Nat) :
    rampSum r H sigma s0 delta n
      = soft H sigma * rampSum r H 0 s0 delta n := by
  induction n with
  | zero => simp only [rampSum]; grind
  | succ k ih =>
    rw [rampSum_succ, rampSum_succ, ih]
    simp only [transSine, effRatio]
    have hsoft : soft H 0 = 1 ∨ H = 0 := by
      by_cases hH : H = 0
      · exact Or.inr hH
      · refine Or.inl ?_
        simp only [soft]
        grind
    rcases hsoft with h | h
    · rw [h]
      grind
    · simp only [soft, h]
      grind

theorem rampSum_nonneg {r H sigma s0 delta : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h0 : 0 ≤ s0) (hd : 0 ≤ delta) (n : Nat) :
    0 ≤ rampSum r H sigma s0 delta n := by
  induction n with
  | zero => simp only [rampSum]; grind
  | succ k ih =>
    rw [rampSum_succ]
    have hramp : 0 ≤ ramp s0 delta k := by
      rw [ramp_closed]
      have h1 : 0 ≤ (k : Rat) * delta :=
        Rat.mul_nonneg (nat_cast_nonneg k) hd
      grind
    have h2 := transSine_nonneg hr hH hs hramp
    grind

theorem evolution_closed_form {r H sigma s0 delta : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hd : 0 < delta) :
    (∀ n : Nat, ramp s0 delta n = s0 + (n : Rat) * delta)
      ∧ (∀ n : Nat, ramp s0 delta n < ramp s0 delta (n + 1))
      ∧ (∃ n : Nat, critSine r H sigma < ramp s0 delta n)
      ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n
          → critSine r H sigma < ramp s0 delta n)
      ∧ (∀ n : Nat, margin r H sigma (ramp s0 delta n) < 0
          ↔ critSine r H sigma < ramp s0 delta n) := by
  refine ⟨ramp_closed s0 delta, ramp_mono_step hd,
    ramp_crosses hd, ramp_crosses_stays hd,
    fun n => (ramp_margin_sign hr hH hs n).2⟩

theorem accumulation_exact {r H sigma s0 delta : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (h0 : 0 < s0) (hd : 0 ≤ delta) :
    (∀ n : Nat, 2 * rampSum r H sigma s0 delta n
      = effRatio r H sigma
        * (2 * (n : Rat) * s0
          + delta * (n : Rat) * ((n : Rat) - 1)))
      ∧ (∀ n : Nat, rampSum r H sigma s0 delta n
          = soft H sigma * rampSum r H 0 s0 delta n)
      ∧ (∀ n : Nat, 0 ≤ rampSum r H sigma s0 delta n)
      ∧ (∀ n : Nat, 0 < n
          → rampSum r H sigma s0 delta n
            < rampSum r H 0 s0 delta n)
      ∧ rampSum r H sigma s0 delta 0 = 0 := by
  refine ⟨rampSum_closed r H sigma s0 delta,
    rampSum_soft_mul_sharp r H sigma s0 delta,
    fun n => rampSum_nonneg hr hH (by grind) (by grind) hd n,
    ?_, rampSum_zero r H sigma s0 delta⟩
  intro n hn
  have hsharp : 0 < rampSum r H 0 s0 delta n := by
    have hclosed := rampSum_closed r H 0 s0 delta n
    rw [show effRatio r H 0 = r by
      simp only [effRatio, soft_zero_width hH]
      grind] at hclosed
    have hcast : (0:Rat) < n := nat_cast_pos_of_pos hn
    have hterm : 0 < 2 * (n : Rat) * s0 := by
      apply Rat.mul_pos _ h0
      apply Rat.mul_pos _ hcast
      grind
    have hterm2 : 0 ≤ delta * (n : Rat) * ((n : Rat) - 1) := by
      by_cases h1 : (1:Rat) ≤ n
      · exact Rat.mul_nonneg
          (Rat.mul_nonneg hd (by grind)) (by grind)
      · have hn1 : n = 1 := by
          have h2 : n < 2 := by
            by_cases hc : n < 2
            · exact hc
            · have hge : (2:Rat) ≤ n :=
                nat_cast_le_of_le (show 2 ≤ n by omega)
              grind
          omega
        rw [hn1]
        grind
    have hprod : 0 < r * (2 * (n : Rat) * s0
        + delta * (n : Rat) * ((n : Rat) - 1)) :=
      Rat.mul_pos hr (by grind)
    grind
  have hsoft := soft_lt_one hH hs
  have h2 := Rat.mul_lt_mul_of_pos_right hsoft hsharp
  rw [rampSum_soft_mul_sharp]
  grind
