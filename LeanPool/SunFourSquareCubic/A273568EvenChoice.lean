/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Mathlib.Tactic.Ring
public import LeanPool.SunFourSquareCubic.A273568EvenTable
public import LeanPool.SunFourSquareCubic.A273568Range

/-! # Even Choice -/

@[expose] public section

namespace Sun273568.Even

theorem threshold (n : ℕ) (hn : 36000000 < n) (he : ¬ Extra n) :
    cutoff (n % 3840) ≤ n := by
  unfold cutoff
  split
  next h =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    by_contra! hlt
    apply he
    exact ⟨n / 16,by omega,.inl ⟨by omega,by omega⟩⟩
  split
  next h =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    by_contra! hlt
    apply he
    exact ⟨n / 16,by omega,.inr (.inl ⟨by omega,by omega⟩)⟩
  split
  next h =>
    simp only [beq_iff_eq] at h
    by_contra! hlt
    apply he
    exact ⟨n / 16,by omega,.inr (.inr ⟨by omega,by omega⟩)⟩
  omega

theorem leg (N : ℕ) (h : allowed (N % 512) = true) :
    ∀ a b : ℕ, N ≠ 4 ^ a * (8 * b + 7) := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne] at h
  intro a b e
  rcases a with _|a
  · norm_num at e
    omega
  rcases a with _|a
  · norm_num at e
    omega
  rcases a with _|a
  · norm_num at e
    omega
  rcases a with _|a
  · norm_num at e
    omega
  have h1 : N = 256 * (4 ^ a * (8 * b + 7)) := by
    rw [e, show a + 1 + 1 + 1 + 1 = a + 4 by rfl, pow_add]
    ring
  omega

theorem choose (n : ℕ) (hn : 36000000 < n) (ho : n % 2 = 0)
    (hd : ¬64 ∣ n) (he : ¬ Extra n) (h3 : n % 3 ≠ 1) :
    ∃ m N : ℕ, m ≤ 24 ∧ m % 11 ≠ 0 ∧ N + 4 * m ^ 6 = 22 * n ∧ 256 * m ^ 6 ≤ N ∧
      N % 4 = 0 ∧ N % 3 = 2 ∧ (N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 4) ∧
      ∀ a b : ℕ, N ≠ 4 ^ a * (8 * b + 7) := by
  have t := table (n % 3840) (by omega)
  rw [check,Bool.or_eq_true] at t
  rcases t with skip|t
  · simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at skip
    omega
  rw [List.any_eq_true] at t
  obtain ⟨m,hm,okm⟩ := t
  rw [List.mem_range] at hm
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at okm
  obtain ⟨⟨⟨⟨h11,ht⟩,ha⟩,hp⟩,hq⟩ := okm
  have hh := threshold n hn he
  let N := 22 * n - 4 * m ^ 6
  have e : N + 4 * m ^ 6 = 22 * n := by unfold N; omega
  have em : N % 512 = (22 * (n % 3840) + 512 - (4 * m ^ 6) % 512) % 512 := by omega
  rw [← em] at ha
  exact ⟨m,N,by omega,h11,e,by omega,by omega,by omega,by omega,leg N ha⟩

end Sun273568.Even
