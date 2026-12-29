/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Result
public import LeanPool.SunFourSquareCubic.A273568Decode
public import LeanPool.SunFourSquareCubic.A273568Rows21
public import LeanPool.SunFourSquareCubic.A273568Rows27
public import LeanPool.SunFourSquareCubic.A273568Rows45

/-! # Residual -/

@[expose] public section

namespace Sun273568.Batch
open Sun273568.D

/-- Each progression advances by the full odd period. -/
theorem progression (n a h : ℕ) (hn : 100000000 < n) (ho : n % 2 = 1)
    (ha : a < 106463231) (hao : a % 2 = 1) (hr : a % 3231615 = n % 3231615)
    (hu : n < a + 6463230 * h) : ∃ k < h, n = a + 6463230 * k := by
  have h2 : Nat.ModEq 2 a n := hao.trans ho.symm
  have hp : Nat.ModEq 3231615 a n := hr
  have hmod : Nat.ModEq 6463230 a n :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 2 3231615 by decide)).mp ⟨h2,hp⟩
  obtain ⟨j,hj⟩ := hmod.dvd
  clear hmod h2 hp ho hao hr
  norm_num at hj
  exact ⟨j.toNat,by omega,by omega⟩

theorem hit_size (n k : ℕ) (hk : k ≤ 45) (hit : (through k).testBit (n % 3231615) = true)
    (hne : ¬ Eligible n) : 22 * n < 260 * k ^ 6 := by
  obtain ⟨m,h1,h2,h3,hp⟩ := through_sound n k hit
  by_contra! h
  exact hne ⟨m,h1,le_trans h2 hk,h3,hp,le_trans (Nat.mul_le_mul_left 260
    (Nat.pow_le_pow_left h2 6)) h⟩

private theorem direct_of_row (n m y z s d : ℕ)
    (he : s + y = m ^ 3 + 2 * z)
    (hs : n = 2 * s ^ 2 + y ^ 2 + z ^ 2 + 2 * d ^ 2) : Direct n := by
  refine ⟨m, y, z, d, s, ?_, ?_, ?_⟩
  · have hx : (s : ℤ) + y = (m : ℤ) ^ 3 + 2 * z := by exact_mod_cast he
    omega
  · positivity
  · exact_mod_cast hs

theorem from_start (n k : ℕ) (hn : 100000000 < n) (ho : n % 2 = 1)
    (hne : ¬ Eligible n) (hk : k ≤ 45) (hit : (through k).testBit (n % 3231615) = true)
    (start : Starts k (n % 3231615)) : Direct n := by
  obtain ⟨block, index, tested, hindex, startBound, oddStart, area, residue⟩ := start
  have hbelow : n < read index block.first + 6463230 * block.h :=
    Nat.lt_of_mul_lt_mul_left ((hit_size n k hk hit hne).trans_le area)
  obtain ⟨j, hj, equation⟩ :=
    progression n (read index block.first) block.h hn ho startBound oddStart residue hbelow
  obtain ⟨m, y, z, s, d, he, eq⟩ := verify_row block tested index j hindex hj
  exact direct_of_row n m y z s d he (equation.trans eq)

theorem residual_proved : Residual := by
  intro n hn _ ho hne
  have hr : n % 3231615 < 3231615 := Nat.mod_lt _ (by decide)
  rcases band45 _ hr (last_hit _ hr) with h27|⟨k,hk,hit,hs⟩
  · rcases band27 _ hr h27 with h21|⟨k,hk,hit,hs⟩
    · rcases band21 _ hr h21 with h14|⟨k,hk,hit,hs⟩
      · have h := hit_size n 14 (by decide) h14 hne
        norm_num at h
        omega
      · exact from_start n k hn ho hne (by omega) hit hs
    · exact from_start n k hn ho hne (by omega) hit hs
  · exact from_start n k hn ho hne hk hit hs

theorem remaining_two (even : EvenCoverage) (graph : LocalGraph) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  conditional_result residual_proved even graph

end Sun273568.Batch
