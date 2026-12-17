/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200Schedule
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # All-depth choices of the actual block geometry and binary field -/

@[expose] public section

namespace C200.Coding
open Real Finset Filter
open scoped Topology
noncomputable section

/-- A single integer multiple of the entropy witness scale absorbs both the
carry uncertainty and the room needed for distinct finite-field addresses. -/
theorem choose_scale (k base : ℕ) (hb : 0 < base) {ri τ : ℝ} (hi : 0 < ri) (ht : 0 < τ) :
    ∃ C : ℕ,
      0 < C ∧ 1 ≤ ri * (C * base : ℕ) ∧ 8 * (k + 1 : ℕ) * Real.log 2 ≤ τ * (C * base : ℕ) :=
  by
  obtain ⟨C, hh⟩ := exists_nat_ge (max (1 / ri) (8 * (k + 1 : ℕ) * Real.log 2 / τ))
  have a := (le_max_left _ _).trans hh
  have b := (le_max_right _ _).trans hh
  rw [div_le_iff₀ hi] at a
  rw [div_le_iff₀ ht] at b
  have grow : (C : ℝ) ≤ (C * base : ℕ) := by exact_mod_cast (Nat.le_mul_of_pos_right C hb)
  refine ⟨C, ?_, ?_, ?_⟩
  · by_contra h
    have hz : C = 0 := by omega
    norm_num [hz] at a
  · nlinarith [mul_le_mul_of_nonneg_right grow hi.le]
  · nlinarith [mul_le_mul_of_nonneg_right grow ht.le]

/-- One set of eventually simultaneous budgets, computed from the actual input
depth; no discarded residue class and no silently ignored tail bits. -/
theorem eventual_budgets (k base : ℕ) (hb : 0 < base) {ri ro target τ : ℝ} (hi : 0 < ri)
    (ho : 0 < ro) (ho' : ro < 1) (ht : 0 < τ) (below : target < ri * ro) (L₀ : ℝ) (d₀ : ℕ) :
    ∃ C : ℕ,
      0 < C ∧
        ∀ᶠ d : ℕ in atTop,
          let t := bitWindow d * C
          let L := t * base
          let n := d / L
          let b := d % L
          let w := ⌊ri * L⌋₊
          let m := ⌊ro * n⌋₊
          let z := (n - m) / 2
          n * L + b = d ∧
            L₀ ≤ L ∧
              d₀ ≤ d ∧
                8 * (k + 1 : ℕ) * Real.log ((d : ℝ) + 1) ≤ τ * L ∧
                  (1 - ro) / 2 * n ≤ (z + 1 : ℕ) ∧
                    (d : ℝ) ≤ 2 * (L : ℝ) * n ∧
                      m + 2 * z ≤ n ∧
                        0 < w ∧
                          0 < m ∧
                            n ≤ 2 ^ w ∧
                              (2 ^ w : ℕ) ≤ Real.exp ((ri * Real.log 2) * L) ∧
                                target * d ≤ (w : ℝ) * m :=
  by
  obtain ⟨C, hC, room, scale⟩ := choose_scale k base hb hi ht
  let M := C * base
  have hM : 0 < M := Nat.mul_pos hC hb
  obtain ⟨up, _, nu⟩ := window_limits hM
  have rate := (information_rate hM hi.le ho.le).eventually_const_lt below
  refine ⟨C, hC, ?_⟩
  filter_upwards [up.eventually_ge_atTop L₀, nu.eventually_ge_atTop (max 2 (1 / ro)),
    eventually_ge_atTop d₀, eventually_gt_atTop (0 : ℕ), rate] with d large plenty big pos rr
  intro t L n b w m z
  have LL : L = geom M d := Nat.mul_assoc _ _ _
  have lp : 0 < L := by dsimp [L, t, bitWindow]; positivity
  have eq : n * L + b = d := by
    dsimp only [n, b]; rw [Nat.mul_comm]
    exact Nat.div_add_mod d L
  have wd := (bw_bracket d).1
  have width : 8 * (k + 1 : ℕ) * Real.log ((d : ℝ) + 1) ≤ τ * L :=
    by
    have scale' : (8 : ℝ) * (k + 1 : ℕ) * Real.log 2 ≤ τ * M := scale
    rw [LL]
    unfold geom
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left wd
        (show 0 ≤ (8 : ℝ) * (k + 1 : ℕ) by positivity),
      mul_le_mul_of_nonneg_left scale'
        (Nat.cast_nonneg (bitWindow d) : 0 ≤ (bitWindow d : ℝ))]
  have nn : (2 : ℝ) ≤ n := by
    rw [show n = d / geom M d by dsimp [n]; rw [LL]]
    exact (le_max_left ..).trans plenty
  have sn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith only [nn])
  have vs : L ≤ n * L := by simpa using Nat.mul_le_mul_right L sn
  have bd : b < L := Nat.mod_lt d lp
  have sp : (d : ℝ) ≤ 2 * (L : ℝ) * n :=
    by
    have nat : d ≤ 2 * (n * L) := by omega
    have ce : (d : ℝ) ≤ 2 * ((n : ℝ) * L) := by exact_mod_cast nat
    linarith only [ce]
  have rr' : target * d ≤ (w : ℝ) * m :=
    by
    apply (le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast pos)).mp
    simpa only [w, m, n, LL] using rr.le
  obtain ⟨f1, f2⟩ := field_room hi.le room d
  rw [← LL] at f1 f2
  have wp : 0 < w := by
    by_contra h
    have h0 : w = 0 := Nat.eq_zero_of_not_pos h
    change n ≤ 2 ^ w at f1
    rw [h0, pow_zero] at f1
    exact
      (not_lt_of_ge f1)
        (show 1 < n by exact_mod_cast (show (1 : ℝ) < n by linarith only [nn]))
  have mp : 0 < m := by
    apply Nat.le_floor
    have a : 1 / ro ≤ (n : ℝ) := by
      rw [show n = d / geom M d by dsimp [n]; rw [LL]]
      exact (le_max_right ..).trans plenty
    rw [div_le_iff₀ ho] at a; norm_num; linarith only [a]
  obtain ⟨rad, cnt⟩ := radius_budget ho.le ho'.le n
  exact ⟨eq, by simpa only [LL] using large, big, width, cnt, sp, rad, wp, mp, f1, f2, rr'⟩

end
end C200.Coding
