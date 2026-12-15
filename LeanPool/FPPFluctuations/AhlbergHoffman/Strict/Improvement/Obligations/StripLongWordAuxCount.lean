/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.StripLongWordAux
public import Mathlib.Data.Int.Interval

/-! Counting the visits of a long strip in a walk. -/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Improvement.StripLongWordAux

open Finset

/-- Integer points in a real interval, allowing arbitrary translations. -/
def interval (a r : ℝ) : Finset ℤ := Icc ⌊a - r⌋ ⌊a + r⌋

theorem mem_interval {a r : ℝ} {z : ℤ} (hz : |(z : ℝ) - a| ≤ r) : z ∈ interval a r := by
  rw [interval, mem_Icc]
  have h := abs_le.mp hz
  constructor
  · exact Int.cast_le.mp ((Int.floor_le _).trans (by linarith only [h.1]))
  · exact Int.le_floor.mpr (by linarith only [h.2])

theorem card_interval (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((interval a r).card : ℝ) ≤ 2 * r + 2 := by
  have hle : ⌊a - r⌋ ≤ ⌊a + r⌋ + 1 := by
    have := Int.floor_mono (show a - r ≤ a + r by linarith only [hr])
    omega
  have hc := Int.card_Icc_of_le _ _ hle
  have hc' : ((interval a r).card : ℝ) = (⌊a + r⌋ : ℝ) + 1 - (⌊a - r⌋ : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  have h1 := Int.floor_le (a + r)
  have h2 := Int.lt_floor_add_one (a - r)
  linarith only [h1, h2]

/-- Lattice vertices in the coordinate square centered at `a` with radius `r`. -/
def square (a : Plane) (r : ℝ) : Finset (ℤ × ℤ) := interval (a 0) r ×ˢ interval (a 1) r

theorem mem_square {a : Plane} {r : ℝ} {z : ℤ × ℤ}
    (h : ∀ i : Fin 2, |toPlane z i - a i| ≤ r) : z ∈ square a r := by
  exact mem_product.mpr ⟨mem_interval (h 0), mem_interval (h 1)⟩

theorem card_square (a : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ((square a r).card : ℝ) ≤ (2 * r + 2) ^ 2 := by
  rw [square, card_product, Nat.cast_mul, pow_two]
  exact mul_le_mul (card_interval _ hr) (card_interval _ hr) (by positivity) (by positivity)

/-- Cover a narrow parallelogram by short squares. The threshold absorbs lattice rounding. -/
theorem count_strip (v w z : Plane) (K s n : ℝ)
    (hK : 1 ≤ K) (hv : ‖v‖ ≤ K) (hw : ‖w‖ ≤ K)
    (hs : 0 < s) (hs1 : s ≤ 1) (hn : 1 ≤ s * n)
    (R : ℤ × ℤ → Prop)
    (hR : ∀ a, R a → ∃ t u : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |u| ≤ s ∧
      toPlane a = z + (n * t) • v + (n * u) • w) :
    ∃ V : Finset (ℤ × ℤ), (∀ a, a ∈ V ↔ R a) ∧
      (V.card : ℝ) ≤ 3 * (4 * K + 2) ^ 2 * (s * n ^ 2 + n) := by
  classical
  have hn0 : 0 < n := by nlinarith only [hn, hs]
  let M : ℕ := ⌈1 / s⌉₊ + 1
  let A := (Finset.range M).biUnion fun k => square (z + (n * ((k : ℝ) * s)) • v) (2 * K * s * n)
  have hrad : 0 ≤ 2 * K * s * n := by positivity
  have hcover : ∀ a, R a → a ∈ A := by
    intro a ha
    obtain ⟨t, u, ht0, ht1, hu, heq⟩ := hR a ha
    let k : ℕ := ⌊t / s⌋₊
    have hk0 : (k : ℝ) ≤ t / s := Nat.floor_le (div_nonneg ht0 hs.le)
    have hk1 : t / s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkM : k < M := by
      have h : (k : ℝ) ≤ (⌈1 / s⌉₊ : ℝ) :=
        hk0.trans ((div_le_div_of_nonneg_right ht1 hs.le).trans (Nat.le_ceil _))
      have : k ≤ ⌈1 / s⌉₊ := by exact_mod_cast h
      exact Nat.lt_succ_of_le this
    have htk : |t - (k : ℝ) * s| ≤ s := by
      have h0 := (le_div_iff₀ hs).mp hk0
      have h1 := (div_lt_iff₀ hs).mp hk1
      rw [abs_of_nonneg (by linarith only [h0])]
      nlinarith only [h1]
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_range.mpr hkM, mem_square fun i => ?_⟩
    have hvi : |v i| ≤ K :=
      (show |v i| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i).trans hv
    have hwi : |w i| ≤ K :=
      (show |w i| ≤ ‖w‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i).trans hw
    have hcalc : toPlane a i - (z + (n * ((k : ℝ) * s)) • v) i =
        n * (t - (k : ℝ) * s) * v i + n * u * w i := by
      rw [heq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcalc]
    calc
      _ ≤ |n * (t - (k : ℝ) * s) * v i| + |n * u * w i| := abs_add_le _ _
      _ = n * |t - (k : ℝ) * s| * |v i| + n * |u| * |w i| := by
        simp only [abs_mul, abs_of_pos hn0]
      _ ≤ n * s * K + n * s * K := by gcongr
      _ = _ := by ring
  refine ⟨A.filter R, fun a => ?_, ?_⟩
  · simp only [Finset.mem_filter]
    exact ⟨And.right, fun ha => ⟨hcover a ha, ha⟩⟩
  · have hM : (M : ℝ) ≤ 3 / s := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ 1 / s by positivity)
      dsimp only [M]
      push_cast
      have hs' : s ≤ 1 := hs1
      apply (le_div_iff₀ hs).mpr
      have hh' : (⌈1 / s⌉₊ : ℝ) * s < 1 + s := by
        have := (mul_lt_mul_of_pos_right hh hs)
        field_simp at this
        nlinarith only [this]
      nlinarith only [hh', hs']
    have hsz : 2 * (2 * K * s * n) + 2 ≤ (4 * K + 2) * (s * n) := by
      nlinarith only [hn]
    have hsquare : (2 * (2 * K * s * n) + 2) ^ 2 ≤ ((4 * K + 2) * (s * n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsz 2
    have hcard : (A.card : ℝ) ≤ (M : ℝ) * (2 * (2 * K * s * n) + 2) ^ 2 := by
      calc
        _ ≤ ∑ k ∈ Finset.range M, ((square (z + (n * ((k : ℝ) * s)) • v) (2 * K * s * n)).card : ℝ)
          := by
          exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.range M, (2 * (2 * K * s * n) + 2) ^ 2 := by
          exact Finset.sum_le_sum fun k _ => card_square _ hrad
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      ((A.filter R).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_filter_le A R
      _ ≤ (M : ℝ) * (2 * (2 * K * s * n) + 2) ^ 2 := hcard
      _ ≤ (3 / s) * ((4 * K + 2) * (s * n)) ^ 2 := by gcongr
      _ = 3 * (4 * K + 2) ^ 2 * (s * n ^ 2) := by field_simp
      _ ≤ _ := by gcongr; linarith only [hn0]

end AhlbergHoffman.Strict.Improvement.StripLongWordAux
