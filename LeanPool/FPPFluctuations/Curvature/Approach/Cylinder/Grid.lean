/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! Covers by equal-width bands of whole layers and a transverse net (pl:4126, pl:4133). -/

@[expose] public section

namespace FPPCurvature

/-- Starting layer of the `i`th band, with its right end clipped to the cylinder length. -/
def cylinderBandStart (κ : ℤ) (m q i : ℕ) : ℤ := κ + (min (i * q) (m - q) : ℕ)

theorem cylinder_bandStart_bounds (κ : ℤ) {m q : ℕ} (hq : q ≤ m) (i : ℕ) :
    κ ≤ cylinderBandStart κ m q i ∧ cylinderBandStart κ m q i + q ≤ κ + m := by
  have hh := min_le_right (i * q) (m - q)
  unfold cylinderBandStart
  omega

theorem cylinder_bandLengths {m M L : ℕ} (hM : 0 < M) (hm : 2 * M ≤ m) (hL : 1 ≤ L) :
    let q := m / M
    let s := m * L
    let l := q * L
    1 ≤ q ∧ 1 ≤ l ∧ l ≤ s ∧
      (M : ℝ) ≤ (s : ℝ) / l ∧ (s : ℝ) / l ≤ 2 * M ∧ (l : ℝ) ≤ (s : ℝ) / M := by
  intro q s l
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hl : 1 ≤ l := Nat.mul_pos hq hL
  have hls : l ≤ s := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hq' : q * M ≤ m := Nat.div_mul_le_self _ _
  have hq'' : m < q * M + M := Nat.lt_div_mul_add hM
  have hMq : M ≤ q * M := Nat.le_mul_of_pos_left _ hq
  have hupper : m ≤ 2 * (q * M) := by omega
  have hLo : l * M ≤ s := by
    dsimp only [l, s]
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hq'
  have hHi : s ≤ 2 * M * l := by
    dsimp only [l, s]
    rw [← mul_assoc, mul_right_comm 2 M q]
    simpa only [mul_assoc] using Nat.mul_le_mul_right L hupper
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨hq, hl, hls, (le_div_iff₀ hlR).mpr ?_, (div_le_iff₀ hlR).mpr ?_, (le_div_iff₀ hMR).mpr ?_⟩
  · rw [mul_comm]; exact_mod_cast hLo
  · exact_mod_cast hHi
  · exact_mod_cast hLo

private theorem cylinder_divBand_bound {m M : ℕ} (hM : 0 < M) (hm : 2 * M ≤ m) :
    m < (2 * M + 1) * (m / M) := by
  have hq : 1 ≤ m / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hl := Nat.lt_div_mul_add (a := m) hM
  have hMq := Nat.le_mul_of_pos_left M hq
  rw [add_mul, one_mul, mul_assoc, mul_comm M (m / M)]
  omega

/-- The clamped grid covers all columns, including the last face. -/
theorem cylinder_band_cover {m M L : ℕ} (hM : 0 < M) (hm : 2 * M ≤ m) {κ x : ℤ}
    (hx : κ * L ≤ x) (hx' : x ≤ (κ + m) * L) (hL : 1 ≤ L) :
    ∃ i : Fin (2 * M + 1),
      let b := cylinderBandStart κ m (m / M) i.val
      b * L ≤ x ∧ x ≤ (b + (m / M : ℕ)) * L := by
  let q := m / M
  have hq : 0 < q := (Nat.le_div_iff_mul_le hM).mpr (by omega : 1 * M ≤ m)
  have hqm : q ≤ m := Nat.div_le_self _ _
  have hLZ : 0 < (L : ℤ) := by omega
  let v : ℤ := x / (L : ℤ) - κ
  have hv₀ : 0 ≤ v := sub_nonneg.mpr ((Int.le_ediv_iff_mul_le hLZ).mpr hx)
  have hv₁ : v ≤ m := by
    have hh := Int.ediv_le_ediv hLZ hx'
    rw [Int.mul_ediv_cancel _ hLZ.ne'] at hh
    dsimp only [v]
    omega
  let i := v.toNat / q
  have hiv : i * q ≤ v.toNat := Nat.div_mul_le_self _ _
  have hvi : v.toNat < (i + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hib : i < 2 * M + 1 := (Nat.div_lt_iff_lt_mul hq).mpr
    ((Int.toNat_le_toNat hv₁).trans_lt (cylinder_divBand_bound hM hm))
  have hvx₀ : (κ + v) * L ≤ x := by
    dsimp only [v]
    rw [add_sub_cancel]
    exact Int.ediv_mul_le _ hLZ.ne'
  have hvx₁ : x < (κ + v + 1) * L := by
    apply (Int.ediv_lt_iff_lt_mul hLZ).mp
    dsimp only [v]
    omega
  let b := cylinderBandStart κ m q i
  refine ⟨⟨i, hib⟩, ?_, ?_⟩
  · change b * L ≤ x
    have hb : b ≤ κ + v := by
      unfold b cylinderBandStart
      have hh := (min_le_left (i * q) (m - q)).trans hiv
      omega
    exact (mul_le_mul_of_nonneg_right hb hLZ.le).trans hvx₀
  · change x ≤ (b + q) * L
    by_cases h : i * q ≤ m - q
    · have h' : κ + v + 1 ≤ b + q := by
        dsimp only [b, cylinderBandStart]
        rw [min_eq_left h]
        rw [add_mul, one_mul] at hvi
        omega
      exact hvx₁.le.trans (mul_le_mul_of_nonneg_right h' hLZ.le)
    · have h' : b + q = κ + m := by
        dsimp only [b, cylinderBandStart]
        rw [min_eq_right (by omega)]
        omega
      exact hx'.trans_eq (congrArg (fun c : ℤ => c * L) h'.symm)

/-- An interval spanning at least two grid widths contains one grid band. -/
theorem cylinder_band_inside {m M : ℕ} (hM : 0 < M) (hm : 2 * M ≤ m) {κ a b : ℤ}
    (ha : κ ≤ a) (hb : b ≤ κ + m) (hab : (2 * (m / M) : ℕ) ≤ b - a) :
    ∃ i : Fin (2 * M + 1), a ≤ cylinderBandStart κ m (m / M) i.val ∧
      cylinderBandStart κ m (m / M) i.val + (m / M : ℕ) ≤ b := by
  let q := m / M
  have hq : 0 < q := (Nat.le_div_iff_mul_le hM).mpr (by omega : 1 * M ≤ m)
  let u := (a - κ).toNat
  let i := u / q + 1
  have hi₀ : u < i * q := Nat.lt_div_mul_add hq |>.trans_eq (by simp [i, add_mul])
  have hi₁ : i * q ≤ u + q := by
    dsimp only [i]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self u q) _
  have hi₂ : i * q + q ≤ m := by
    have hi₁' : ((i * q : ℕ) : ℤ) ≤ u + q := by exact_mod_cast hi₁
    dsimp only [u] at hi₁'
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hab' : 2 * (q : ℤ) ≤ b - a := by exact_mod_cast hab
    exact_mod_cast (show ((i * q : ℕ) : ℤ) + (q : ℤ) ≤ m by omega)
  have hi : i < 2 * M + 1 := Nat.lt_of_mul_lt_mul_right (
    (Nat.le_add_right (i * q) q).trans_lt (hi₂.trans_lt (cylinder_divBand_bound hM hm)))
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  all_goals
    dsimp only [cylinderBandStart]
    rw [min_eq_left (show i * q ≤ m - q by omega)]
    have hi₀' : (u : ℤ) < (i * q : ℕ) := by exact_mod_cast hi₀
    have hi₁' : ((i * q : ℕ) : ℤ) ≤ u + q := by exact_mod_cast hi₁
    dsimp only [u] at hi₀' hi₁'
    have hab' : 2 * (q : ℤ) ≤ b - a := by exact_mod_cast hab
    omega

/-- A grid of (2N+1) equally spaced heights covers the specified transverse window. -/
theorem cylinder_height_grid {δ y : ℝ} (hδ : 0 < δ) {N : ℕ} (hy : |y| < N * δ) :
    ∃ i : Fin (2 * N + 1), |y - ((i.val : ℝ) - N) * δ| ≤ δ := by
  let j := ⌊y / δ⌋
  have h₁ : -(N : ℝ) < y / δ := (lt_div_iff₀ hδ).mpr (by linarith only [(abs_lt.mp hy).1])
  have h₂ : y / δ < N := (div_lt_iff₀ hδ).mpr (abs_lt.mp hy).2
  have hj₁ : -(N : ℤ) ≤ j := Int.le_floor.mpr (by simpa only [Int.cast_neg, Int.cast_natCast] using
    h₁.le)
  have hj₂ : j ≤ N := by
    have hh := (Int.floor_le (y / δ)).trans h₂.le
    exact_mod_cast hh
  have hnon : 0 ≤ j + (N : ℤ) := by omega
  have hnat := Int.toNat_of_nonneg hnon
  have hK : (j + (N : ℤ)).toNat < 2 * N + 1 := by omega
  refine ⟨⟨(j + (N : ℤ)).toNat, hK⟩, ?_⟩
  have hcast : ((j + (N : ℤ)).toNat : ℝ) = (j : ℝ) + N := by exact_mod_cast hnat
  change |y - (((j + (N : ℤ)).toNat : ℝ) - N) * δ| ≤ δ
  rw [hcast, add_sub_cancel_right]
  have hfloor := (le_div_iff₀ hδ).mp (Int.floor_le (y / δ))
  have hfloor' := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (y / δ))
  change (j : ℝ) * δ ≤ y at hfloor
  change y < ((j : ℝ) + 1) * δ at hfloor'
  rw [abs_of_nonneg (sub_nonneg.mpr hfloor)]
  linarith only [hfloor']

end FPPCurvature
