/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedSharedSlope
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedInteriorBracket
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Ray Tube -/

public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace C181Broader

/-- Genuine floor/ceiling multiples of the original positive grade r.
Once n is large enough, both indices exceed any fixed tail threshold and
rounding costs less than one more η in the two normalized grade ratios. -/
private theorem eq50_weighted_ray_tube_rounding {r : ℕ} (hr : 0 < r)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 2) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ a b : ℕ, N + 1 ≤ a ∧ N + 1 ≤ b ∧
      (r : ℝ) * (a : ℝ) ≤ (1-η) * (n : ℝ) ∧ (1 + η) * (n : ℝ) ≤ (r : ℝ) * (b : ℝ) ∧
      1-2 * η ≤ (r : ℝ) * (a : ℝ) / (n : ℝ) ∧ (r : ℝ) * (b : ℝ) / (n : ℝ) ≤ 1 + 2 * η := by
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  obtain ⟨M, hM⟩ := exists_nat_gt (max ((r : ℝ) / η) (2 * (r : ℝ) * ((N + 1 : ℕ) : ℝ)))
  filter_upwards [eventually_ge_atTop M] with n hn
  have ht : max ((r : ℝ) / η) (2 * (r : ℝ) * ((N + 1 : ℕ) : ℝ)) < (n : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr hn)
  have npos : 0 < (n : ℝ) := (div_pos rp hη).trans ((le_max_left _ _).trans_lt ht)
  have hrn : (r : ℝ) < η * (n : ℝ) := by
    simpa only [mul_comm (n : ℝ) η] using
      (div_lt_iff₀ hη).1 ((le_max_left _ _).trans_lt ht)
  have big : 2 * (r : ℝ) * ((N + 1 : ℕ) : ℝ) < (n : ℝ) := (le_max_right _ _).trans_lt ht
  let x : ℝ := (1-η) * (n : ℝ) / (r : ℝ)
  let y : ℝ := (1 + η) * (n : ℝ) / (r : ℝ)
  let a := Nat.floor x
  let b := Nat.ceil y
  have hhalf : (1 / 2 : ℝ) ≤ 1-η := by linarith only [hη₂]
  have xN : ((N + 1 : ℕ) : ℝ) ≤ x := by
    apply (le_div_iff₀ rp).2
    nlinarith only [big, mul_le_mul_of_nonneg_right hhalf npos.le]
  have xy : x ≤ y := by
    apply div_le_div_of_nonneg_right _ rp.le
    nlinarith only [mul_nonneg hη.le npos.le]
  have hx : 0 ≤ x := (Nat.cast_nonneg (N + 1)).trans xN
  have hy : 0 ≤ y := hx.trans xy
  have haN : N + 1 ≤ a := Nat.le_floor xN
  have hbN : N + 1 ≤ b := Nat.cast_le.mp (xN.trans (xy.trans (Nat.le_ceil y)))
  have hal : (r : ℝ) * (a : ℝ) ≤ (1-η) * (n : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ rp).1 (Nat.floor_le hx)
  have hbl : (1 + η) * (n : ℝ) ≤ (r : ℝ) * (b : ℝ) := by
    rw [mul_comm (r : ℝ) (b : ℝ)]
    exact (div_le_iff₀ rp).1 (Nat.le_ceil y)
  have hau : (1-η) * (n : ℝ) < ((a : ℝ) + 1) * (r : ℝ) :=
    (div_lt_iff₀ rp).1 (Nat.lt_floor_add_one x)
  have hbu : (b : ℝ) * (r : ℝ) < (1 + η) * (n : ℝ) + (r : ℝ) := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hy) rp
    change (b : ℝ) * (r : ℝ) < (y + 1) * (r : ℝ) at h
    rw [add_mul, one_mul, show y * (r : ℝ) = (1 + η) * (n : ℝ) from div_mul_cancel₀ _ rp.ne'] at h
    exact h
  refine ⟨Nat.cast_pos.mp npos, a, b, haN, hbN, hal, hbl, ?_, ?_⟩
  · apply (le_div_iff₀ npos).2
    nlinarith only [hau, hrn]
  · apply (div_le_iff₀ npos).2
    nlinarith only [hbu, hrn]

private theorem eq50_weighted_ray_scaled_close {α v A C η τ : ℝ}
    (hα : 0 < α) (hα₂ : α ≤ 2) (hαd : |α - 1| ≤ 2 * η) (hA : |A| ≤ C)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hv : dist v A < τ) :
    dist (α * v) A < 2 * η * C + 2 * τ := by
  rw [Real.dist_eq] at hv ⊢
  have hd : |α-1| * |A| ≤ 2 * η * C :=
    (mul_le_mul_of_nonneg_right hαd (abs_nonneg A)).trans
      (mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hη))
  have hτ₂ := mul_le_mul_of_nonneg_right hα₂ hτ
  calc
    |α * v-A| = |α * (v-A) + (α-1) * A| := by rw [show α * v-A = α * (v-A) + (α-1) * A by ring]
    _ ≤ |α * (v-A)| + |(α-1) * A| := abs_add_le _ _
    _ = α * |v-A| + |α-1| * |A| := by simp only [abs_mul, abs_of_pos hα]
    _ < α * τ + 2 * η * C := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv hα) hd
    _ ≤ 2 * η * C + 2 * τ := by linarith only [hτ₂]

/-- The original weighted Laurent value of any eventually legal grade sequence
whose slope tends into the open rational-ray tube is eventually within the
same explicit error of the actual rational-ray Fekete value. -/
theorem eq50_fixed_cell_weighted_eventually_in_rational_ray_tube {d r : ℕ}
    {F : Set (Fin d → ℝ)} (cF : Convex ℝ F)
    (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hr : 0 < r) (g : LaurentModes d) {η ρ τ : ℝ}
    (hη : 0 < η) (hη₂ : η ≤ 1 / 2) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hball : Metric.ball (eq50FixedCellWeightedRaySlope r g) ρ ⊆ F)
    {p : Fin d → ℝ} (hp : dist p (eq50FixedCellWeightedRaySlope r g) < η * ρ) :
    ∃ A : ℝ, A ∈ Icc (-(w * s) / 2) 0 ∧
      Tendsto (eq50FixedCellWeightedRayValue F I w s r g) atTop (𝓝 A) ∧
      ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => eq50FixedCellWeightedRaySlope n (k n)) atTop (𝓝 p) →
        ∀ᶠ n : ℕ in atTop,
          dist (eq50FixedCellWeightedPrintedT F I w s n (k n) / (n : ℝ)) A < 2 * η * (w * s / 2)
            + 2 * τ := by
  let q := eq50FixedCellWeightedRaySlope r g
  let v := eq50FixedCellWeightedRayValue F I w s r g
  obtain ⟨A, hA, hv, _⟩ := eq50_fixed_cell_weighted_rational_ray_limit cF I hw hs hr g
    (hball (Metric.mem_ball_self hρ))
  have hA0 : A ≤ 0 := hA.2
  have hA1 : -(w * s) / 2 ≤ A := hA.1
  have hAbs : |A| ≤ w * s / 2 := by
    rw [abs_of_nonpos hA0]
    linarith only [hA1]
  have hV : Tendsto v atTop (𝓝 A) := hv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hV τ hτ
  refine ⟨A, hA, hV, ?_⟩
  intro k hk hc
  have close := Metric.tendsto_nhds.mp hc (η * ρ-dist p q) (sub_pos.mpr hp)
  filter_upwards [eq50_weighted_ray_tube_rounding hr hη hη₂ N, hk, close] with n hn hkn hnp
  obtain ⟨hnp', a, b, ha, hb, hal, hbl, har, hbr⟩ := hn
  have hxa : dist (eq50FixedCellWeightedRaySlope n (k n)) q < η * ρ :=
    (dist_triangle _ p q).trans_lt (by linarith only [hnp])
  have apos : 0 < a := (Nat.succ_pos N).trans_le ha
  have bpos : 0 < b := (Nat.succ_pos N).trans_le hb
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp'
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  obtain ⟨_, _, _, _, lo, hi⟩ :=
    eq50_fixed_cell_weighted_interior_ray_bracket cF I hw hs hr hnp' apos bpos
      g (k n) hkn hη hρ hball hxa hal hbl
  change (((r * b : ℕ) : ℝ) / (n : ℝ)) * v b ≤ _ at lo
  change _ ≤ (((r * a : ℕ) : ℝ) / (n : ℝ)) * v a at hi
  rw [Nat.cast_mul] at lo hi
  have au : (r : ℝ) * (a : ℝ) / (n : ℝ) ≤ 1-η := (div_le_iff₀ np).2 hal
  have bl : 1 + η ≤ (r : ℝ) * (b : ℝ) / (n : ℝ) := (le_div_iff₀ np).2 hbl
  have ad : |(r : ℝ) * (a : ℝ) / (n : ℝ)-1| ≤ 2 * η :=
    abs_le.mpr ⟨by linarith only [har], by linarith only [au, hη]⟩
  have bd : |(r : ℝ) * (b : ℝ) / (n : ℝ)-1| ≤ 2 * η :=
    abs_le.mpr ⟨by linarith only [bl, hη], by linarith only [hbr]⟩
  have eA := eq50_weighted_ray_scaled_close
    (div_pos (mul_pos rp (Nat.cast_pos.mpr apos)) np)
    (au.trans (by linarith only [hη])) ad hAbs hη.le hτ.le (hN a ((Nat.le_succ N).trans ha))
  have eB := eq50_weighted_ray_scaled_close
    (div_pos (mul_pos rp (Nat.cast_pos.mpr bpos)) np)
    (hbr.trans (by linarith only [hη₂])) bd hAbs hη.le hτ.le (hN b ((Nat.le_succ N).trans hb))
  rw [Real.dist_eq, abs_lt] at eA eB ⊢
  exact ⟨eB.1.trans_le (sub_le_sub_right lo A), (sub_le_sub_right hi A).trans_lt eA.2⟩

end C181Broader
