/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.PolynomialHaar

/-! # Packing short curves in a Haar ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsIsometricSMul X X] [ProperSpace X]

namespace PolynomialGrowth

open Kernel
theorem pack {R ε : ℝ} {n : ℕ} (f : Fin n → X)
    (a : ∀ i, dist (f i) 1 ≤ R)
    (b : ∀ i j, i ≠ j → ε + ε ≤ dist (f i) (f j)) :
    n * μ.real (ball (1:X) ε) ≤ μ.real (ball 1 (R+ε)) := by
  have s : (⋃ i, ball (f i) ε) ⊆ ball 1 (R+ε) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [mem_ball,add_comm]
    exact (dist_triangle x (f i) 1).trans_lt (add_lt_add_of_lt_of_le hi (a i))
  have p := measureReal_mono (μ:=μ) s measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype (fun i j h => ball_disjoint_ball (b i j h))
    (fun _ => measurableSet_ball)] at p
  simpa [Measure.real_def, group_ball μ] using p

theorem curve {R ε t K : ℝ} (f : ℝ → X) (p : 0 < t) (k : 0 ≤ K)
    (a : ∀ u ∈ Icc 0 t, dist (f u) 1 ≤ R)
    (b : ∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 t, dist (f u) (f v) < ε + ε → |u - v| * K ≤ 1) :
    t*K/2 * μ.real (ball (1:X) ε) ≤ μ.real (ball 1 (R+ε)) := by
  rcases k.eq_or_lt with z|z
  · rw [← z,mul_zero,zero_div,zero_mul]; exact measureReal_nonneg
  let n := ⌊t*K/2⌋₊+1
  let u := fun i : Fin n => 2*i.val/K
  have e (i : Fin n) : u i ∈ Icc 0 t := by
    have j : (i.val:ℝ) ≤ ⌊t*K/2⌋₊ := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    refine ⟨by unfold u; positivity,(div_le_iff₀ z).mpr ?_⟩
    linarith [Nat.floor_le (show 0 ≤ t*K/2 by positivity)]
  have l : t*K/2 ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one (t*K/2)).le
  refine (mul_le_mul_of_nonneg_right l measureReal_nonneg).trans
    (pack (fun i => f (u i)) (fun i => a _ (e i)) ?_)
  intro i j h
  by_contra! h'
  have w := b _ (e i) _ (e j) h'
  unfold u at w
  rw [← sub_div,abs_div,abs_of_pos z,div_mul_cancel₀ _ z.ne',abs_le] at w
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with l|l
  · have m : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast l
    linarith
  · have m : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast l
    linarith

end PolynomialGrowth
end
end LiYau.FormData.IsDirichlet
