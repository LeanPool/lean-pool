/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Multi.Lattice

/-!
# Limit in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter C185Square C185Screen
open scoped Topology
namespace C185Multi
theorem aligned_reference_vanishes (q : ℕ) (hq : 21 ≤ q) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ} (H : C185Physical.LinearTail μ c r)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 ≤ s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => C185Poisson.tv (fullMass N μ (s N)) (C185Fine.runK
      (mass (lattice N q hq) μ (s N)) (cascade μ (s N) (lattice N q hq)))) atTop (𝓝 0) := by
  let K := 4 * (Fintype.card (Fin 5 ↪ Fin 20) : ℝ) * c^5
  have top : Tendsto (fun N : ℕ => (N:ℝ)^2 * err c (s N)) atTop (𝓝 0) := by
    have t := ((hB.pow 2).mul hs).mul_const K
    simp only [mul_zero,zero_mul] at t
    apply t.congr' (Eventually.of_forall fun N => ?_)
    dsimp [K,err]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact Eventually.of_forall fun N => div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  · filter_upwards [hp,hs.eventually_lt_const zero_lt_one,
    hs.eventually_lt_const H.radius] with N hn h1 hr
    have e := lattice_reverse N q hq H H hn h1.le hr.le
    have zero : C185Poisson.tv (window μ (s N)) (window μ (s N))=0 := by simp [C185Poisson.tv]
    rw [zero,mul_zero,add_zero] at e
    have hW : width N ≤ N := by unfold width; omega
    have n : width N / q * width N ≤ N^2 := by
      simpa only [pow_two] using Nat.mul_le_mul ((Nat.div_le_self ..).trans hW) hW
    apply e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) ?_)
    have hc := H.slope
    unfold err; positivity
end C185Multi
