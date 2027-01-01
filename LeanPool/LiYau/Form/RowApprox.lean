/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelL2

/-! # Approximating kernel rows by uniformly bounded heat evolutions -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
namespace Kernel
variable [BorelSpace X] {h} {p : ℝ → X → X → ℝ} (K : h.Kernel p)

/-- Truncate a kernel row from above at a nonnegative integer cap. -/
def capped (p : ℝ → X → X → ℝ) (s : ℝ) (y : X) (n : ℕ) (z : X) :=
  min (n:ℝ) (p s y z)

/-- Apply the kernel at time t to a row at time s truncated at the specified cap. -/
def cappedHeat (μ : Measure X) (p : ℝ → X → X → ℝ) (s : ℝ) (y : X) (n : ℕ) (t : ℝ) (x : X) :=
  ∫ z, p t x z * capped p s y n z ∂μ

include K

omit [BorelSpace X] in
theorem capped_range (hs : 0 < s) (y : X) (n : ℕ) (z : X) :
    0 ≤ capped p s y n z ∧ capped p s y n z ≤ n ∧ capped p s y n z ≤ p s y z :=
  ⟨le_min (by positivity) (K.pos _ hs _ _).le,min_le_left _ _,min_le_right _ _⟩

theorem capped_mem (hs : 0 < s) (y : X) (n : ℕ) : MemLp (capped p s y n) 2 μ := by
  have c : Continuous (p s y) := (K.spatial _ hs).comp (continuous_const.prodMk continuous_id)
  apply (K.mem hs y).of_le ((continuous_const.min c).aestronglyMeasurable)
  filter_upwards with z
  have b := K.capped_range hs y n z
  change ‖capped p s y n z‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg b.1,Real.norm_eq_abs,abs_of_pos (K.pos _ hs y z)]
  exact b.2.2

theorem capped_ck (hs : 0 < s) (y : X) (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ z, p t x z * cappedHeat μ p s y n t z ∂μ) = cappedHeat μ p s y n (2*t) x := by
  have i := K.capped_mem hs y n
  unfold cappedHeat
  rw [K.pair_eq ht x (K.pair_version i ht),h.heat_symm ht.le,K.heat_row ht ht,two_mul,
    K.pair_eq (add_pos ht ht) x i.coeFn_toLp]

theorem capped_dom (hs : 0 < s) (y : X) (n : ℕ) (ht : 0 < t) (x : X) :
    0 ≤ cappedHeat μ p s y n t x ∧ cappedHeat μ p s y n t x ≤ p (t+s) x y := by
  constructor
  · exact integral_nonneg fun z => mul_nonneg (K.pos _ ht _ _).le (K.capped_range hs y n z).1
  have e : p (t+s) x y = ∫ z, p t x z * p s y z ∂μ := by
    rw [K.ck _ ht _ hs]
    simp_rw [K.symm _ hs y]
  rw [e]
  apply integral_mono ((K.mem ht x).integrable_mul (K.capped_mem hs y n))
    ((K.mem ht x).integrable_mul (K.mem hs y))
  exact fun z => mul_le_mul_of_nonneg_left (K.capped_range hs y n z).2.2 (K.pos _ ht _ _).le

theorem capped_limit (hs : 0 < s) (y : X) (ht : 0 < t) (x : X) :
    Tendsto (fun n => cappedHeat μ p s y n t x) atTop (𝓝 (p (t+s) x y)) := by
  rw [K.ck _ ht _ hs]
  simp_rw [← K.symm _ hs y]
  unfold cappedHeat
  refine tendsto_integral_of_dominated_convergence (fun z => p t x z * p s y z)
    (fun n => ((K.mem ht x).integrable_mul (K.capped_mem hs y n)).aestronglyMeasurable)
    ((K.mem ht x).integrable_mul (K.mem hs y)) ?_ ?_
  · intro n
    filter_upwards with z
    have b := K.capped_range hs y n z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (K.pos _ ht _ _).le b.1)]
    exact mul_le_mul_of_nonneg_left b.2.2 (K.pos _ ht _ _).le
  filter_upwards with z
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (p s y z))] with n hn
  rw [capped,min_eq_right hn]

end Kernel
end
end LiYau.FormData.IsDirichlet
