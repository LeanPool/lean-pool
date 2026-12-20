/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleUniformL2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of the actual matrix bracket energies -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path

variable {Ω ι : Type*} [Fintype ι]

/-- Bracket density paired against one deterministic frozen row date. -/
private def frozenDensity (a : ℝ≥0 → Ω → ι → ι → ℝ) (H : ℝ≥0 → Ω → ι → ℝ) (s : ℝ≥0) (ω : Ω)
    (u : ℝ) : ℝ :=
  ∑ i, ∑ j, H s ω i * H s ω j * a u.toNNReal ω i j

/-- Integrated quadratic energy of the actual row along the actual bracket density. -/
def nativeMartingaleEnergy (a : ℝ≥0 → Ω → ι → ι → ℝ) (H : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (ω : Ω) :
    ℝ :=
  ∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ∑ j, H u.toNNReal ω i * a u.toNNReal ω i j * H u.toNNReal ω j

private def frozenGridEnergy (a : ℝ≥0 → Ω → ι → ι → ℝ) (H : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (n : ℕ)
    (ω : Ω) : ℝ :=
  let t := nativeMartingaleUniformDate T n
  ∑ k ∈ range n, ∫ u in (t k : ℝ)..(t (k + 1) : ℝ), frozenDensity a H (t k) ω u

private theorem sum_mul_cap (f : ι → ι → ℝ) (L : ℝ) (h : ∀ i j, ‖f i j‖ ≤ L) :
    ‖∑ i, ∑ j, f i j‖ ≤ (Fintype.card ι : ℝ)^2 * L := by
  calc
    _ ≤ ∑ i, ∑ j, ‖f i j‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, L := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, pow_two]; ring

private theorem frozenDensity_bound {a : ℝ≥0 → Ω → ι → ι → ℝ} {H : ℝ≥0 → Ω → ι → ℝ} {C K : ℝ}
    (hC : 0 ≤ C) (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) (cap : ∀ r ω i j, ‖a r ω i j‖ ≤ K) (s : ℝ≥0)
    (ω : Ω) (u : ℝ) : ‖frozenDensity a H s ω u‖ ≤ (Fintype.card ι : ℝ) ^ 2 * (C * C * K) := by
  apply sum_mul_cap
  intro i j
  rw [norm_mul, norm_mul]
  exact
    mul_le_mul (mul_le_mul (HC s ω i) (HC s ω j) (norm_nonneg _) hC) (cap u.toNNReal ω i j)
      (norm_nonneg _) (mul_nonneg hC hC)

private theorem product_change_bound {x y u v z C δ K : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hx : ‖y‖ ≤ C) (hu : ‖u‖ ≤ C) (hxu : ‖x - u‖ ≤ δ) (hyv : ‖y - v‖ ≤ δ) (hz : ‖z‖ ≤ K) :
    ‖x * y * z - u * v * z‖ ≤ (2 * C * K) * δ := by
  have split : x * y * z - u * v * z = ((x - u) * y + u * (y - v)) * z := by ring
  rw [split, norm_mul]
  have b : ‖(x - u) * y + u * (y - v)‖ ≤ δ * C + C * δ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact
      add_le_add (mul_le_mul hxu hx (norm_nonneg _) hδ) (mul_le_mul hu hyv (norm_nonneg _) hC)
  calc
    _ ≤ (δ * C + C * δ) * K :=
      mul_le_mul b hz (norm_nonneg _) (add_nonneg (mul_nonneg hδ hC) (mul_nonneg hC hδ))
    _ = _ := by ring

private theorem uniformDate_zero (T : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    ((nativeMartingaleUniformDate T n 0) : ℝ) = 0 := by
  rw [native_martingale_uniform_date_val T hn (Nat.zero_le n)]
  simp [nativeUniformPhysicalDate]

private theorem uniformDate_end (T : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    ((nativeMartingaleUniformDate T n n) : ℝ) = T := by
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [native_martingale_uniform_date_val T hn (le_refl n)]
  simp [nativeUniformPhysicalDate, ne]

private theorem uniformDate_lag (T : ℝ≥0) {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    ((nativeMartingaleUniformDate T n (k + 1)) : ℝ) -
        (nativeMartingaleUniformDate T n k : ℝ) =
      (T : ℝ) / (n : ℝ) := by
  rw [native_martingale_uniform_date_val T hn hk,
    native_martingale_uniform_date_val T hn hk.le, native_uniform_physical_lag, sub_zero]

variable [mΩ : MeasurableSpace Ω]

private theorem frozenCell_eq_compensator {a : ℝ≥0 → Ω → ι → ι → ℝ} (H : ℝ≥0 → Ω → ι → ℝ)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ r ω i j, ‖a r ω i j‖ ≤ K) (s t : ℝ≥0) (ω : Ω) :
    (∫ u in (s : ℝ)..(t : ℝ), frozenDensity a H s ω u) =
      ∑ i,
        ∑ j,
          H s ω i * H s ω j *
            (nativeMartingaleCompensator a i j t ω - nativeMartingaleCompensator a i j s ω) := by
  have int (i j : ι) :
    IntervalIntegrable (fun u => a u.toNNReal ω i j) volume (s : ℝ) (t : ℝ) :=
    native_intervalIntegrable_of_measurable_bound
      (native_martingale_density_section_measurable am i j ω) K
      (fun u => cap u.toNNReal ω i j) s t
  have it (i j : ι) :
    IntervalIntegrable (fun u => H s ω i * H s ω j * a u.toNNReal ω i j) volume (s : ℝ)
      (t : ℝ) :=
    (int i j).const_mul _
  have rowI (i : ι) :
    IntervalIntegrable (fun u => ∑ j, H s ω i * H s ω j * a u.toNNReal ω i j) volume (s : ℝ)
      (t : ℝ) := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ (fun j _ => (it i j).def')
  unfold frozenDensity
  rw [intervalIntegral.integral_finsetSum (fun i _ => rowI i)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => it i j)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, native_martingale_compensator_sub am K cap]

private theorem frozenCell_measurable {a : ℝ≥0 → Ω → ι → ι → ℝ} {H : ℝ≥0 → Ω → ι → ℝ}
    (Hm : ∀ r i, Measurable (fun ω => H r ω i))
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ r ω i j, ‖a r ω i j‖ ≤ K) (s t : ℝ≥0) :
    Measurable (fun ω => ∫ u in (s : ℝ)..(t : ℝ), frozenDensity a H s ω u) := by
  simp only [frozenCell_eq_compensator H am K cap]
  exact
    Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        ((Hm s i).mul (Hm s j)).mul
          ((native_martingale_compensator_measurable am i j t).sub
            (native_martingale_compensator_measurable am i j s))

private theorem frozenGridEnergy_tendsto_ae {a : ℝ≥0 → Ω → ι → ι → ℝ} {H : ℝ≥0 → Ω → ι → ℝ}
    {P : Measure Ω} (Hc : ∀ᵐ ω ∂P, Continuous (fun r => H r ω))
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K C : ℝ) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (cap : ∀ r ω i j, ‖a r ω i j‖ ≤ K) (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) (T : ℝ≥0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => frozenGridEnergy a H T (n + 1) ω) atTop
        (𝓝 (nativeMartingaleEnergy a H T ω)) := by
  filter_upwards [Hc] with ω h
  let actual (u : ℝ) := frozenDensity a H u.toNNReal ω u
  have same : nativeMartingaleEnergy a H T ω = ∫ u in (0 : ℝ)..(T : ℝ), actual u := by
    unfold nativeMartingaleEnergy
    congr 1
    funext u
    unfold actual frozenDensity
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have baseM (i : ι) : Measurable (fun u : ℝ => H u.toNNReal ω i) :=
    (((continuous_apply i).comp h).comp continuous_real_toNNReal).measurable
  have actM : Measurable actual :=
    Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        ((baseM i).mul (baseM j)).mul (native_martingale_density_section_measurable am i j ω)
  have frozeM (s : ℝ≥0) : Measurable (frozenDensity a H s ω) :=
    Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        measurable_const.mul (native_martingale_density_section_measurable am i j ω)
  let L := (Fintype.card ι : ℝ) ^ 2 * (2 * C * K)
  let B := (Fintype.card ι : ℝ) ^ 2 * (C * C * K)
  have L0 : 0 ≤ L := by positivity
  have bounds (s : ℝ≥0) (u : ℝ) : ‖frozenDensity a H s ω u‖ ≤ B :=
    frozenDensity_bound hC HC cap s ω u
  have ai (s t : ℝ) : IntervalIntegrable actual volume s t :=
    native_intervalIntegrable_of_measurable_bound actM B (fun u => bounds u.toNNReal u) s t
  have fi (s : ℝ≥0) (t : ℝ) : IntervalIntegrable (frozenDensity a H s ω) volume (s : ℝ) t :=
    native_intervalIntegrable_of_measurable_bound (frozeM s) B (bounds s) s t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let z := ε / (L * T + 1)
  have z0 : 0 < z := div_pos hε (by positivity)
  have zsmall : L * z * T < ε := by
    dsimp only [z]
    rw [show L * (ε / (L * (T : ℝ) + 1)) * (T : ℝ) = (L * T * ε) / (L * T + 1) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  let path (i : ι) (r : Icc (0 : ℝ) (T : ℝ)) := H (closedWindowNNReal r) ω i
  have pathC (i : ι) : Continuous (path i) :=
    ((continuous_apply i).comp h).comp (continuous_closedWindowNNReal T)
  have window_uc (i : ι) :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (pathC i)) z
      z0
  choose δ δ0 δb using window_uc
  have mesh0 : Tendsto (fun n : ℕ => (T : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  have fine : ∀ᶠ n : ℕ in atTop, ∀ i, (T : ℝ) / ((n + 1 : ℕ) : ℝ) < δ i :=
    Filter.eventually_all.mpr fun i => mesh0.eventually (Iio_mem_nhds (δ0 i))
  filter_upwards [fine] with n hn
  let t := nativeMartingaleUniformDate T (n + 1)
  have lag (k : ℕ) (hk : k < n + 1) :
    ((t (k + 1) : ℝ) - (t k : ℝ)) = (T : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    uniformDate_lag T (Nat.succ_pos n) hk
  have dt (k : ℕ) : ((t k : ℝ)) ≤ (t (k + 1) : ℝ) :=
    native_martingale_uniform_date_mono T (n + 1) (Nat.le_succ k)
  have bound (k : ℕ) (hk : k < n + 1) :
    ‖∫ u in (t k : ℝ)..(t (k + 1) : ℝ), frozenDensity a H (t k) ω u - actual u‖ ≤
      (L * z) * ((t (k + 1) : ℝ) - (t k : ℝ)) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (dt k))]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le (dt k)] at hu
    have last : (t (k + 1) : ℝ) ≤ T := (nativeUniformWindowTime T.coe_nonneg _ _).property.2
    let su : Icc (0 : ℝ) (T : ℝ) := ⟨u, (t k).coe_nonneg.trans hu.1.le, hu.2.trans last⟩
    let sk : Icc (0 : ℝ) (T : ℝ) := nativeUniformWindowTime T.coe_nonneg (n + 1) k
    have r (i : ι) : ‖H (t k) ω i - H u.toNNReal ω i‖ ≤ z := by
      have dd : dist sk su < δ i := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        change |u - (t k : ℝ)| < δ i
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        exact ((sub_le_sub_right hu.2 _).trans_eq (lag k hk)).trans_lt (hn i)
      have p := δb i dd
      change dist (H (t k) ω i) (H (closedWindowNNReal su) ω i) < z at p
      have eq : closedWindowNNReal su = u.toNNReal := by
        apply Subtype.ext
        exact (Real.coe_toNNReal _ su.property.1).symm
      rw [Real.dist_eq, eq] at p
      exact p.le
    dsimp only [frozenDensity, actual]
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    have b :=
      sum_mul_cap
        (fun i j =>
          H (t k) ω i * H (t k) ω j * a u.toNNReal ω i j -
            H u.toNNReal ω i * H u.toNNReal ω j * a u.toNNReal ω i j)
        ((2 * C * K) * z)
        (fun i j =>
          product_change_bound hC z0.le (HC _ _ _) (HC _ _ _) (r i) (r j) (cap _ _ _ _))
    simpa only [L, mul_assoc] using b
  have split :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (t k : ℝ)) (n := n + 1)
      (fun k _ => ai (t k) (t (k + 1)))
  have sz : (∑ k ∈ range (n + 1), ((t (k + 1) : ℝ) - (t k : ℝ))) = T := by
    rw [Finset.sum_range_sub (fun k => (t k : ℝ)), uniformDate_end T (Nat.succ_pos n),
      uniformDate_zero T (Nat.succ_pos n), sub_zero]
  have total :
    (∑ k ∈ range (n + 1), ∫ u in (t k : ℝ)..(t (k + 1) : ℝ), actual u) =
      ∫ u in (0 : ℝ)..(T : ℝ), actual u :=
    by rw [split, uniformDate_zero T (Nat.succ_pos n), uniformDate_end T (Nat.succ_pos n)]
  rw [Real.dist_eq, same, ← total]
  change
    |(∑ k ∈ range (n + 1), ∫ u in (t k : ℝ)..(t (k + 1) : ℝ), frozenDensity a H (t k) ω u) -
          (∑ k ∈ range (n + 1), ∫ u in (t k : ℝ)..(t (k + 1) : ℝ), actual u)| <
      ε
  rw [← sum_sub_distrib]
  have rb (k : ℕ) (hk : k ∈ range (n + 1)) :
    ‖(∫ u in (t k : ℝ)..(t (k + 1) : ℝ), frozenDensity a H (t k) ω u) -
          (∫ u in (t k : ℝ)..(t (k + 1) : ℝ), actual u)‖ ≤
      (L * z) * ((t (k + 1) : ℝ) - (t k : ℝ)) := by
    rw [← intervalIntegral.integral_sub (fi (t k) (t (k + 1))) (ai (t k) (t (k + 1)))]
    exact bound k (mem_range.mp hk)
  rw [← Real.norm_eq_abs]
  exact
    ((norm_sum_le _ _).trans (sum_le_sum rb)).trans_lt (by rw [← mul_sum, sz]; exact zsmall)

private theorem frozenGridEnergy_expectation_tendsto {a : ℝ≥0 → Ω → ι → ι → ℝ}
    {H : ℝ≥0 → Ω → ι → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (Hm : ∀ r i, Measurable (fun ω => H r ω i)) (Hc : ∀ᵐ ω ∂P, Continuous (fun r => H r ω))
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K C : ℝ) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (cap : ∀ r ω i j, ‖a r ω i j‖ ≤ K) (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, frozenGridEnergy a H T (n + 1) ω ∂P) atTop
      (𝓝 (∫ ω, nativeMartingaleEnergy a H T ω ∂P)) := by
  let B := (Fintype.card ι : ℝ) ^ 2 * (C * C * K)
  apply tendsto_integral_of_dominated_convergence (fun _ => B * (T : ℝ))
  · intro n
    exact
      (Finset.measurable_fun_sum _
          (fun _ _ => frozenCell_measurable Hm am K cap _ _)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall fun ω => ?_
    let t := nativeMartingaleUniformDate T (n + 1)
    have b (k : ℕ) :
      ‖∫ u in (t k : ℝ)..(t (k + 1) : ℝ), frozenDensity a H (t k) ω u‖ ≤
        B * ((t (k + 1) : ℝ) - (t k : ℝ)) := by
      have h :=
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (t k : ℝ)) (b :=
          (t (k + 1) : ℝ)) (fun u _ => frozenDensity_bound hC HC cap (t k) ω u)
      have le : (t k : ℝ) ≤ (t (k + 1) : ℝ) :=
        native_martingale_uniform_date_mono T (n + 1) (Nat.le_succ k)
      simpa only [abs_of_nonneg (sub_nonneg.mpr le), B] using h
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => b k).trans (le_of_eq ?_))
    rw [← mul_sum, Finset.sum_range_sub (fun k => (t k : ℝ)),
      uniformDate_end T (Nat.succ_pos n), uniformDate_zero T (Nat.succ_pos n), sub_zero]
  · exact frozenGridEnergy_tendsto_ae Hc am K C hK hC cap HC T

/-- The actual second moment of each uniform sum is the expectation of its
frozen bracket energy. This is the exact entrywise formula on the same sample. -/
private theorem uniform_second_moment {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → Ω → ι → ι → ℝ}
    (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i)) (C : ℝ) (hC : 0 ≤ C)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) (n : ℕ) :
    (∫ ω, (nativeMartingaleUniformSum T H M n ω) ^ 2 ∂P) =
      ∫ ω, frozenGridEnergy a H T n ω ∂P := by
  let t := nativeMartingaleUniformDate T n
  let D k (ω : Ω) := ∫ u in (t k : ℝ)..(t (k + 1) : ℝ), frozenDensity a H (t k) ω u
  have Dm (k : ℕ) : Measurable (D k) :=
    frozenCell_measurable (fun r i => ((Hm r i).mono (F.le r)).measurable) am K cap _ _
  have DI (k : ℕ) : Integrable (D k) P := by
    refine
      (integrable_const
            ((Fintype.card ι : ℝ) ^ 2 * (C * C * K) * |(t (k + 1) : ℝ) - (t k : ℝ)|)).mono'
        (Dm k).aestronglyMeasurable ?_
    exact
      Eventually.of_forall fun ω =>
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun u _ => frozenDensity_bound hC HC cap (t k) ω u)
  have e :=
    (native_martingale_density_grid_isometry hM hQ am K cap t
        (native_martingale_uniform_date_mono T n) (fun k i ω => H (t k) ω i) C hC
        (fun k i => Hm _ i) (fun k i ω => HC _ _ _) n).2
  change (∫ ω, (nativeMartingaleUniformSum T H M n ω) ^ 2 ∂P) = ∫ ω, ∑ k ∈ range n, D k ω ∂P
  rw [integral_finsetSum _ (fun k _ => DI k)]
  refine e.trans ?_
  apply sum_congr rfl
  intro k _
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simpa only [D, native_martingale_compensator_sub am K cap] using
    (frozenCell_eq_compensator H am K cap (t k) (t (k + 1)) ω).symm

/-- Uniform left sums have a unique native L² limit, and its exact second
moment is the expectation of the integrated density paired with the actual row. -/
theorem native_martingale_uniform_L2_isometry {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → Ω → ι → ι → ℝ}
    (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ) (hK : 0 ≤ K)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i))
    (Hc : ∀ᵐ ω ∂P, Continuous (fun r => H r ω)) (C : ℝ) (hC : 0 ≤ C)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) :
    let U n := nativeMartingaleUniformSum T H M (n + 1)
    ∃ hU : ∀ n, MemLp (U n) 2 P,
      ∃! v : Lp ℝ 2 P,
        Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 v) ∧
          Tendsto (fun n => ∫ ω, (U n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) ∧
            (∫ ω, (v ω) ^ 2 ∂P) = ∫ ω, nativeMartingaleEnergy a H T ω ∂P := by
  let U n := nativeMartingaleUniformSum T H M (n + 1)
  obtain ⟨hU, v, hv, unique⟩ :=
    native_martingale_uniform_L2_integral hM hQ am K cap T H Hm Hc C hC HC
  have l2sq (w : Lp ℝ 2 P) : ‖w‖ ^ 2 = ∫ ω, (w ω) ^ 2 ∂P := by
    simpa only [L2.inner_def, Real.inner_apply, pow_two] using
      (real_inner_self_eq_norm_sq w).symm
  have moment : Tendsto (fun n => ∫ ω, (U n ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (v ω) ^ 2 ∂P)) := by
    rw [← l2sq v]
    apply (hv.1.norm.pow 2).congr
    intro n
    rw [l2sq]
    exact
      integral_congr_ae ((hU n).coeFn_toLp.mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
  have energy :=
    frozenGridEnergy_expectation_tendsto (P := P)
      (fun r i => ((Hm r i).mono (F.le r)).measurable) Hc am K C hK hC cap HC T
  have target :
    Tendsto (fun n => ∫ ω, (U n ω) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, nativeMartingaleEnergy a H T ω ∂P)) :=
    energy.congr fun n => (uniform_second_moment hM hQ am K cap T H Hm C hC HC (n + 1)).symm
  refine ⟨hU, v, ⟨hv.1, hv.2, tendsto_nhds_unique moment target⟩, ?_⟩
  intro w hw
  exact unique w ⟨hw.1, hw.2.1⟩

end C201.AppendixB.Path
