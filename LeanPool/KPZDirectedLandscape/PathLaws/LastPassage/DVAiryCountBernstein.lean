/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryCountMomentTransfer
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # DV airy count bernstein -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

/-- A scalar exponential remainder estimate used in Lean to expand
the Bernstein step cited in Dauvergne–Virág Lemma 5.2. -/
theorem exp_sub_one_sub_le_bernstein (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t < 3) :
    Real.exp t - 1 - t ≤ t ^ 2 / (2 * (1 - t / 3)) := by
  have hfact (n : ℕ) : 2 * 3 ^ n ≤ Nat.factorial (n + 2) := by
    have hf := Nat.factorial_mul_pow_le_factorial (m := 2) (n := n)
    rw [Nat.add_comm 2 n] at hf
    simpa only [show Nat.factorial 2 = 2 from rfl] using hf
  have hfact_real (n : ℕ) :
      (2 : ℝ) * 3 ^ n ≤ (Nat.factorial (n + 2) : ℝ) := by
    exact_mod_cast hfact n
  have hterm (n : ℕ) :
      t ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) ≤ (t ^ 2 / 2) * (t / 3) ^ n := by
    calc
      _ ≤ t ^ (n + 2) / ((2 : ℝ) * 3 ^ n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hfact_real n)
      _ = (t ^ 2 / 2) * (t / 3) ^ n := by
        rw [div_pow, pow_add]
        field_simp
  have hseries : Summable (fun n : ℕ => t ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial t
  have hrem : Summable (fun n : ℕ => t ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) := by
    simpa only [Function.comp_def] using hseries.comp_injective
      (show Function.Injective (fun n : ℕ => n + 2) by
        intro a b hab
        exact Nat.add_right_cancel hab)
  have hrat : 0 ≤ t / 3 := by positivity
  have hnorm : ‖t / 3‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hrat]
    linarith
  have hgeom : Summable (fun n : ℕ => (t / 3) ^ n) :=
    summable_geometric_of_norm_lt_one hnorm
  have hbound : Summable (fun n : ℕ => (t ^ 2 / 2) * (t / 3) ^ n) :=
    hgeom.mul_left (t ^ 2 / 2)
  calc
    Real.exp t - 1 - t = ∑' n : ℕ, t ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
      rw [Real.exp_eq_exp_ℝ,
        show NormedSpace.exp t = (∑' n : ℕ, t ^ n / (Nat.factorial n : ℝ)) from
          congrFun NormedSpace.exp_eq_tsum_div t]
      rw [← hseries.sum_add_tsum_nat_add 2]
      simp only [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one]
      ring
    _ ≤ ∑' n : ℕ, (t ^ 2 / 2) * (t / 3) ^ n := hrem.tsum_le_tsum hterm hbound
    _ = (t ^ 2 / 2) * (1 - t / 3)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
    _ = t ^ 2 / (2 * (1 - t / 3)) := by
      have hne : 1 - t / 3 ≠ 0 := by intro h; linarith
      field_simp [hne]

/-- The centered strict-ray count satisfies the Bernstein bound displayed
in the proof of Dauvergne–Virág Lemma 5.2. The Lean two-sided Chernoff
argument uses the finite-Hermite input
`detrended_clock_ray_count_centered_mgf` and the scalar exponential
remainder estimate. -/
theorem detrended_clock_ray_count_bernstein (s a b : ℝ) (hb : 0 < b)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
    let μ : Measure (ℕ → ℝ) := P
    μ.real {v | b ≤ |C v - ∫ x, C x ∂μ|} ≤
      2 * Real.exp (-b ^ 2 / (2 * (Var[C; μ] + b / 3))) := by
  dsimp only
  let C (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  let μ : Measure (ℕ → ℝ) := P
  let X (v : ℕ → ℝ) := C v - ∫ x, C x ∂μ
  let V := Var[C; μ]
  have hV : 0 ≤ V := variance_nonneg C μ
  have hm (t : ℝ) (ht : 0 < t) :
      Integrable (fun v => Real.exp (t * X v)) μ ∧
        mgf X μ t ≤ Real.exp (V * (Real.exp t - 1 - t)) := by
    simpa [mgf, X, C, μ, abs_of_pos ht] using
      detrended_clock_ray_count_centered_mgf s a t P hP
  have hmn (t : ℝ) (ht : 0 < t) :
      Integrable (fun v => Real.exp (t * (-X v))) μ ∧
        mgf (fun v => -X v) μ t ≤ Real.exp (V * (Real.exp t - 1 - t)) := by
    simpa [mgf, C, μ, V, abs_neg, abs_of_pos ht, neg_mul, mul_neg] using
      detrended_clock_ray_count_centered_mgf s a (-t) P hP
  let t := if V = 0 then 2 else b / (V + b / 3)
  have ht : 0 < t := by
    dsimp [t]
    split_ifs with hzero
    · norm_num
    · positivity
  have htr : t < 3 := by
    dsimp [t]
    split_ifs with hzero
    · norm_num
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hzero)
      have hden : 0 < V + b / 3 := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith [hVpos]
  have hrem := exp_sub_one_sub_le_bernstein t ht.le htr
  have hchern := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) (t := t) b ht.le (hm t ht).1
  have hchernN := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun v => -X v) (t := t) b ht.le (hmn t
    ht).1
  have hbase : μ.real {v | b ≤ X v} ≤ Real.exp (-t*b + V*(t^2/(2*(1-t/3)))) := by
    calc
      _ ≤ Real.exp (-t*b) * mgf X μ t := hchern
      _ ≤ Real.exp (-t*b) * Real.exp (V*(t^2/(2*(1-t/3)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (hm t ht).2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrem hV))
      _ = _ := by rw [← Real.exp_add]
  have hbaseN : μ.real {v | b ≤ -X v} ≤ Real.exp (-t*b + V*(t^2/(2*(1-t/3)))) := by
    calc
      _ ≤ Real.exp (-t*b) * mgf (fun v => -X v) μ t := hchernN
      _ ≤ Real.exp (-t*b) * Real.exp (V*(t^2/(2*(1-t/3)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (hmn t ht).2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrem hV))
      _ = _ := by rw [← Real.exp_add]
  have hexp : -t*b + V*(t^2/(2*(1-t/3))) ≤ -b^2/(2*(V+b/3)) := by
    by_cases hzero : V = 0
    · dsimp [t]
      rw [ite_eq_left hzero, hzero]
      have hexact : -b ^ 2 / (2 * (0 + b / 3)) = -3 * b / 2 := by
        field_simp [ne_of_gt hb]
        ring
      rw [hexact]
      linarith [hb]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hzero)
      let D : ℝ := V + b / 3
      have hD : 0 < D := by dsimp [D]; positivity
      have hDne : D ≠ 0 := ne_of_gt hD
      have hVne : V ≠ 0 := ne_of_gt hVpos
      have hratio : 1 - (b / D) / 3 = V / D := by
        dsimp [D]
        field_simp [hDne]
        ring
      dsimp [t]
      rw [ite_eq_right hzero]
      rw [show V + b / 3 = D from rfl]
      rw [hratio]
      dsimp [D]
      field_simp [hVne, hDne]
      ring_nf
      linarith
  have htail : μ.real ({v | b ≤ X v} ∪ {v | b ≤ -X v}) ≤
      2 * Real.exp (-b^2/(2*(V+b/3))) := by
    calc
      _ ≤ μ.real {v | b ≤ X v} + μ.real {v | b ≤ -X v} := measureReal_union_le _ _
      _ ≤ _ := by
        have he := Real.exp_le_exp.mpr hexp
        nlinarith [hbase, hbaseN, he]
  calc
    _ ≤ μ.real ({v | b ≤ X v} ∪ {v | b ≤ -X v}) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro v hv
      change b ≤ |X v| at hv
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact le_abs.mp hv
    _ ≤ _ := htail

end PathLaws.DL
