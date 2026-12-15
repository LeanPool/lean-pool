/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173MixedTaylor
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Weighted bounds for the quadratic Taylor change under a drift increment. -/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped ENNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

omit [Fintype ι] in
private theorem lpNorm_real_mul_le {μ : Measure Ω} {F G : Ω → ℝ} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hF : MemLp F p μ) (hG : MemLp G q μ) :
    lpNorm (fun ω ↦ F ω * G ω) r μ ≤ lpNorm F p μ * lpNorm G q μ := by
  have hFG : MemLp (fun ω ↦ F ω * G ω) r μ := hF.fun_mul hG
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  apply (ENNReal.toReal_le_toReal hFG.eLpNorm_ne_top
    (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top)).2
  simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
    (eLpNorm_smul_le_mul_eLpNorm (r := r) hF.aestronglyMeasurable hG.aestronglyMeasurable)

/-- Two Hölder steps bound the weighted change from a noise-only quadratic term to
one using the full noise-plus-drift increment. Only the stated moments are assumed. -/
theorem weighted_quadraticTaylor_add_sub_le (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
      ∀ {μ : Measure Ω} {X Z R : Ω → ι → ℝ} {A : Ω → ℝ},
        MemLp (fun ω ↦ |A ω| * (1 + ‖X ω‖) ^ k) 2 μ →
        MemLp (fun ω ↦ ‖Z ω + R ω‖) 4 μ →
        MemLp (fun ω ↦ ‖Z ω‖) 4 μ → MemLp (fun ω ↦ ‖R ω‖) 4 μ →
        |∫ ω, A ω * (quadraticTaylor p (X ω) (Z ω + R ω) -
          quadraticTaylor p (X ω) (Z ω)) ∂μ| ≤
          C * lpNorm (fun ω ↦ |A ω| * (1 + ‖X ω‖) ^ k) 2 μ *
          (lpNorm (fun ω ↦ ‖Z ω + R ω‖) 4 μ + lpNorm (fun ω ↦ ‖Z ω‖) 4 μ) *
          lpNorm (fun ω ↦ ‖R ω‖) 4 μ := by
  obtain ⟨C, hC, k, hp⟩ := quadraticTaylor_add_sub_bound p
  refine ⟨C, hC, k, ?_⟩
  intro μ X Z R A hF hD hZ hV
  let F (ω : Ω) : ℝ := |A ω| * (1 + ‖X ω‖) ^ k
  let D (ω : Ω) : ℝ := ‖Z ω + R ω‖
  let N (ω : Ω) : ℝ := ‖Z ω‖
  let U := D + N
  let V (ω : Ω) : ℝ := ‖R ω‖
  let G (ω : Ω) : ℝ := U ω * V ω
  let _ : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num only [ENNReal.toReal_ofNat]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  let _ : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    simpa only [ENNReal.ofReal_ofNat] using Real.HolderConjugate.two_two.ennrealOfReal
  have hU : MemLp U 4 μ := hD.add hZ
  have hG : MemLp G 2 μ := hU.fun_mul hV
  have hFG : MemLp (fun ω ↦ F ω * G ω) 1 μ := hF.fun_mul hG
  have hdom (ω : Ω) : ‖A ω * (quadraticTaylor p (X ω) (Z ω + R ω) -
      quadraticTaylor p (X ω) (Z ω))‖ ≤ C * (F ω * G ω) := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |A ω| * (C * (1 + ‖X ω‖) ^ k * (‖Z ω + R ω‖ + ‖Z ω‖) * ‖R ω‖) :=
        mul_le_mul_of_nonneg_left (hp (X ω) (Z ω) (R ω)) (abs_nonneg _)
      _ = _ := by unfold F G U D N V; rw [Pi.add_apply]; ring
  have hnorm : lpNorm (fun ω ↦ F ω * G ω) 1 μ = ∫ ω, F ω * G ω ∂μ := by
    rw [lpNorm_one_eq_integral_norm hFG.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg]
    unfold F G U D N V
    rw [Pi.add_apply]
    positivity
  have hprod : lpNorm (fun ω ↦ F ω * G ω) 1 μ ≤ lpNorm F 2 μ * lpNorm G 2 μ :=
    lpNorm_real_mul_le hF hG
  have hnormG : lpNorm G 2 μ ≤ lpNorm U 4 μ * lpNorm V 4 μ :=
    lpNorm_real_mul_le hU hV
  have hnormU : lpNorm U 4 μ ≤ lpNorm D 4 μ + lpNorm N 4 μ :=
    lpNorm_add_le hD (by norm_num)
  have hconst : 0 ≤ C * lpNorm F 2 μ := mul_nonneg hC lpNorm_nonneg
  have hInt : Integrable (fun ω ↦ F ω * G ω) μ := memLp_one_iff_integrable.mp hFG
  calc
    _ ≤ ∫ ω, ‖A ω * (quadraticTaylor p (X ω) (Z ω + R ω) -
        quadraticTaylor p (X ω) (Z ω))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C * (F ω * G ω) ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hInt.const_mul C)
      (Filter.Eventually.of_forall hdom)
    _ = C * lpNorm (fun ω ↦ F ω * G ω) 1 μ := by rw [integral_const_mul, hnorm]
    _ ≤ C * (lpNorm F 2 μ * lpNorm G 2 μ) := mul_le_mul_of_nonneg_left hprod hC
    _ = (C * lpNorm F 2 μ) * lpNorm G 2 μ := by ring
    _ ≤ (C * lpNorm F 2 μ) * (lpNorm U 4 μ * lpNorm V 4 μ) :=
      mul_le_mul_of_nonneg_left hnormG hconst
    _ ≤ (C * lpNorm F 2 μ) * ((lpNorm D 4 μ + lpNorm N 4 μ) * lpNorm V 4 μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnormU lpNorm_nonneg) hconst
    _ = _ := by unfold F D N V; ring

omit [Fintype ι] in
private theorem lpNorm_nat_le_of_moment {μ : Measure Ω} {F : Ω → ℝ} {n : ℕ} {M : ℝ}
    (hn : n ≠ 0) (hF : AEStronglyMeasurable F μ) (hF0 : ∀ ω, 0 ≤ F ω) (hM : 0 ≤ M)
    (hm : (∫ ω, F ω ^ n ∂μ) ≤ M ^ n) : lpNorm F (n : ℝ≥0∞) μ ≤ M := by
  have heq : lpNorm F (n : ℝ≥0∞) μ = (∫ ω, F ω ^ n ∂μ) ^ ((n : ℝ)⁻¹) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (n : ℝ≥0∞))
      (by exact_mod_cast hn) (by simp) hF,
      ENNReal.toReal_natCast]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (hF0 ω), Real.rpow_natCast]
  rw [heq, ← Real.pow_rpow_inv_natCast hM hn]
  exact Real.rpow_le_rpow (integral_nonneg fun ω ↦ pow_nonneg (hF0 ω) _) hm (by positivity)

/-- Fourth moments at the usual additive-noise and drift scales give an `s √s`
weighted bound on the mixed quadratic terms. -/
theorem weighted_quadraticTaylor_add_sub_time_le (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
      ∀ {μ : Measure Ω} {X Z R : Ω → ι → ℝ} {A : Ω → ℝ},
        MemLp (fun ω ↦ |A ω| * (1 + ‖X ω‖) ^ k) 2 μ →
        MemLp (fun ω ↦ ‖Z ω + R ω‖) 4 μ →
        MemLp (fun ω ↦ ‖Z ω‖) 4 μ → MemLp (fun ω ↦ ‖R ω‖) 4 μ →
        ∀ {s a d z r : ℝ}, 0 ≤ s → 0 ≤ a → 0 ≤ d → 0 ≤ z → 0 ≤ r →
          (∫ ω, (|A ω| * (1 + ‖X ω‖) ^ k) ^ 2 ∂μ) ≤ a ^ 2 →
          (∫ ω, ‖Z ω + R ω‖ ^ 4 ∂μ) ≤ d ^ 4 * s ^ 2 →
          (∫ ω, ‖Z ω‖ ^ 4 ∂μ) ≤ z ^ 4 * s ^ 2 →
          (∫ ω, ‖R ω‖ ^ 4 ∂μ) ≤ r ^ 4 * s ^ 4 →
          |∫ ω, A ω * (quadraticTaylor p (X ω) (Z ω + R ω) -
            quadraticTaylor p (X ω) (Z ω)) ∂μ| ≤
              C * a * (d + z) * r * (s * Real.sqrt s) := by
  obtain ⟨C, hC, k, hmain⟩ := weighted_quadraticTaylor_add_sub_le (Ω := Ω) p
  refine ⟨C, hC, k, ?_⟩
  intro μ X Z R A hF hD hZ hR s a d z r hs ha hd hz hr hmF hmD hmZ hmR
  have hs4 : (Real.sqrt s) ^ 4 = s ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hs]
  have hbF : lpNorm (fun ω ↦ |A ω| * (1 + ‖X ω‖) ^ k) 2 μ ≤ a :=
    lpNorm_nat_le_of_moment (n := 2) (by decide) hF.aestronglyMeasurable
      (fun _ ↦ by positivity) ha hmF
  have hbD : lpNorm (fun ω ↦ ‖Z ω + R ω‖) 4 μ ≤ d * Real.sqrt s := by
    refine lpNorm_nat_le_of_moment (n := 4) (by decide) hD.aestronglyMeasurable
      (fun _ ↦ norm_nonneg _) (by positivity) ?_
    rwa [mul_pow, hs4]
  have hbZ : lpNorm (fun ω ↦ ‖Z ω‖) 4 μ ≤ z * Real.sqrt s := by
    refine lpNorm_nat_le_of_moment (n := 4) (by decide) hZ.aestronglyMeasurable
      (fun _ ↦ norm_nonneg _) (by positivity) ?_
    rwa [mul_pow, hs4]
  have hbR : lpNorm (fun ω ↦ ‖R ω‖) 4 μ ≤ r * s := by
    refine lpNorm_nat_le_of_moment (n := 4) (by decide) hR.aestronglyMeasurable
      (fun _ ↦ norm_nonneg _) (mul_nonneg hr hs) ?_
    rwa [mul_pow]
  refine (hmain hF hD hZ hR).trans ?_
  calc
    _ ≤ C * a * (d * Real.sqrt s + z * Real.sqrt s) * (r * s) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hbF hC) (add_le_add hbD hbZ)
        (add_nonneg lpNorm_nonneg lpNorm_nonneg) (mul_nonneg hC ha)) hbR lpNorm_nonneg
        (by positivity)
    _ = _ := by ring

end C173
