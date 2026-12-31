/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.RadialCartesian
public import LeanPool.SchrodingerPoissonConvergence.ChoquardSquaredWeights

/-! # Quantitative Cartesian bond bounds from squared-radius jets -/

@[expose] public section

namespace C19SchrodingerPoisson

open Filter Set Finset C19Core.CoarseGraining
open scoped Topology ContDiff
noncomputable section

/-- Uniform bound on a radial profile times a polynomial in its radius. -/
def RadialWeight (F : ℝ → ℝ) (p : ℕ) (C : ℝ) : Prop :=
  ∀ s ≥ 0, |F s| * (1 + Real.sqrt s) ^ p ≤ C

theorem global_radial_weight (F : ℝ → ℝ) (p : ℕ)
    (hF : ContinuousOn F (Ici 0)) (h : ∃ C ≥ 0, ∀ᶠ s in atTop, |F s| * (Real.sqrt s) ^ p ≤ C) :
    ∃ C ≥ 0, RadialWeight F p C := by
  obtain ⟨C, hC, hTail⟩ := h
  obtain ⟨S, hS⟩ := eventually_atTop.1 hTail
  let R := max S 1
  let G := fun s : ℝ => |F s| * (1 + Real.sqrt s) ^ p
  have hG : ContinuousOn G (Icc 0 R) :=
    ((hF.mono Icc_subset_Ici_self).abs.mul ((continuous_const.add Real.continuous_sqrt).pow
      p).continuousOn)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hG
  refine ⟨max (2 ^ p * C) B, (mul_nonneg (by positivity) hC).trans (le_max_left _ _),
    fun s hs => ?_⟩
  rcases le_total s R with hr | hr
  · exact (hB ⟨s, ⟨hs, hr⟩, rfl⟩).trans (le_max_right _ _)
  · have h₁ := (le_max_right S 1).trans hr
    have hroot : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt h₁
    have hE := hS s ((le_max_left S 1).trans hr)
    calc
      _ ≤ |F s| * (2 * Real.sqrt s) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hroot]) p)
          (abs_nonneg _)
      _ = 2 ^ p * (|F s| * (Real.sqrt s) ^ p) := by rw [mul_pow]; ring
      _ ≤ 2 ^ p * C := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ _ := le_max_left _ _

theorem global_radial_weight_of_exterior (F : ℝ → ℝ) (p n : ℕ)
    (hpn : p ≤ 2 * n) (hF : ContinuousOn F (Ici 0)) (h : ExteriorBound F n) :
    ∃ C ≥ 0, RadialWeight F p C := by
  obtain ⟨C, hC, hE⟩ := h
  apply global_radial_weight F p hF
  refine ⟨C, hC, ?_⟩
  filter_upwards [hE, eventually_ge_atTop (1 : ℝ)] with s hs hs₁
  have hroot : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs₁
  have hp := pow_le_pow_right₀ hroot hpn
  rw [pow_mul, Real.sq_sqrt (zero_le_one.trans hs₁)] at hp
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hs

/-- The fourth line derivative uses only orders two through four of the
    squared-radius profile. The first cap supplies the bond gradient. -/
structure RadialJetCaps (U : ℝ → ℝ) (C : ℝ) : Prop where
  first : RadialWeight (deriv U) 3 C
  second : RadialWeight (deriv (deriv U)) 3 C
  third : RadialWeight (deriv (deriv (deriv U))) 5 C
  fourth : RadialWeight (deriv (deriv (deriv (deriv U)))) 7 C

private theorem abs_coord_le_radius (x : MacroPoint) (j : Fin 3) :
    |x j| ≤ Real.sqrt (radiusSq x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun k => (x k) ^ 2) (fun k _ => sq_nonneg (x k)) (mem_univ j)

private theorem line_geom (x v : MacroPoint) (t : ℝ) (hv : ∀ j, |v j| ≤ 1)
    (ht : |t| ≤ 1) :
    let s := radiusSq (x + t • v)
    |lineSlope x v t| ≤ 6 * (1 + Real.sqrt s) ∧
    |lineCurvature v| ≤ 6 ∧
    1 + macroTaxicab x ≤ 4 * (1 + Real.sqrt s) := by
  intro s
  let y : MacroPoint := x + t • v
  have hY j : |y j| ≤ Real.sqrt s := abs_coord_le_radius y j
  have hs := Real.sqrt_nonneg s
  have htV (j : Fin 3) : |t * v j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa using hv j)
  have hvSq (j : Fin 3) : (v j) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
  have hxy (j : Fin 3) : |x j| ≤ 1 + Real.sqrt s := by
    have h : x j = y j - (t * v j) := by change x j = x j + t * v j - t * v j; ring
    rw [h]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [htV j, hY j])
  constructor
  · unfold lineSlope
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (∑ j : Fin 3, |(x j + t * v j) * v j|) :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * (∑ _ : Fin 3, Real.sqrt s) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hY j)
      _ ≤ _ := by
        norm_num [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith only [hs]
  constructor
  · unfold lineCurvature
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (radius_sq_nonnegative v)), radiusSq]
    have h := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => hvSq j)
    norm_num [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [h]
  · have h := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => hxy j)
    norm_num [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change 1+∑ j : Fin 3, |x j| ≤ _
    linarith only [h, hs]

private theorem abs_three_terms (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add_left (abs_add_le a b) |c|)

/-- Uniform first and fourth derivative estimates along each bounded
    cubic direction, including an entire unit bond segment. -/
theorem radial_cartesian_weighted_lines (U : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ s ≥ 0, ContDiffAt ℝ ∞ U s) (hCaps : RadialJetCaps U C)
    (x v : MacroPoint) (t : ℝ) (hv : ∀ j, |v j| ≤ 1) (ht : |t| ≤ 1) :
    let F := fun z : ℝ => radialCartesian U (x + z • v)
    |deriv F t| ≤ (96 * C) / (1 + macroTaxicab x) ^ 2 ∧
    |iteratedDeriv 4 F t| ≤ (204288 * C) / (1 + macroTaxicab x) ^ 3 := by
  intro F
  let s := radiusSq (x + t • v)
  let L := lineSlope x v t
  let B := lineCurvature v
  let R := 1 + Real.sqrt s
  let X := 1 + macroTaxicab x
  let U₁ := deriv U
  let U₂ := deriv U₁
  let U₃ := deriv U₂
  let U₄ := deriv U₃
  have hs : 0 ≤ s := radius_sq_nonnegative _
  have hR : 0 ≤ R := by positivity
  have hX : 0 < X := by
    unfold X macroTaxicab
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun _ _ => abs_nonneg _))
  obtain ⟨hL, hB, hXR⟩ := line_geom x v t hv ht
  change |L| ≤ 6 * R at hL
  change |B| ≤ 6 at hB
  change X ≤ 4 * R at hXR
  obtain ⟨hFirst, _, hFourth⟩ := radial_cartesian_line_jets U hU x v t
  change deriv F t = U₁ s * L at hFirst
  change iteratedDeriv 4 F t = U₄ s * L ^ 4 + 6 * U₃ s * L ^ 2 * B + 3 * U₂ s * B ^ 2 at hFourth
  constructor
  · rw [hFirst, abs_mul]
    apply (le_div_iff₀ (pow_pos hX _)).2
    calc
      _ ≤ |U₁ s| * (6 * R) * (4 * R) ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL (abs_nonneg _))
          (pow_le_pow_left₀ hX.le hXR _) (sq_nonneg _) (by positivity)
      _ = 96 * (|U₁ s| * R ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCaps.first s hs) (by norm_num)
  · rw [hFourth]
    apply (le_div_iff₀ (pow_pos hX _)).2
    have h₄ : |U₄ s * L ^ 4| * X ^ 3 ≤ (64 * 6 ^ 4) * C := by
      rw [abs_mul, abs_pow]
      calc
        _ ≤ (|U₄ s| * (6 * R) ^ 4) * (4 * R) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hL 4) (abs_nonneg _))
            (pow_le_pow_left₀ hX.le hXR 3) (pow_nonneg hX.le _) (by positivity)
        _ = (64 * 6 ^ 4) * (|U₄ s| * R ^ 7) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hCaps.fourth s hs) (by norm_num)
    have h₃ : |6 * U₃ s * L ^ 2 * B| * X ^ 3 ≤ (64 * 6 * 6 ^ 2 * 6) * C := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_pow]
      calc
        _ ≤ (6 * |U₃ s| * (6 * R) ^ 2 * 6) * (4 * R) ^ 3 := by
          gcongr
        _ = (64 * 6 * 6 ^ 2 * 6) * (|U₃ s| * R ^ 5) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hCaps.third s hs) (by norm_num)
    have h₂ : |3 * U₂ s * B ^ 2| * X ^ 3 ≤ (64 * 3 * 6 ^ 2) * C := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
      calc
        _ ≤ (3 * |U₂ s| * 6 ^ 2) * (4 * R) ^ 3 := by
          gcongr
        _ = (64 * 3 * 6 ^ 2) * (|U₂ s| * R ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hCaps.second s hs) (by norm_num)
    have h : |U₄ s * L ^ 4 + 6 * U₃ s * L ^ 2 * B + 3 * U₂ s * B ^ 2| ≤
        |U₄ s * L ^ 4| + |6 * U₃ s * L ^ 2 * B| + |3 * U₂ s * B ^ 2| :=
      abs_three_terms (U₄ s * L ^ 4) (6 * U₃ s * L ^ 2 * B) (3 * U₂ s * B ^ 2)
    calc
      _ ≤ (|U₄ s * L ^ 4| + |6 * U₃ s * L ^ 2 * B| + |3 * U₂ s * B ^ 2|) * X ^ 3 :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hX.le 3)
      _ = |U₄ s * L ^ 4| * X ^ 3 + |6 * U₃ s * L ^ 2 * B| * X ^ 3 +
          |3 * U₂ s * B ^ 2| * X ^ 3 := by ring
      _ ≤ ((64 * 6 ^ 4) * C + (64 * 6 * 6 ^ 2 * 6) * C) + (64 * 3 * 6 ^ 2) * C := add_le_add
        (add_le_add h₄ h₃) h₂
      _ ≤ _ := by norm_num; linarith only [hC]

end
end C19SchrodingerPoisson
