/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale comparisons for the short channel boxes and the response layers (pl:4240–4245, 4450–4460).
-/

public section

open MeasureTheory
open scoped NNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem units_ratio_le_inv_rpow {c x y u : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hu : 0 < u) (h : c * u ^ (1 / 10 : ℝ) * x ≤ y) :
    x / y ≤ c⁻¹ * u ^ (-(1 / 10 : ℝ)) := by
  rw [Real.rpow_neg hu.le, ← mul_inv]
  have hp : 0 < c * u ^ (1 / 10 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos hu _)
  apply (div_le_iff₀ hy).2
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hp).2 (by simpa only [mul_comm x] using h)

/-- CM-UNITS (v:rat, pl:4457–4460). -/
theorem channel_units_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ K : ℕ, (∃ a : ℕ, K = 2 ^ a) → ∀ b : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
        2 ^ b * K ∣ ℓ ∧
        ((shortLen (k ^ 19) ℓ K : ℕ) : ℝ) * K = α * r ∧
        scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ C * (K : ℝ) ^ (-ρ) ∧
        Real.sqrt (α * K) ≤ K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t := by
  obtain ⟨c, hc, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  refine ⟨c⁻¹, 1 / 10, inv_pos.mpr hc, by norm_num, ?_⟩
  rintro K ⟨a, hK⟩ b
  obtain ⟨k₁, hdiv⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' (b + a)
  refine ⟨max 1 k₁, ?_⟩
  intro k hk t ht r hr α hα ℓ hℓ
  have hkpos : 0 < k := (le_max_left 1 k₁).trans hk
  have hKpos : 0 < K := hK ▸ pow_pos (by decide : 0 < (2 : ℕ)) a
  have hKone : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hαpos : 0 < α := by rcases hα with rfl | rfl <;> norm_num
  have hαone : α ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  have hdivAll : 2 ^ b * K ∣ ℓ := by
    simpa only [hK, pow_add] using hdiv k ((le_max_right 1 k₁).trans hk) r hr α hα ℓ hℓ
  have hdivK : K ∣ ℓ := (dvd_mul_left K (2 ^ b)).trans hdivAll
  let s := shortLen (k ^ 19) ℓ K
  have hsK : (s : ℝ) * K = α * r := by
    have hlen : s * K = ℓ * k ^ 19 := by
      change ℓ / K * k ^ 19 * K = _
      rw [mul_right_comm, Nat.div_mul_cancel hdivK]
    exact (by exact_mod_cast hlen : (s : ℝ) * K = (ℓ : ℝ) * (k ^ 19 : ℕ)).trans hℓ
  obtain ⟨j, _, hr_eq, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hrpos : (0 : ℝ) < r := by rw [hr_eq]; positivity
  have hspos : 0 < (s : ℝ) := by
    have hp : 0 < (s : ℝ) * K := hsK ▸ mul_pos hαpos hrpos
    exact pos_of_mul_pos_left hp (Nat.cast_nonneg K)
  have hsone : (1 : ℝ) ≤ s := by
    exact_mod_cast (show 1 ≤ s from Nat.cast_pos.mp hspos)
  have hsr : (s : ℝ) ≤ r := by
    calc
      (s : ℝ) = s * 1 := (mul_one _).symm
      _ ≤ s * K := mul_le_mul_of_nonneg_left hKone hspos.le
      _ = α * r := hsK
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hαone hrpos.le
      _ = r := one_mul _
  have hratio : (r : ℝ) / s = K / α := by
    apply (div_eq_div_iff hspos.ne' hαpos.ne').2
    simpa only [mul_comm] using hsK.symm
  have hratioK : (K : ℝ) ≤ (r : ℝ) / s := by
    rw [hratio]
    apply (le_div_iff₀ hαpos).2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hαone (show (0 : ℝ) ≤ K from Nat.cast_nonneg K)
  obtain ⟨hlo, hhi, hquarter⟩ := hgrowth t (ht.trans (by norm_num)) s r hsone hsr
  have hQr : 0 < scaleR μ r t := lt_of_lt_of_le
    (mul_pos hc (Real.rpow_pos_of_pos hrpos _)) hquarter
  refine ⟨hdivAll, hsK, ?_, ?_⟩
  · have hloK : c * (K : ℝ) ^ (1 / 10 : ℝ) * scaleR μ s t ≤ scaleR μ r t := by
      have hQs : 0 ≤ scaleR μ s t :=
        (mul_nonneg hc.le (Real.rpow_nonneg hspos.le _)).trans
          (hgrowth t (ht.trans (by norm_num)) s s hsone le_rfl).2.2
      have hpow := Real.rpow_le_rpow (show (0 : ℝ) ≤ K from Nat.cast_nonneg K) hratioK
        (by norm_num : (0 : ℝ) ≤ 1 / 10)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le) hQs).trans hlo
    exact units_ratio_le_inv_rpow hc hQr (by positivity) hloK
  · have hsqrt : Real.sqrt (α * K) * Real.sqrt ((r : ℝ) / s) = K := by
      rw [← Real.sqrt_mul (by positivity), hratio]
      rw [show α * K * ((K : ℝ) / α) = (K : ℝ) ^ 2 by
        field_simp [hαpos.ne']]
      exact Real.sqrt_sq (Nat.cast_nonneg K)
    apply (le_div_iff₀ hQr).2
    calc
      Real.sqrt (α * K) * scaleR μ r t ≤
          Real.sqrt (α * K) * (Real.sqrt ((r : ℝ) / s) * scaleR μ s t) :=
        mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg _)
      _ = K * scaleR μ s t := by rw [← mul_assoc, hsqrt]

private theorem units_resp_length {ζ : ℝ} (hζ : 0 ≤ ζ) {k m : ℕ} (hk : 1 ≤ (k : ℝ))
    (hm : respLayers ζ k ≤ m) (hm' : m < 2 * respLayers ζ k) :
    let n := (k : ℝ) ^ 20
    n ^ (1 + ζ) ≤ ((m * k ^ 19 : ℕ) : ℝ) ∧
      ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * n ^ (1 + ζ) := by
  intro n
  let L := (k : ℝ) ^ 19
  let A := n ^ (1 + ζ)
  have hn : 1 ≤ n := one_le_pow₀ hk
  have hL : 0 < L := pow_pos (zero_lt_one.trans_le hk) _
  have hLA : L ≤ A := calc
    L ≤ n := pow_le_pow_right₀ hk (by decide : 19 ≤ 20)
    _ = n ^ (1 : ℝ) := (Real.rpow_one n).symm
    _ ≤ A := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hM : (respLayers ζ k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM' : (m : ℝ) < 2 * (respLayers ζ k : ℝ) := by exact_mod_cast hm'
  have hceil : A / L ≤ (respLayers ζ k : ℝ) := Nat.le_ceil _
  have hceil' : (respLayers ζ k : ℝ) < A / L + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (hL.le.trans hLA) hL.le)
  have hmul : (A / L) * L = A := div_mul_cancel₀ _ hL.ne'
  have hlo := mul_le_mul_of_nonneg_right (hceil.trans hM) hL.le
  have hhi := mul_le_mul_of_nonneg_right
    (hM'.le.trans (mul_le_mul_of_nonneg_left hceil'.le (by norm_num))) hL.le
  change A ≤ ((m * k ^ 19 : ℕ) : ℝ) ∧ ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * A
  push_cast
  change A ≤ (m : ℝ) * L ∧ (m : ℝ) * L ≤ 4 * A
  rw [hmul] at hlo
  rw [mul_assoc, add_mul, hmul, one_mul] at hhi
  exact ⟨hlo, by linarith only [hhi, hLA]⟩

/-- CM-UNITS (m:units, pl:4240–4245), for the tilt slope characterized by
`g'(tq) = q`. -/
theorem marks_units_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
          deriv (slopeCost μ) tq = respTilt μ k t x ∧
          (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
          |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
          (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
            c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
          (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
            scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ) (_hζ' : ζ < 1 / 100) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, deriv (slopeCost μ) tq = respTilt μ k t x →
        scaleR μ ((k : ℝ) ^ 19) t / scaleR μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) ∧
        (respShift μ k t : ℝ) / scaleW μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) ∧
        c * ((k : ℝ) ^ 20) ^ (ζ / 10) * scaleR μ ((k : ℝ) ^ 20) t ≤
          scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ∧
        scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ≤
          C * ((k : ℝ) ^ 20) ^ (ζ / 2) * scaleR μ ((k : ℝ) ^ 20) t ∧
        |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          C * scaleR μ ((k : ℝ) ^ 19) t := by
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨c, B, hc, hB, k₁, htilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  let C := max g⁻¹ (max (g⁻¹ ^ 2) (2 * B))
  have hgC : g⁻¹ ≤ C := le_max_left _ _
  have hgC₂ : g⁻¹ ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : 2 * B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨g * c, C, mul_pos hg hc, (inv_pos.mpr hg).trans_le hgC, max 1 k₁, ?_⟩
  intro k hk t ht m hm hm' x hx tq htq
  obtain ⟨t', _, hunique, _, ht'chart, hcompare, hupper⟩ :=
    htilt k ((le_max_right 1 k₁).trans hk) t ht x hx
  have hident := hunique tq htq
  subst tq
  let n := (k : ℝ) ^ 20
  let L := (k : ℝ) ^ 19
  let N := ((m * k ^ 19 : ℕ) : ℝ)
  let Q := scaleR μ n t
  let QL := scaleR μ L t
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast ((le_max_left 1 k₁).trans hk)
  have hL : 1 ≤ L := one_le_pow₀ hkone
  have hLn : L ≤ n := pow_le_pow_right₀ hkone (by decide : 19 ≤ 20)
  have hn := hL.trans hLn
  have hLpos := zero_lt_one.trans_le hL
  have hnpos := zero_lt_one.trans_le hn
  have htchart := ht.trans (by norm_num : (1 : ℝ) ≤ 5 / 4)
  obtain ⟨hlo, _, hQpower⟩ := hgrowth t htchart L n hL hLn
  have hQ : 0 < Q := (mul_pos hg (Real.rpow_pos_of_pos hnpos _)).trans_le hQpower
  have hQL : 0 < QL := (mul_pos hg (Real.rpow_pos_of_pos hLpos _)).trans_le
    (hgrowth t htchart L L hL le_rfl).2.2
  have hkn : n / L = k := by
    change (k : ℝ) ^ 20 / (k : ℝ) ^ 19 = (k : ℝ)
    rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (ne_of_gt hLpos)]
  have hsmall : QL / Q ≤ g⁻¹ * n ^ (-(1 / 200 : ℝ)) := by
    have hr := units_ratio_le_inv_rpow hg hQ (div_pos hnpos hLpos) hlo
    rw [hkn] at hr
    have heq : n ^ (-(1 / 200 : ℝ)) = (k : ℝ) ^ (-(1 / 10 : ℝ)) := by
      dsimp only [n]
      rw [← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    rwa [heq]
  have hpowSmall : n ^ (-(1 / 200 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hshift : (respShift μ k t : ℝ) ≤ QL ^ 2 := Nat.floor_le (sq_nonneg QL)
  obtain ⟨hNlo, hNhi⟩ := units_resp_length hζ.le hkone hm hm'
  have hnN : n ≤ N := calc
    n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
    _ ≤ n ^ (1 + ζ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    _ ≤ N := hNlo
  have hNratioLo : n ^ ζ ≤ N / n := by
    apply (le_div_iff₀ hnpos).2
    rw [← Real.rpow_add_one hnpos.ne', add_comm ζ]
    exact hNlo
  have hNratioHi : N / n ≤ 4 * n ^ ζ := by
    apply (div_le_iff₀ hnpos).2
    rw [mul_assoc, ← Real.rpow_add_one hnpos.ne', add_comm ζ]
    exact hNhi
  refine ⟨hsmall.trans (mul_le_mul_of_nonneg_right hgC (Real.rpow_nonneg hnpos.le _)),
    ?_, ?_, ?_, ?_⟩
  · have hsquare : (n ^ (-(1 / 200 : ℝ))) ^ (2 : ℕ) = n ^ (-(1 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le]
      norm_num
    change (respShift μ k t : ℝ) / Q ^ 2 ≤ C * n ^ (-(1 / 100 : ℝ))
    calc
      (respShift μ k t : ℝ) / Q ^ 2 ≤ QL ^ 2 / Q ^ 2 :=
        div_le_div_of_nonneg_right hshift (sq_nonneg _)
      _ = (QL / Q) ^ 2 := (div_pow _ _ _).symm
      _ ≤ (g⁻¹ * n ^ (-(1 / 200 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hQL.le hQ.le) hsmall _
      _ = g⁻¹ ^ 2 * n ^ (-(1 / 100 : ℝ)) := by rw [mul_pow, hsquare]
      _ ≤ C * n ^ (-(1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right hgC₂ (Real.rpow_nonneg hnpos.le _)
  · have hpow : n ^ (ζ / 10) ≤ (N / n) ^ (1 / 10 : ℝ) := by
      rw [show ζ / 10 = ζ * (1 / 10) by ring, Real.rpow_mul hnpos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hnpos.le _) hNratioLo (by norm_num)
    have hcomp : c * Q ≤ scaleR μ n t' := (hcompare n hn le_rfl).1
    calc
      (g * c) * n ^ (ζ / 10) * Q = (g * n ^ (ζ / 10)) * (c * Q) := by ring
      _ ≤ (g * (N / n) ^ (1 / 10 : ℝ)) * (c * Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hg.le) (mul_nonneg hc.le hQ.le)
      _ ≤ (g * (N / n) ^ (1 / 10 : ℝ)) * scaleR μ n t' :=
        mul_le_mul_of_nonneg_left hcomp (mul_nonneg hg.le (Real.rpow_nonneg (by positivity) _))
      _ ≤ scaleR μ N t' := (hgrowth t' ht'chart n N hn hnN).1
  · have hsqrt : Real.sqrt (N / n) ≤ 2 * n ^ (ζ / 2) := calc
      Real.sqrt (N / n) ≤ Real.sqrt (4 * n ^ ζ) := Real.sqrt_le_sqrt hNratioHi
      _ = 2 * n ^ (ζ / 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le, mul_one_div]
    calc
      scaleR μ N t' ≤ B * Real.sqrt (N / n) * Q := hupper N hnN
      _ ≤ B * (2 * n ^ (ζ / 2)) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hB.le) hQ.le
      _ = (2 * B) * n ^ (ζ / 2) * Q := by ring
      _ ≤ C * n ^ (ζ / 2) * Q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hnpos.le _)) hQ.le
  · have hδ : |respTilt μ k t x - deriv (slopeCost μ) t| ≤ 1 / Q := by
      rw [respTilt, add_sub_cancel_left, abs_div, abs_of_pos hQ]
      exact div_le_div_of_nonneg_right hx hQ.le
    have hratio : QL / Q ≤ C :=
      (hsmall.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hpowSmall (inv_nonneg.mpr hg.le))).trans hgC
    calc
      |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          (1 / Q) * (QL ^ 2) :=
        mul_le_mul hδ hshift (Nat.cast_nonneg _) (by positivity)
      _ = (QL / Q) * QL := by ring
      _ ≤ C * QL := mul_le_mul_of_nonneg_right hratio hQL.le

end FPPCurvature
