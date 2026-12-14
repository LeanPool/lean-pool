/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A quantitative mean bound for concatenated strip costs

The trial cost is the sum of independent strip costs. Its second moment
dominates its variance. Comparing it with the minimum in the longer strip
requires only a fourth moment of the nonnegative trial deficit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal BigOperators

namespace FPPLattice

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem regMean_memLp_four {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h4 : Integrable (fun ω => |X ω| ^ 4) P) : MemLp X 4 P := by
  apply (integrable_norm_rpow_iff hX.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) from rfl,
    Real.rpow_natCast] using h4

private theorem regMean_fourth_le (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h₁ : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith only [sq_nonneg (x + y)]
  have h₂ : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    nlinarith only [sq_nonneg (x ^ 2 - y ^ 2)]
  calc
    _ = ((x - y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 4 by norm_num),
      show (2 * (x ^ 2 + y ^ 2)) ^ 2 = 4 * (x ^ 2 + y ^ 2) ^ 2 by ring]

omit [IsProbabilityMeasure P] in
private theorem regMean_integrable_pow_four {X : Ω → ℝ} (hX : MemLp X 4 P) :
    Integrable (fun ω => X ω ^ 4) P := by
  simpa only [Real.norm_eq_abs, (show Even (4 : ℕ) by decide).pow_abs] using hX.integrable_norm_pow
    (p := 4) (by norm_num)

private theorem regMean_integral_sq_le_of_fourth {X : Ω → ℝ} (hX : MemLp X 4 P)
    {B r : ℝ} (hr : 0 < r)
    (h4 : (∫ ω, X ω ^ 4 ∂P) ≤ B * r ^ 4) :
    (∫ ω, X ω ^ 2 ∂P) ≤ (B + 1) * r ^ 2 / 2 := by
  have hi := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp
    (hX.mono_exponent (by norm_num))
  have hj := regMean_integrable_pow_four hX
  have h := integral_mono (hi.const_mul (2 * r ^ 2)) (hj.add (integrable_const (r ^ 4)))
    (fun ω => show 2 * r ^ 2 * X ω ^ 2 ≤ X ω ^ 4 + r ^ 4 by
      nlinarith only [sq_nonneg (X ω ^ 2 - r ^ 2)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hj (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h
  have h' := h.trans (add_le_add_left h4 _)
  have he : 2 * r ^ 2 * ((B + 1) * r ^ 2 / 2) = B * r ^ 4 + r ^ 4 := by ring
  exact le_of_mul_le_mul_left (h'.trans_eq he.symm) (by positivity)

omit [IsProbabilityMeasure P] in
private theorem regMean_integral_sum_fourth {Z : ℕ → Ω → ℝ} (hZ : ∀ j, MemLp (Z j) 4 P)
    (k : ℕ) {M : ℝ} (hM : ∀ j, (∫ ω, Z j ω ^ 4 ∂P) ≤ M) :
    (∫ ω, (∑ j ∈ Finset.range k, Z j ω) ^ 4 ∂P) ≤ (k : ℝ) ^ 4 * M := by
  have hi j := regMean_integrable_pow_four (hZ j)
  have hZsum : MemLp (∑ j ∈ Finset.range k, Z j) 4 P :=
    memLp_finsetSum' _ (fun j _ => hZ j)
  have hsum : Integrable (fun ω => (∑ j ∈ Finset.range k, Z j ω) ^ 4) P := by
    simpa only [Finset.sum_apply] using regMean_integrable_pow_four hZsum
  have hbound : Integrable (fun ω => (k : ℝ) ^ 3 * ∑ j ∈ Finset.range k, Z j ω ^ 4) P :=
    (integrable_finsetSum _ (fun j _ => hi j)).const_mul _
  calc
    _ ≤ ∫ ω, (k : ℝ) ^ 3 * ∑ j ∈ Finset.range k, Z j ω ^ 4 ∂P := by
      apply integral_mono hsum hbound
      intro ω
      change (∑ j ∈ Finset.range k, Z j ω) ^ 4 ≤ _
      rw [← (show Even (4 : ℕ) by decide).pow_abs (∑ j ∈ Finset.range k, Z j ω)]
      refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _).trans ?_
      simpa only [Finset.card_range, (show Even (4 : ℕ) by decide).pow_abs] using
        (pow_sum_le_card_mul_sum_pow (s := Finset.range k)
          (f := fun j => |Z j ω|) (fun j _ => abs_nonneg (Z j ω)) 3)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hM j))
        (by positivity : 0 ≤ (k : ℝ) ^ 3)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      ring

private theorem regMean_integral_deficit_sq_le {D : Ω → ℝ} (hD : MemLp D 4 P)
    (hn : 0 ≤ᵐ[P] D) {u : ℝ} (hu : 0 < u) :
    (∫ ω, D ω ^ 2 ∂P) ≤ u * (∫ ω, D ω ∂P) + (∫ ω, D ω ^ 4 ∂P) / u ^ 2 := by
  have hi := (hD.mono_exponent (show (1 : ℝ≥0∞) ≤ 4 by norm_num)).integrable le_rfl
  have hs := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp
    (hD.mono_exponent (by norm_num))
  have hj := regMean_integrable_pow_four hD
  have h := integral_mono_ae hs ((hi.const_mul u).add (hj.div_const (u ^ 2))) (by
    filter_upwards [hn] with ω hω
    change D ω ^ 2 ≤ u * D ω + D ω ^ 4 / u ^ 2
    by_cases h : D ω ≤ u
    · nlinarith only [mul_le_mul_of_nonneg_left h hω,
        div_nonneg (pow_nonneg hω 4) (sq_nonneg u)]
    · have h' : u ^ 2 ≤ D ω ^ 2 := pow_le_pow_left₀ hu.le (le_of_not_ge h) 2
      have hh := mul_le_mul_of_nonneg_left h' (sq_nonneg (D ω))
      have ht : D ω ^ 2 ≤ D ω ^ 4 / u ^ 2 :=
        (le_div_iff₀ (pow_pos hu _)).mpr (hh.trans_eq (by ring))
      exact ht.trans (le_add_of_nonneg_left (mul_nonneg hu.le hω)))
  simpa only [Pi.add_apply, integral_add (hi.const_mul u) (hj.div_const (u ^ 2)),
    integral_const_mul,
    integral_div] using h

/-- A fixed block count yields a positive mean when the large-strip scale grows
more slowly than the square root of the block count. -/
theorem regMean_exists_mean_lower_of_coupling (B V C β : ℝ)
    (hB : 0 < B) (hV : 0 < V) (hC : 0 < C) (hβ : β < 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X W : Ω → ℝ) (Z : ℕ → Ω → ℝ) (q r : ℝ),
        0 < q → 0 < r → r ≤ C * (k : ℝ) ^ β * q →
        MemLp X 4 P → MemLp W 4 P →
        (∀ j, IdentDistrib (Z j) X P P) → iIndepFun Z P →
        (∀ᵐ ω ∂P, W ω ≤ ∑ j ∈ Finset.range k, Z j ω) →
        0 ≤ (∫ ω, W ω ∂P) →
        V * q ^ 2 ≤ variance X P →
        (∫ ω, X ω ^ 4 ∂P) ≤ B * q ^ 4 →
        (∫ ω, W ω ^ 4 ∂P) ≤ B * r ^ 4 →
        c * q ≤ ∫ ω, X ω ∂P := by
  have hβ' : 0 < 1 - 2 * β := by linarith only [hβ]
  have hlim := (tendsto_rpow_atTop hβ').comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_ge_atTop (2 * (B + 1) * C ^ 2 / V)))
  let k := max 1 K
  have hk : 1 ≤ k := le_max_left _ _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast zero_lt_one.trans_le hk
  let L : ℝ := C * (k : ℝ) ^ β
  have hL : 0 < L := mul_pos hC (Real.rpow_pos_of_pos hkR _)
  have hscale : (B + 1) * L ^ 2 ≤ V * k / 2 := by
    have hh := (div_le_iff₀ hV).mp (hK k (le_max_right _ _))
    change 2 * (B + 1) * C ^ 2 ≤ (k : ℝ) ^ (1 - 2 * β) * V at hh
    have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg (Real.rpow_nonneg hkR.le β) 2)
    have he : (k : ℝ) ^ (1 - 2 * β) * V * ((k : ℝ) ^ β) ^ 2 = V * k := by
      rw [mul_comm _ V, mul_assoc, ← Real.rpow_mul_natCast hkR.le, ← Real.rpow_add hkR,
        show 1 - 2 * β + β * (↑(2 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
    rw [he] at hm
    dsimp [L]
    rw [mul_pow]
    linarith only [hm]
  let M : ℝ := 8 * B * ((k : ℝ) ^ 4 + L ^ 4)
  have hM : 0 < M := by positivity
  let J := 1 + 8 * M / (V * k)
  have hJ : 0 < J := by positivity
  have hJM : M / J ^ 2 ≤ V * k / 8 := by
    have hVₖ : 0 < V * (k : ℝ) := mul_pos hV hkR
    have hj₁ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
    have hMJ : (8 * M) / (V * k) ≤ J ^ 2 :=
      (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hj₁ (by norm_num))
    have hh := (div_le_iff₀ hVₖ).mp hMJ
    apply (div_le_iff₀ (pow_pos hJ 2)).mpr
    linarith only [hh]
  refine ⟨k, hk, V / (8 * J), by positivity, ?_⟩
  intro Ω _ P _ X W Z q r hq hr hratio hX hW hlaw hind hcomp hWmean hvar hX4 hW4
  have hZ j := (hlaw j).symm.memLp_snd hX
  have hH : MemLp (∑ j ∈ Finset.range k, Z j) 4 P := memLp_finsetSum' _ (fun j _ => hZ j)
  let H : Ω → ℝ := ∑ j ∈ Finset.range k, Z j
  let D : Ω → ℝ := H - W
  have hD : MemLp D 4 P := hH.sub hW
  have hDn : 0 ≤ᵐ[P] D := by
    filter_upwards [hcomp] with ω hw
    exact sub_nonneg.mpr (by simpa only [H, Finset.sum_apply] using hw)
  have hHvar : variance H P = (k : ℝ) * variance X P := by
    rw [IndepFun.variance_sum
      (fun j _ => (hZ j).mono_exponent (by norm_num))
      (fun _ _ _ _ hij => hind.indepFun hij)]
    simp only [fun j => (hlaw j).variance_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmeanD : (∫ ω, D ω ∂P) ≤ (k : ℝ) * (∫ ω, X ω ∂P) := by
    have hiZ j := (hZ j).integrable (by norm_num)
    have hiH := hH.integrable (by norm_num)
    have hiW := hW.integrable (by norm_num)
    change (∫ ω, H ω - W ω ∂P) ≤ _
    rw [integral_sub hiH hiW]
    have heq : (∫ ω, H ω ∂P) = (k : ℝ) * (∫ ω, X ω ∂P) := by
      simp only [H, Finset.sum_apply, integral_finsetSum _ (fun j _ => hiZ j),
        fun j => (hlaw j).integral_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [heq]
    exact sub_le_self _ hWmean
  have hH4 : (∫ ω, H ω ^ 4 ∂P) ≤ (k : ℝ) ^ 4 * (B * q ^ 4) := by
    simp only [H, Finset.sum_apply]
    apply regMean_integral_sum_fourth hZ
    intro j
    exact (((hlaw j).comp (measurable_id.pow_const 4)).integral_eq).le.trans hX4
  have hD4 : (∫ ω, D ω ^ 4 ∂P) ≤ M * q ^ 4 := by
    have hiH := regMean_integrable_pow_four hH
    have hiW := regMean_integrable_pow_four hW
    calc
      _ ≤ ∫ ω, 8 * (H ω ^ 4 + W ω ^ 4) ∂P :=
        integral_mono (regMean_integrable_pow_four hD) ((hiH.add hiW).const_mul _)
          (fun ω => regMean_fourth_le (H ω) (W ω))
      _ ≤ _ := by
        rw [integral_const_mul, integral_add hiH hiW]
        have hr4 := pow_le_pow_left₀ hr.le hratio 4
        change r ^ 4 ≤ (L * q) ^ 4 at hr4
        rw [mul_pow] at hr4
        dsimp [M]
        nlinarith only [hH4, hW4.trans (mul_le_mul_of_nonneg_left hr4 hB.le)]
  have hW2 : 2 * (∫ ω, W ω ^ 2 ∂P) ≤ V * k / 2 * q ^ 2 := by
    have hs := regMean_integral_sq_le_of_fourth hW hr hW4
    have hr2 := pow_le_pow_left₀ hr.le hratio 2
    change r ^ 2 ≤ (L * q) ^ 2 at hr2
    rw [mul_pow] at hr2
    have hh := mul_le_mul_of_nonneg_right hscale (sq_nonneg q)
    nlinarith only [hs, mul_le_mul_of_nonneg_left hr2 (show 0 ≤ B + 1 by positivity), hh]
  have hi2 {Y : Ω → ℝ} (hY : MemLp Y 4 P) : Integrable (fun ω => Y ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp (hY.mono_exponent (by norm_num))
  have hH2 : (∫ ω, H ω ^ 2 ∂P) ≤ 2 * (∫ ω, W ω ^ 2 ∂P) + 2 * (∫ ω, D ω ^ 2 ∂P) := by
    have h := integral_mono (hi2 hH) (((hi2 hW).const_mul 2).add ((hi2 hD).const_mul 2))
      (fun ω => show H ω ^ 2 ≤ 2 * W ω ^ 2 + 2 * D ω ^ 2 by
        change H ω ^ 2 ≤ 2 * W ω ^ 2 + 2 * (H ω - W ω) ^ 2
        nlinarith only [sq_nonneg (H ω - 2 * W ω)])
    simpa only [Pi.add_apply, integral_add ((hi2 hW).const_mul 2) ((hi2 hD).const_mul 2),
      integral_const_mul] using h
  have hD2 := regMean_integral_deficit_sq_le hD hDn (mul_pos hJ hq)
  have ht : (∫ ω, D ω ^ 4 ∂P) / (J * q) ^ 2 ≤ V * k / 8 * q ^ 2 := calc
    _ ≤ (M * q ^ 4) / (J * q) ^ 2 := div_le_div_of_nonneg_right hD4 (sq_nonneg _)
    _ = (M / J ^ 2) * q ^ 2 := by field_simp [hJ.ne', hq.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hJM (sq_nonneg q)
  have hlower : (k : ℝ) * (V * q ^ 2) ≤ ∫ ω, H ω ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_left hvar hkR.le).trans
      (hHvar ▸ variance_le_expectation_sq hH.aestronglyMeasurable)
  have hb := mul_le_mul_of_nonneg_left hmeanD (mul_nonneg hJ.le hq.le)
  have hbig : V * k * q ^ 2 / 4 ≤ 2 * (J * q) * (k * ∫ ω, X ω ∂P) := by
    linarith only [hlower, hH2, hW2, hD2, ht, hb]
  apply (le_of_mul_le_mul_left ?_ (show 0 < 2 * (J * q) * (k : ℝ) by positivity))
  calc
    _ = V * k * q ^ 2 / 4 := by field_simp [hJ.ne']; ring
    _ ≤ _ := hbig.trans_eq (by ring)

end FPPLattice
