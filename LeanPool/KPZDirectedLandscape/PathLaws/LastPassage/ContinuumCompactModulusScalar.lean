/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Continuum compact modulus scalar -/

@[expose] public section

namespace PathLaws.DL

-- The exponential absorbs the extra logarithmic factor in the time modulus.
private theorem time_normalized (w : ℝ) (hw : 0 ≤ w) :
    (Real.exp (-w)) ^ ((1 : ℝ) / 3) * (1 + w) ^ ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hexp : 1 + w ≤ 2 * Real.exp (w / 2) := by
    have h := Real.add_one_le_exp (w / 2)
    linarith
  have hbase : Real.exp (-w / 2) * (1 + w) ≤ 2 := by
    rw [show -w / 2 = -(w / 2) by ring, Real.exp_neg]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos (w / 2))).2
    exact hexp
  have heq : (Real.exp (-w)) ^ ((1 : ℝ) / 3) =
      (Real.exp (-w / 2)) ^ ((2 : ℝ) / 3) := by
    rw [← Real.exp_mul, ← Real.exp_mul]
    congr 1; ring
  rw [heq, ← Real.mul_rpow (Real.exp_pos _).le (by linarith : 0 ≤ 1 + w)]
  exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (by linarith)) hbase (by norm_num)

-- The analogous square-root normalization uses exp w ≥ 1 + w.
private theorem space_normalized (w : ℝ) (hw : 0 ≤ w) :
    (Real.exp (-w)) ^ ((1 : ℝ) / 2) * (1 + w) ^ ((1 : ℝ) / 2) ≤ 1 := by
  have hbase : Real.exp (-w) * (1 + w) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_one (Real.exp_pos w)]
    linarith [Real.add_one_le_exp w]
  rw [← Real.mul_rpow (Real.exp_pos _).le (by linarith : 0 ≤ 1 + w)]
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (by linarith : 0 ≤ 1 + w))
      hbase (by norm_num : (0 : ℝ) ≤ 1 / 2)

-- Rescale the normalized time estimate by a logarithmic baseline.
private theorem time_scaled (a w : ℝ) (ha : 1 ≤ a) (hw : 0 ≤ w) :
    (Real.exp (-w)) ^ ((1 : ℝ) / 3) * (a + w) ^ ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) := by
  have hle : a + w ≤ a * (1 + w) := by nlinarith
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ a + w) hle
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [Real.mul_rpow (by linarith : 0 ≤ a) (by linarith : 0 ≤ 1 + w)] at hp
  have h := mul_le_mul_of_nonneg_left hp
    (Real.rpow_nonneg (Real.exp_pos (-w)).le ((1 : ℝ) / 3))
  have hn := mul_le_mul_of_nonneg_right (time_normalized w hw)
    (Real.rpow_nonneg (by linarith : 0 ≤ a) ((2 : ℝ) / 3))
  nlinarith

-- Rescale the normalized spatial estimate by a logarithmic baseline.
private theorem space_scaled (a w : ℝ) (ha : 1 ≤ a) (hw : 0 ≤ w) :
    (Real.exp (-w)) ^ ((1 : ℝ) / 2) * (a + w) ^ ((1 : ℝ) / 2) ≤
      a ^ ((1 : ℝ) / 2) := by
  have hle : a + w ≤ a * (1 + w) := by nlinarith
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ a + w) hle
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (by linarith : 0 ≤ a) (by linarith : 0 ≤ 1 + w)] at hp
  have h := mul_le_mul_of_nonneg_left hp
    (Real.rpow_nonneg (Real.exp_pos (-w)).le ((1 : ℝ) / 2))
  have hn := mul_le_mul_of_nonneg_right (space_normalized w hw)
    (Real.rpow_nonneg (by linarith : 0 ≤ a) ((1 : ℝ) / 2))
  nlinarith

-- Apply the time estimate after expressing the component as a normalized scale.
private theorem time_component (d v a w : ℝ) (hd : 0 < d) (hv : 0 < v)
    (ha : 1 ≤ a) (hw : 0 ≤ w) (hvform : v = 2 * d * Real.exp (-w))
    (hlog0 : 0 ≤ Real.log v⁻¹) (hlog : Real.log v⁻¹ ≤ a + w) :
    v ^ ((1 : ℝ) / 3) * (Real.log v⁻¹) ^ ((2 : ℝ) / 3) ≤
      (2 * d) ^ ((1 : ℝ) / 3) *
        ((2 : ℝ) ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3)) := by
  have hl := Real.rpow_le_rpow hlog0 hlog (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hp := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hv.le ((1 : ℝ) / 3))
  have hs := mul_le_mul_of_nonneg_left (time_scaled a w ha hw)
    (Real.rpow_nonneg (by positivity : 0 ≤ 2 * d) ((1 : ℝ) / 3))
  rw [hvform, Real.mul_rpow (by positivity : 0 ≤ 2 * d) (Real.exp_pos _).le] at hp
  rw [hvform, Real.mul_rpow (by positivity : 0 ≤ 2 * d) (Real.exp_pos _).le]
  nlinarith

-- Apply the spatial estimate after expressing the component as a normalized scale.
private theorem space_component (d v a w L : ℝ) (hd : 0 < d) (hv : 0 < v)
    (ha : 1 ≤ a) (hw : 0 ≤ w) (hvform : v = 2 * d * Real.exp (-w))
    (hlog0 : 0 ≤ L) (hlog : L ≤ a + w) :
    v ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) ≤
      (2 * d) ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2) := by
  have hl := Real.rpow_le_rpow hlog0 hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hp := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hv.le ((1 : ℝ) / 2))
  have hs := mul_le_mul_of_nonneg_left (space_scaled a w ha hw)
    (Real.rpow_nonneg (by positivity : 0 ≤ 2 * d) ((1 : ℝ) / 2))
  rw [hvform, Real.mul_rpow (by positivity : 0 ≤ 2 * d) (Real.exp_pos _).le] at hp
  rw [hvform, Real.mul_rpow (by positivity : 0 ≤ 2 * d) (Real.exp_pos _).le]
  nlinarith

-- A positive component at most twice the scale has a nonnegative log ratio.
private theorem normalized_component (d v : ℝ) (hd : 0 < d) (hv : 0 < v)
    (hvle : v ≤ 2 * d) :
    ∃ w : ℝ, 0 ≤ w ∧ v = 2 * d * Real.exp (-w) := by
  let w := Real.log ((2 * d) / v)
  have hratio : 1 ≤ (2 * d) / v := (le_div_iff₀ hv).2 (by linarith)
  have hw : 0 ≤ w := Real.log_nonneg hratio
  refine ⟨w, hw, ?_⟩
  dsimp [w]
  rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hv)]
  field_simp

-- The prescribed dyadic scale is at most one sixty-fourth.
private theorem compact_scale_small (b : ℝ) (k : ℕ) (d : ℝ)
    (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hd : d ≤ (2 : ℝ) ^ (-(3 * (k : ℝ))) / b ^ 3) : d ≤ 1 / 64 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (2 : ℝ) ^ (-(3 * (k : ℝ))) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num
  have hb3 : (8 : ℝ) ≤ b ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 3
    norm_num at h ⊢
    exact h
  have hdiv : (2 : ℝ) ^ (-(3 * (k : ℝ))) / b ^ 3 ≤ 1 / 64 := by
    apply (div_le_iff₀ (by positivity : 0 < b ^ 3)).2
    rw [hp3] at hp
    nlinarith
  exact hd.trans hdiv

-- The logarithm of the reciprocal scale is at least one.
private theorem compact_log_baseline (d : ℝ) (hd : 0 < d) (hsmall : d ≤ 1 / 64) :
    1 ≤ Real.log d⁻¹ := by
  apply (Real.le_log_iff_exp_le (inv_pos.mpr hd)).2
  have hinv : (64 : ℝ) ≤ d⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hd).2
    linarith
  linarith [Real.exp_one_lt_three]

-- The spatial prefactor fits inside the reciprocal scale.
private theorem compact_log_box (b : ℝ) (k : ℕ) (d : ℝ)
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hd : 0 < d)
    (hscale : d ≤ (2 : ℝ) ^ (-(3 * (k : ℝ))) / b ^ 3) :
    Real.log (2 * b) ≤ Real.log d⁻¹ := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (2 : ℝ) ^ (-(3 * (k : ℝ))) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hprod : d * b ^ 3 ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < b ^ 3)).1 hscale
    linarith
  have hb3 : 2 * b ≤ b ^ 3 := by nlinarith [sq_nonneg (b - 2)]
  have hmul : d * (2 * b) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hb3 hd.le
    linarith
  apply Real.log_le_log (by positivity)
  rw [← one_div]
  exact (le_div_iff₀ hd).2 (by nlinarith)


/-- P:mod-land supplies the separate spatial (`ξ`) and temporal (`τ`) terms.
Here `δ` is the joint four-coordinate displacement scale. This zero-aware
scalar comparison fills the calculation used to obtain E:Ku1 in P:zero-decay.
Sources: DOV P:mod-land and P:zero-decay (E:Ku1). -/
theorem compact_modulus_scalar_to_zeroDecay :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ) (k : ℕ) (δ ξ τ : ℝ),
        2 ≤ b → 1 ≤ k → 0 < δ →
        δ ≤ (2 : ℝ) ^ (-(3 * (k : ℝ))) / b ^ 3 →
        0 ≤ ξ → ξ ≤ 2 * δ → 0 ≤ τ → τ ≤ 2 * δ →
        (if τ = 0 then 0 else τ ^ ((1 : ℝ) / 3) *
          (Real.log τ⁻¹) ^ ((2 : ℝ) / 3)) +
        (if ξ = 0 then 0 else ξ ^ ((1 : ℝ) / 2) *
          (Real.log (4 * b / ξ)) ^ ((1 : ℝ) / 2)) ≤
        C * δ ^ ((1 : ℝ) / 3) * (Real.log δ⁻¹) ^ ((2 : ℝ) / 3) := by
  refine ⟨(2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) +
    2, by positivity, ?_⟩
  intro b k δ ξ τ hb hk hδ hscale hξ hξle hτ hτle
  have hsmall := compact_scale_small b k δ hb hk hscale
  have ha := compact_log_baseline δ hδ hsmall
  have hbox := compact_log_box b k δ hb hk hδ hscale
  have hδone : δ ≤ 1 := by linarith
  have ha0 : 0 ≤ Real.log δ⁻¹ := by linarith
  have hδpow : δ ^ ((1 : ℝ) / 2) ≤ δ ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδone (by norm_num)
  have hapow : (Real.log δ⁻¹) ^ ((1 : ℝ) / 2) ≤
      (Real.log δ⁻¹) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have htime : (if τ = 0 then 0 else τ ^ ((1 : ℝ) / 3) *
      (Real.log τ⁻¹) ^ ((2 : ℝ) / 3)) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) *
        δ ^ ((1 : ℝ) / 3) * (Real.log δ⁻¹) ^ ((2 : ℝ) / 3) := by
    by_cases ht : τ = 0
    · simp only [ht, ite_true]
      positivity
    · have htpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm ht)
      obtain ⟨w, hw, hform⟩ := normalized_component δ τ hδ htpos hτle
      have hlogid : Real.log τ⁻¹ = Real.log δ⁻¹ + w - Real.log 2 := by
        rw [Real.log_inv, hform, Real.log_mul (by positivity : (2 : ℝ) * δ ≠ 0)
          (ne_of_gt (Real.exp_pos _)), Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
          (ne_of_gt hδ), Real.log_exp, Real.log_inv]
        ring
      have hlog0 : 0 ≤ Real.log τ⁻¹ := by
        apply Real.log_nonneg
        rw [← one_div]
        apply (le_div_iff₀ htpos).2
        linarith [hsmall]
      have hlogle : Real.log τ⁻¹ ≤ Real.log δ⁻¹ + w := by
        rw [hlogid]
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have hc := time_component δ τ (Real.log δ⁻¹) w hδ htpos ha hw hform hlog0 hlogle
      have hcoef : (2 * δ) ^ ((1 : ℝ) / 3) =
          2 ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) hδ.le
      rw [hcoef] at hc
      simp only [ite_eq_right ht]
      calc
        _ ≤ _ := hc
        _ = _ := by ring
  have hspace : (if ξ = 0 then 0 else ξ ^ ((1 : ℝ) / 2) *
      (Real.log (4 * b / ξ)) ^ ((1 : ℝ) / 2)) ≤
      2 * δ ^ ((1 : ℝ) / 3) *
        (Real.log δ⁻¹) ^ ((2 : ℝ) / 3) := by
    by_cases hx : ξ = 0
    · simp only [hx, ite_true]
      positivity
    · have hxpos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hx)
      obtain ⟨w, hw, hform⟩ := normalized_component δ ξ hδ hxpos hξle
      have hlogid : Real.log (4 * b / ξ) = Real.log (2 * b) +
          Real.log δ⁻¹ + w := by
        rw [hform]
        rw [show 4 * b / (2 * δ * Real.exp (-w)) =
          (2 * b) * δ⁻¹ * Real.exp w by
            rw [Real.exp_neg]
            field_simp
            norm_num]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp]
      have hlog0 : 0 ≤ Real.log (4 * b / ξ) := by
        apply Real.log_nonneg
        apply (le_div_iff₀ hxpos).2
        nlinarith [hb]
      have hc := space_component δ ξ (2 * Real.log δ⁻¹) w (Real.log (4 * b / ξ))
        hδ hxpos (by linarith) hw hform hlog0 (by linarith [hbox, hlogid])
      have hcoef : (2 * δ) ^ ((1 : ℝ) / 2) =
          2 ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) hδ.le
      rw [hcoef] at hc
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha0] at hc
      have hs := mul_le_mul hδpow hapow (Real.rpow_nonneg ha0 _)
        (Real.rpow_nonneg hδ.le _)
      have htwo : (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 ^ ((1 : ℝ) / 2) = 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hc' : ξ ^ ((1 : ℝ) / 2) * (Real.log (4 * b / ξ)) ^ ((1 : ℝ) / 2) ≤
          2 * (δ ^ ((1 : ℝ) / 2) * (Real.log δ⁻¹) ^ ((1 : ℝ) / 2)) := by
        calc
          _ ≤ _ := hc
          _ = (2 ^ ((1 : ℝ) / 2) * 2 ^ ((1 : ℝ) / 2)) *
              (δ ^ ((1 : ℝ) / 2) * (Real.log δ⁻¹) ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by rw [htwo]
      simp only [ite_eq_right hx]
      calc
        _ ≤ 2 * (δ ^ ((1 : ℝ) / 2) * (Real.log δ⁻¹) ^ ((1 : ℝ) / 2)) := hc'
        _ ≤ 2 * (δ ^ ((1 : ℝ) / 3) * (Real.log δ⁻¹) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = _ := by ring
  have hsum := add_le_add htime hspace
  calc
    _ ≤ _ := hsum
    _ = _ := by ring

end PathLaws.DL
