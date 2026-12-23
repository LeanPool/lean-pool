/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.MeanPoincare
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue

/-!
# Poincaré on a ball from a zero set (`lem:poincare#zero-set`)

For `2 < p < n`, `lem_poincare.zero_set` gives `c = 2ᵖ Cᵖ`, with `C = C(n, p)` the constant of
`PLaplace.poincare_ball_mean`, such that for every round ball `B = euclidBall x₀ s`, `s > 0`, every
`w ∈ W^{1,p}(B)` and every measurable `Z ⊆ B` with `|Z| > 0` on which `w = 0` a.e.,
`∫_B |w|ᵖ ≤ c (|B| / |Z|) sᵖ ∫_B |Dw|ᵖ`.

With `m` the mean of `w` on `B`: the mean Poincaré inequality gives
`∫_B |w - m|ᵖ ≤ (C s)ᵖ ∫_B |Dw|ᵖ`; since `w = 0` a.e. on `Z ⊆ B`,
`|Z| |m|ᵖ = ∫_Z |w - m|ᵖ ≤ ∫_B |w - m|ᵖ`; and `|a + b|ᵖ ≤ 2ᵖ⁻¹ (|a|ᵖ + |b|ᵖ)` gives
`∫_B |w|ᵖ ≤ 2ᵖ⁻¹ (∫_B |w - m|ᵖ + |B| |m|ᵖ) ≤ 2ᵖ (|B| / |Z|) ∫_B |w - m|ᵖ`.

* `A12_abs_add_rpow_le`: `|a + b|ᵖ ≤ 2ᵖ⁻¹ (|a|ᵖ + |b|ᵖ)` for real `a, b` and `p ≥ 1`;
* `A12_ball_subset`, `A12_volume_ball_lt_top`: the round ball lies in the sup-norm ball of the
  same radius, so it has finite measure.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

section A12Helpers

variable {n : ℕ}

/-- `|a + b|ᵖ ≤ 2ᵖ⁻¹ (|a|ᵖ + |b|ᵖ)` for real `a, b` and `p ≥ 1`. -/
theorem A12_abs_add_rpow_le (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |a + b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have h := NNReal.coe_le_coe.mpr
    (NNReal.rpow_add_le_mul_rpow_add_rpow ⟨|a|, abs_nonneg a⟩ ⟨|b|, abs_nonneg b⟩ hp)
  simp only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] at h
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)).trans h

/-- The round ball lies in the sup-norm ball of the same radius. -/
theorem A12_ball_subset {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) :
    (euclidBall x₀ R : Set (Fin n → ℝ)) ⊆ Metric.ball x₀ R := by
  intro y hy
  change Real.sqrt (∑ j, (y - x₀) j * (y - x₀) j) < R at hy
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hR]
  intro i
  rw [Real.norm_eq_abs]
  refine lt_of_le_of_lt (Real.abs_le_sqrt ?_) hy
  rw [sq]
  exact Finset.single_le_sum (f := fun j => (y - x₀) j * (y - x₀) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- The round ball has finite measure. -/
theorem A12_volume_ball_lt_top (x₀ : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    volume (euclidBall x₀ R : Set (Fin n → ℝ)) < ⊤ :=
  (measure_mono (A12_ball_subset hR)).trans_lt measure_ball_lt_top

end A12Helpers

/-- `lem:poincare#zero-set`: on a ball of radius `s`, a
`W^{1,p}` function vanishing a.e. on a set `Z` of positive measure satisfies
`∫_B |w|^p ≤ c(n,p) (|B|/|Z|) s^p ∫_B |Dw|^p`. -/
theorem lem_poincare.zero_set {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x₀ : Fin n → ℝ) (s : ℝ), 0 < s →
      ∀ (w : SobolevSpace (euclidBall x₀ s) p) (Z : Set (Fin n → ℝ)), MeasurableSet Z →
        Z ⊆ (euclidBall x₀ s : Set (Fin n → ℝ)) → 0 < volume Z →
        (∀ᵐ x ∂volume.restrict Z, w.value x = 0) →
        ∫ x in (euclidBall x₀ s : Set (Fin n → ℝ)), |w.value x| ^ p ≤
          c * (volume.real (euclidBall x₀ s : Set (Fin n → ℝ)) / volume.real Z) * s ^ p *
            ∫ x in (euclidBall x₀ s : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := by linarith
  have hn : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨C, hC, hPC⟩ := PLaplace.poincare_ball_mean hn p
  refine ⟨2 ^ p * C ^ p, by positivity, fun x₀ s hs w Z _ hZB hZ0 hw0 => ?_⟩
  have key := hPC x₀ s hs w
  set B : Set (Fin n → ℝ) := (euclidBall x₀ s : Set (Fin n → ℝ)) with hB
  set m := (volume.real B)⁻¹ * ∫ y in B, w.value y with hm
  have hBt : volume B < ⊤ := A12_volume_ball_lt_top x₀ hs
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBt.ne
  have hZt : volume Z < ⊤ := (measure_mono hZB).trans_lt hBt
  have hz : 0 < volume.real Z := ENNReal.toReal_pos hZ0.ne' hZt.ne
  have hzb : volume.real Z ≤ volume.real B := measureReal_mono hZB hBt.ne
  have hb : 0 < volume.real B := hz.trans_le hzb
  have hpe0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hpet : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hv : MemLp (⇑w.value) (ENNReal.ofReal p) (volume.restrict B) := Lp.memLp w.value
  have hg : MemLp (⇑w.grad) (ENNReal.ofReal p) (volume.restrict B) := Lp.memLp w.grad
  have hf : MemLp (fun x => w.value x - m) (ENNReal.ofReal p) (volume.restrict B) :=
    hv.sub (memLp_const m)
  set A := ∫ x in B, |w.value x - m| ^ p with hA
  set G := ∫ x in B, ‖w.grad x‖ ^ p with hG
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have hG0 : 0 ≤ G := integral_nonneg fun x => by positivity
  -- step 1: the mean Poincaré inequality, as integrals of `p`-th powers
  have h1 : A ≤ (C * s) ^ p * G := by
    rw [hf.eLpNorm_eq_integral_rpow_norm hpe0 hpet, hg.eLpNorm_eq_integral_rpow_norm hpe0 hpet,
      hpr, ← ENNReal.ofReal_mul (by positivity)] at key
    have key' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key
    simp only [Real.norm_eq_abs] at key'
    have h := Real.rpow_le_rpow (by positivity) key' hp0.le
    rwa [Real.rpow_inv_rpow hA0 hp0.ne', Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_inv_rpow hG0 hp0.ne'] at h
  -- step 2: the mean is controlled on the zero set
  have hint : Integrable (fun x => |w.value x - m| ^ p) (volume.restrict B) := by
    simpa only [hpr, Real.norm_eq_abs] using hf.integrable_norm_rpow hpe0 hpet
  have h2 : volume.real Z * |m| ^ p ≤ A := by
    have e : ∫ x in Z, |w.value x - m| ^ p = volume.real Z * |m| ^ p := by
      rw [integral_congr_ae (show (fun x => |w.value x - m| ^ p) =ᵐ[volume.restrict Z]
        fun _ => |m| ^ p from ?_), setIntegral_const, smul_eq_mul]
      filter_upwards [hw0] with x hx
      rw [hx, zero_sub, abs_neg]
    rw [← e]
    exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => by positivity)
      (Filter.Eventually.of_forall hZB)
  -- step 3: `|a + b|ᵖ ≤ 2ᵖ⁻¹ (|a|ᵖ + |b|ᵖ)`
  have hvint : Integrable (fun x => |w.value x| ^ p) (volume.restrict B) := by
    simpa only [hpr, Real.norm_eq_abs] using hv.integrable_norm_rpow hpe0 hpet
  have h3 : ∫ x in B, |w.value x| ^ p ≤ 2 ^ (p - 1) * (A + volume.real B * |m| ^ p) := by
    calc ∫ x in B, |w.value x| ^ p
        ≤ ∫ x in B, 2 ^ (p - 1) * (|w.value x - m| ^ p + |m| ^ p) := by
          refine integral_mono hvint ((hint.add (integrable_const _)).const_mul _) fun x => ?_
          have := A12_abs_add_rpow_le (w.value x - m) m hp1
          rwa [sub_add_cancel] at this
      _ = 2 ^ (p - 1) * (A + volume.real B * |m| ^ p) := by
          rw [integral_const_mul, integral_add hint (integrable_const _), setIntegral_const,
            smul_eq_mul]
  -- step 4: combine, using `1 ≤ |B| / |Z|`
  have hbz : 1 ≤ volume.real B / volume.real Z := (one_le_div hz).2 hzb
  have hM : volume.real B * |m| ^ p ≤ volume.real B / volume.real Z * A := by
    calc volume.real B * |m| ^ p = volume.real B / volume.real Z * (volume.real Z * |m| ^ p) := by
          field_simp
      _ ≤ volume.real B / volume.real Z * A := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hAA : A ≤ volume.real B / volume.real Z * A := le_mul_of_one_le_left hA0 hbz
  have hAX : volume.real B / volume.real Z * A ≤
      volume.real B / volume.real Z * ((C * s) ^ p * G) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∫ x in B, |w.value x| ^ p ≤ 2 ^ (p - 1) * (A + volume.real B * |m| ^ p) := h3
    _ ≤ 2 ^ (p - 1) * (2 * (volume.real B / volume.real Z) * ((C * s) ^ p * G)) := by
        gcongr
        linarith
    _ = 2 ^ p * C ^ p * (volume.real B / volume.real Z) * s ^ p * G := by
        rw [Real.mul_rpow hC.le hs.le, Real.rpow_sub_one two_ne_zero]
        ring

end PLaplace.Paper

end
