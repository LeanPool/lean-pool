/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Absorption of the visit-count entropy and summation of the dyadic probability bounds. -/

public section

namespace FPPLattice

open Filter MeasureTheory
open scoped ENNReal Topology

/-- At sufficiently high levels the single-visit tail absorbs the counting cost per visit. -/
theorem int_sparse_eventually_absorb {A b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) :
    ∃ V : ℝ, ∀ v ≥ V, 1 ≤ v →
      (32 * v ^ 3) ^ 2 * (A * Real.exp (-(b * v ^ θ))) ≤ Real.exp (-(b / 2 * v ^ θ)) := by
  let c : ℝ := b / 2
  have hc : 0 < c := by positivity
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 / θ) c hc).comp
    (tendsto_rpow_atTop hθ)).const_mul ((32 : ℝ) ^ 2 * A)
  have he : ∀ᶠ v : ℝ in atTop,
      (32 : ℝ) ^ 2 * A * ((v ^ θ) ^ (6 / θ) * Real.exp (-(c * v ^ θ))) < 1 := by
    exact (tendsto_order.1 (by simpa only [mul_zero, Function.comp_apply, neg_mul] using ht)).2 1
      zero_lt_one
  obtain ⟨V, hV⟩ := eventually_atTop.1 he
  refine ⟨V, fun v hv hv1 ↦ ?_⟩
  have hv0 : 0 ≤ v := zero_le_one.trans hv1
  have hr : (v ^ θ) ^ (6 / θ) = v ^ (6 : ℕ) := by
    rw [← Real.rpow_mul hv0, show θ * (6 / θ) = (6 : ℝ) by field_simp, Real.rpow_ofNat]
  have h := hV v hv
  rw [hr] at h
  have hsplit : -(b * v ^ θ) = -(c * v ^ θ) + -(c * v ^ θ) := by
    dsimp [c]
    ring
  change _ ≤ Real.exp (-(c * v ^ θ))
  rw [hsplit, Real.exp_add]
  calc
    _ = ((32 : ℝ) ^ 2 * A * (v ^ (6 : ℕ) * Real.exp (-(c * v ^ θ)))) *
        Real.exp (-(c * v ^ θ)) := by ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h.le (Real.exp_nonneg _)

/-- The stretched-exponential visit bound admits one geometric factor for each dyadic index. -/
theorem int_sparse_exists_geometric_bound {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (d m l : ℕ) (v : ℝ), 0 < l →
      (2 : ℝ) ^ m ≤ v → (2 : ℝ) ^ d ≤ l * v ^ 3 →
      Real.exp (-(b / 2 * ((l : ℝ) * v ^ θ))) ≤ r ^ d * r ^ m := by
  let t : ℝ := min 1 θ / 3
  have ht : 0 < t := div_pos (lt_min zero_lt_one hθ) (by norm_num)
  have ht1 : t ≤ 1 := by
    have := min_le_left (1 : ℝ) θ
    dsimp [t]
    linarith
  have htθ : 3 * t ≤ θ := by
    have := min_le_right (1 : ℝ) θ
    dsimp [t]
    linarith
  have htθ' : t ≤ θ := by linarith only [ht, htθ]
  let q : ℝ := 2 ^ t
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ht
  let c : ℝ := b / 4 * (q - 1)
  have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr hq)
  refine ⟨Real.exp (-c), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc), ?_⟩
  intro d m l v hl hm hd
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hm
  have hv0 : 0 ≤ v := zero_le_one.trans hv1
  have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hpow (n : ℕ) : ((2 : ℝ) ^ n) ^ t = q ^ n := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hd' : q ^ d ≤ (l : ℝ) * v ^ θ := by
    rw [← hpow]
    calc
      _ ≤ ((l : ℝ) * v ^ 3) ^ t := Real.rpow_le_rpow (by positivity) hd ht.le
      _ = (l : ℝ) ^ t * v ^ (3 * t) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        exact (Real.rpow_natCast_mul hv0 3 t).symm
      _ ≤ (l : ℝ) * v ^ θ :=
        mul_le_mul (Real.rpow_le_self_of_one_le hl1 ht1)
          (Real.rpow_le_rpow_of_exponent_le hv1 htθ) (Real.rpow_nonneg hv0 _) (by positivity)
  have hm' : q ^ m ≤ (l : ℝ) * v ^ θ := by
    rw [← hpow]
    exact ((Real.rpow_le_rpow (by positivity) hm ht.le).trans
      (Real.rpow_le_rpow_of_exponent_le hv1 htθ')).trans (le_mul_of_one_le_left
        (Real.rpow_nonneg hv0 _) hl1)
  have hlin (n : ℕ) : (n : ℝ) * (q - 1) ≤ q ^ n :=
    (le_add_of_nonneg_left zero_le_one).trans (one_add_mul_sub_le_pow (by linarith only [hq]) n)
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd'' := mul_le_mul_of_nonneg_left ((hlin d).trans hd') (by positivity : 0 ≤ b / 4)
  have hm'' := mul_le_mul_of_nonneg_left ((hlin m).trans hm') (by positivity : 0 ≤ b / 4)
  dsimp [c]
  linarith only [hd'', hm'']

/-- The probability of a union with two geometric bounds is small beyond a uniform cutoff. -/
theorem int_sparse_geometric_union_le {r η : ℝ} (hr : 0 < r) (hr1 : r < 1) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → ℕ → Set Ω),
      (∀ d m, P (E d m) ≤ ENNReal.ofReal (r ^ d * r ^ m)) →
      P (⋃ d : ℕ, ⋃ m : ℕ, E (d + d₀) m) ≤ ENNReal.ofReal η := by
  let s := (1 - r)⁻¹
  have hs : 0 ≤ s := inv_nonneg.mpr (sub_nonneg.mpr hr1.le)
  have ht : Tendsto (fun d : ℕ ↦ r ^ d * (s * s)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).mul_const (s * s)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 η hη)
  have hg := summable_geometric_of_lt_one hr.le hr1
  have hsum : (∑' d : ℕ, ENNReal.ofReal (r ^ d)) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hr.le _) hg,
      tsum_geometric_of_lt_one hr.le hr1]
  refine ⟨d₀, fun {Ω} _ P E hE ↦ ?_⟩
  calc
    _ ≤ ∑' d : ℕ, ∑' m : ℕ, ENNReal.ofReal (r ^ (d + d₀) * r ^ m) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun d ↦
        (measure_iUnion_le _).trans (tsum_le_tsum (hE (d + d₀))))
    _ = ENNReal.ofReal (r ^ d₀ * (s * s)) := by
      simp only [pow_add, ENNReal.ofReal_mul (pow_nonneg hr.le _),
        ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hr.le _)),
        ENNReal.tsum_mul_left, hsum]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hsum, ENNReal.ofReal_mul hs]
      ac_rfl
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (hd₀ d₀ le_rfl).le

end FPPLattice
