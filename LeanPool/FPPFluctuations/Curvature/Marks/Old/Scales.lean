/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Wop
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Scale comparisons between a marked radius, a short channel interval and a single layer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Filter
open scoped Topology

/-- At fixed division count the short interval is longer than the layer by a power of the size. -/
theorem old_shortLen_scale_bounds {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      K ∣ ℓ →
      let s := shortLen (k ^ 19) ℓ K
      (s : ℝ) * K = α * r ∧ (k : ℝ) ^ (1 / 4 : ℝ) * (k ^ 19 : ℕ) ≤ s ∧
        (s : ℝ) ≤ r ∧ (r : ℝ) ≤ 2 * K * s ∧ (r : ℝ) ≤ (k : ℝ) ^ 20 := by
  obtain ⟨k₁, hk₁⟩ := ends_eventually_pow_nat (p := 1) (by decide)
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (2 * (K : ℝ)))
  refine ⟨max 2 k₁, le_max_left .., ?_⟩
  intro k hk r hr α hα ℓ hℓ hd s
  have hk2 : 2 ≤ k := (le_max_left 2 k₁).trans hk
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpow : 2 * (K : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [pow_one] using hk₁ k ((le_max_right 2 k₁).trans hk)
  have hn : 1 ≤ (k : ℝ) ^ (20 : ℕ) := one_le_pow₀ hkR
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hα₁ : (1 / 2 : ℝ) ≤ α := by rcases hα with rfl | rfl <;> norm_num
  have hα₂ : α ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  obtain ⟨_, _, _, hrlo, hrhi⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hrup : (r : ℝ) ≤ (k : ℝ) ^ (20 : ℕ) := hrhi.trans
    ((Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh₀])).trans_eq (Real.rpow_one _))
  have hrdown : (k : ℝ) ^ (39 / 2 : ℝ) ≤ r := by
    refine le_trans ?_ hrlo
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hkR)]
    apply Real.rpow_le_rpow_of_exponent_le hkR
    norm_num
    linarith only [hh₀']
  have hsK : (s : ℝ) * K = α * r := by
    have hlen : s * K = ℓ * k ^ 19 := by
      change ℓ / K * k ^ 19 * K = _
      rw [mul_right_comm, Nat.div_mul_cancel hd]
    exact (by exact_mod_cast hlen : (s : ℝ) * K = (ℓ : ℝ) * (k ^ 19 : ℕ)).trans hℓ
  have hlo : (k : ℝ) ^ (1 / 4 : ℝ) * (k ^ 19 : ℕ) ≤ s := by
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hK')).mp
    calc
      ((k : ℝ) ^ (1 / 4 : ℝ) * (k ^ 19 : ℕ)) * K =
          ((K : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) * (k ^ 19 : ℕ) := by ring
      _ ≤ ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) / 2) * (k ^ 19 : ℕ) := by
        have hK'' : (K : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) / 2 := by linarith only [hkpow]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hK'' (by positivity)).trans_eq (by ring)) (by positivity)
      _ = (k : ℝ) ^ (39 / 2 : ℝ) / 2 := by
        push_cast
        rw [← Real.rpow_add (zero_lt_one.trans_le hkR), mul_comm (_ / 2), ← mul_div_assoc,
          ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hkR)]
        norm_num
      _ ≤ α * r := by
        rw [div_eq_mul_inv, mul_comm, inv_eq_one_div]
        exact mul_le_mul hα₁ hrdown (by positivity) (by linarith only [hα₁])
      _ = (s : ℝ) * K := hsK.symm
  have hsr : (s : ℝ) ≤ r := calc
    (s : ℝ) ≤ s * K := le_mul_of_one_le_right (Nat.cast_nonneg _) hK'
    _ = α * r := hsK
    _ ≤ r := mul_le_of_le_one_left (Nat.cast_nonneg _) hα₂
  have hrs : (r : ℝ) ≤ 2 * K * s := by
    have h := mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    rw [← hsK] at h
    linarith only [h]
  exact ⟨hsK, hlo, hsr, hrs, hrup⟩

/-- The layer-end logarithmic cost is smaller than the short scale. -/
theorem old_layer_cost_le {μ : PtNorm 1} {t g Cp Bp k s : ℝ} (hg : 0 < g)
    (hk : 1 ≤ k) (hs : k ^ (1 / 4 : ℝ) * k ^ (19 : ℕ) ≤ s)
    (hlog : Cp * Real.log (k ^ (20 : ℕ)) ^ Bp ≤ g * k ^ (1 / 40 : ℝ))
    (hgrowth : g * (s / k ^ (19 : ℕ)) ^ (1 / 10 : ℝ) * scaleR μ (k ^ (19 : ℕ)) t ≤ scaleR μ s t) :
    Cp * Real.log (k ^ (20 : ℕ)) ^ Bp * scaleR μ (k ^ (19 : ℕ)) t ≤ scaleR μ s t := by
  have hk19 : 0 < k ^ (19 : ℕ) := by positivity
  have hrat := (le_div_iff₀ hk19).2 hs
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hk) _) hrat
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_mul (zero_le_one.trans hk),
    show (1 / 4 : ℝ) * (1 / 10) = 1 / 40 by norm_num] at hpow
  exact (mul_le_mul_of_nonneg_right (hlog.trans (mul_le_mul_of_nonneg_left hpow hg.le))
    (FPPLattice.Provider.scaleR_spec μ hk19 t).1.le).trans hgrowth

/-- The layer-end prefactor is eventually below any fixed positive multiple of a power of k. -/
theorem old_eventually_layer_prefactor {g Cp Bp : ℝ} (hg : 0 < g) (hCp : 0 < Cp) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Cp * Real.log ((k : ℝ) ^ (20 : ℕ)) ^ Bp ≤
      g * (k : ℝ) ^ (1 / 40 : ℝ) := by
  suffices he : ∀ᶠ x : ℝ in atTop, Cp * Real.log (x ^ (20 : ℕ)) ^ Bp ≤
      g * x ^ (1 / 40 : ℝ) by
    simpa only [pow_one] using ends_eventually_pow_nat (p := 1) (by decide) he
  filter_upwards [ends_eventually_log_rpow_le Bp (show (0 : ℝ) < 1 / 40 by norm_num)
    (show 0 < g / (Cp * (20 : ℝ) ^ Bp) by positivity), eventually_ge_atTop (1 : ℝ)] with x he hx
  rw [Real.log_pow, Real.mul_rpow (by norm_num) (Real.log_nonneg hx)]
  calc
    _ = (Real.log x ^ Bp) * (Cp * (20 : ℝ) ^ Bp) := by norm_num; ring
    _ ≤ ((g / (Cp * (20 : ℝ) ^ Bp)) * x ^ (1 / 40 : ℝ)) * (Cp * (20 : ℝ) ^ Bp) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by field_simp

end FPPCurvature
