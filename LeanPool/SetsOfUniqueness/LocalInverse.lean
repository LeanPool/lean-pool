/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Oscillation

/-!
# Local inverses (PROOF.md, 6.3)

If `v` in the Wiener algebra does not vanish at `x₀`, some `w` in the algebra satisfies `w v = 1`
near `x₀`. Near `x₀` the function `v` is a constant plus an error of small norm (2.7), and the
geometric series inverts it. Removability (7.2) uses this to divide by `v`.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The inverse of `1 - q` for `wnorm q ≤ 1 / 2`, by the geometric series. -/
theorem local_inverse_geometric_aux (q : Wiener) (hq : wnorm q ≤ 1 / 2) :
    ∃ G : Wiener, ∀ x, ev G x * (1 - ev q x) = 1 := by
  obtain ⟨G, -, hG, -⟩ := exists_wiener_sum (fun j : ℕ => q ^ j) (fun j => (1 / 2 : ℝ) ^ j)
    summable_geometric_two fun j =>
      (wiener_wnorm_pow_aux q j).trans (pow_le_pow_left₀ (wnorm_nonneg q) hq j)
  refine ⟨G, fun x => ?_⟩
  have h1 : ‖ev q x‖ < 1 := ((norm_ev_le_wnorm q x).trans hq).trans_lt (by norm_num)
  have h2 := hG x
  simp only [wiener_ev_pow_aux] at h2
  rw [h2.unique (hasSum_geometric_of_norm_lt_one h1)]
  refine inv_mul_cancel₀ (sub_ne_zero.2 fun h => ?_)
  rw [← h, norm_one] at h1; exact lt_irrefl _ h1

/-- (6.3) A function of the Wiener algebra can be inverted locally: if `v(x₀) ≠ 0`, some `w` in the
algebra has `w v = 1` near `x₀`. -/
theorem local_inverse (v : Wiener) (x₀ : 𝕋) (h : ev v x₀ ≠ 0) :
    ∃ w : Wiener, ∀ᶠ x in 𝓝 x₀, ev w x * ev v x = 1 := by
  obtain ⟨t₀, -, rfl⟩ := exists_rep 0 x₀
  obtain ⟨C, -, hnear⟩ := exists_near
  have hc : 0 < ‖ev v (t₀ : 𝕋)‖ := norm_pos_iff.2 h
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ : ∃ ρ : ℝ, C * osc v ρ < ‖ev v (t₀ : 𝕋)‖ / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 := by
    have h1 := (tendsto_osc v).const_mul C
    rw [mul_zero] at h1
    exact ((h1.eventually (gt_mem_nhds (half_pos hc))).and
      (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨χ, -, hχ1, hχ2⟩ := hnear v t₀ ρ hρ2 hρ3
  obtain ⟨G, hG⟩ := local_inverse_geometric_aux
    ((-(ev v (t₀ : 𝕋))⁻¹) • (χ * (v - algebraMap ℂ Wiener (ev v (t₀ : 𝕋))))) (by
      rw [wnorm_smul, norm_neg, norm_inv, inv_mul_le_iff₀ hc]; linarith)
  refine ⟨(ev v (t₀ : 𝕋))⁻¹ • G, ?_⟩
  have hopen : IsOpen ((fun z : ℝ => (z : 𝕋)) '' Ioo (t₀ - ρ) (t₀ + ρ)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  filter_upwards [hopen.mem_nhds ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := hG (z : 𝕋)
  have h2 : ev (algebraMap ℂ Wiener (ev v (t₀ : 𝕋))) (z : 𝕋) = ev v (t₀ : 𝕋) := rfl
  rw [ev_smul, ev_mul, ev_sub, h2, hχ1 z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)] at h1
  rw [ev_smul]
  linear_combination h1 + ev G (z : 𝕋) * inv_mul_cancel₀ h

end Uniq
