/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Obstacle

/-!
# Condenser estimates for Sobolev levels
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology

/-- If every quasi continuous version of `v ∈ W^{1,p}_0(Ω)` on `Ω` equals the constant `c ≠ 0`
quasi everywhere on `E ⊆ Ω`, then `condenser Ω p E ≤ |c|^{-p} ‖Dv‖^p`. -/
theorem condenser_le_of_quasiEverywhere_eq_const {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp
    : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {E : Set (Fin n → ℝ)} (hEΩ : E ⊆ (Ω : Set (Fin n → ℝ))) (v : SobolevSpace Ω p)
    (hv : v ∈ zeroTraceSubspace Ω p) {c : ℝ} (hc : c ≠ 0)
    (hE : ∀ vt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt →
      vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value →
      QuasiEverywhereOn p E (fun x => vt x = c)) :
    Capacity.condenser Ω p E ≤ ENNReal.ofReal (|c|⁻¹ ^ p * ‖v.grad‖ ^ p) := by
  let w : zeroTraceSubspace Ω p := ⟨c⁻¹ • v, Submodule.smul_mem _ _ hv⟩
  obtain ⟨wExt, f, hwExt, hf, hfΩ, hfae⟩ := exists_quasiContinuous_zeroTrace_extension hn hp Ω w
  have hvt : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => c * f x) := fun ε hε => by
    obtain ⟨G, hG, hGc, hcont⟩ := hfΩ ε hε
    exact ⟨G, hG, hGc, continuousOn_const.mul hcont⟩
  have hvtae : (fun x => c * f x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := by
    have hs := Lp.coeFn_smul c⁻¹ v.value
    filter_upwards [hfae, hs] with x h1 h2
    have h3 : (w : SobolevSpace Ω p).value x = c⁻¹ * v.value x := by
      change (c⁻¹ • v.value) x = _
      rw [h2, Pi.smul_apply, smul_eq_mul]
    rw [h1, h3, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have h1 : QuasiEverywhereOn p E (fun x => 1 ≤ f x) := by
    refine isPolar_mono ?_ (hE _ hvt hvtae)
    rintro x ⟨hxE, hx⟩
    refine ⟨hxE, fun h => hx ?_⟩
    have h' : c * f x = c * 1 := by
      rw [mul_one]
      exact h
    exact (mul_left_cancel₀ hc h').ge
  refine (Capacity.condenser_le_of_qe_one hn hp Ω hΩ hEΩ w wExt hwExt hf h1).trans
    (le_of_eq ?_)
  congr 1
  change ‖c⁻¹ • v.grad‖ ^ p = _
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    Real.mul_rpow (inv_nonneg.2 (abs_nonneg c)) (norm_nonneg _)]

/-- A set where zero-trace tests attain levels of unbounded height with at most linear energy is
polar. -/
theorem isPolar_of_zeroTrace_levels {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {E : Set (Fin n → ℝ)} (hEΩ : E ⊆ (Ω : Set (Fin n → ℝ))) {ν M : ℝ} (hν : 0 < ν)
    (h : ∀ k : ℝ, 0 < k → ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤ k * M ∧
      ∃ c : ℝ, |c| = k ∧ ∀ vt : (Fin n → ℝ) → ℝ,
        IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt →
        vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value →
        QuasiEverywhereOn p E (fun x => vt x = c)) :
    IsPolar p E := by
  have hp0 : 0 < p := by linarith
  rw [← Capacity.condenser_eq_zero_iff hn hp Ω hΩ hEΩ]
  have hbound : ∀ k : ℝ, 0 < k →
      Capacity.condenser Ω p E ≤ ENNReal.ofReal (k ^ (-(p - 1)) * (M / ν)) := by
    intro k hk
    obtain ⟨v, hv, hen, c, hck, hE⟩ := h k hk
    have hc : c ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hck
      exact hk.ne hck
    refine (condenser_le_of_quasiEverywhere_eq_const hn hp Ω hΩ hEΩ v hv hc hE).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [hck, Lp_norm_rpow_eq_integral_len hp0]
    have hI : ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤ k * M / ν := by
      rw [le_div_iff₀ hν, mul_comm]
      exact hen
    have hkp : k⁻¹ ^ p * (k * M / ν) = k ^ (-(p - 1)) * (M / ν) := by
      rw [Real.inv_rpow hk.le, show -(p - 1) = 1 + -p by ring, Real.rpow_add hk, Real.rpow_one,
        Real.rpow_neg hk.le]
      ring
    calc k⁻¹ ^ p * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p
        ≤ k⁻¹ ^ p * (k * M / ν) :=
          mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (inv_nonneg.2 hk.le) p)
      _ = k ^ (-(p - 1)) * (M / ν) := hkp
  have hlim : Tendsto (fun k : ℝ => ENNReal.ofReal (k ^ (-(p - 1)) * (M / ν))) atTop
      (𝓝 (ENNReal.ofReal (0 * (M / ν)))) :=
    ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (by linarith)).mul_const _)
  rw [zero_mul, ENNReal.ofReal_zero] at hlim
  exact le_antisymm (ge_of_tendsto hlim
    (eventually_gt_atTop 0 |>.mono fun k hk => hbound k hk)) bot_le

end

end PLaplace

end
