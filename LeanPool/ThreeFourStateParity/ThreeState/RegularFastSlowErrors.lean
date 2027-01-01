/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowEstimate

public import Mathlib.Analysis.SpecificLimits.Normed

/-! # C.5 sequential damping for the actual fast–slow trajectories -/

@[expose] public section

noncomputable section
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

namespace C153.RegularFastSlow
open C153.RegularTwoState

/-- Once the actual trace makes Re γ tend to infinity, bounded slow data
force the literal fast state and slow correction to zero at each t>0.
The bounds on the data are only eventual and follow from regular limits. -/
theorem literal_fast_and_slow_errors_tendsto_zero
    (D : ℕ → ℂ) (C : ℕ → Mat) (U V : ℕ → Vec) (q₀ : ℕ → FullVec)
    (t M B H R₀ S₀ : ℝ) (ht : 0 < t)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hR₀ : 0 ≤ R₀) (hS₀ : 0 ≤ S₀)
    (hd : Tendsto (fun k => (fastCoeff (D k) (C k) (U k) (V k)).re) atTop atTop)
    (hdata : ∀ᶠ k in atTop, pivot (U k) (V k) ≠ 0 ∧
      ‖reduced (C k) (U k) (V k)‖ ≤ M ∧ fastCouplingBound (C k) (V k) ≤ B ∧
      slowCouplingBound (C k) (U k) (V k) ≤ H ∧
      ‖R (D k) (C k) (U k) (V k) (q₀ k) 0‖ ≤ R₀ ∧
      ‖S (D k) (C k) (U k) (V k) (q₀ k) 0‖ ≤ S₀) :
    Tendsto (fun k => R (D k) (C k) (U k) (V k) (q₀ k) t) atTop (𝓝 0) ∧
    Tendsto (fun k => S (D k) (C k) (U k) (V k) (q₀ k) t -
      NormedSpace.exp (t • reduced (C k) (U k) (V k)) *ᵥ
        S (D k) (C k) (U k) (V k) (q₀ k) 0) atTop (𝓝 0) := by
  let d := fun k => (fastCoeff (D k) (C k) (U k) (V k)).re
  let E := Real.exp (t*M)
  let Q := E^2*H
  let K := 2*(E*S₀+Q*R₀)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htD : Tendsto (fun k => d k*t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hd (b/t)] with k hk
    exact (div_le_iff₀ ht).mp hk
  have hInv : Tendsto (fun k => (d k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hd
  have hdec : Tendsto (fun k => Real.exp (-d k*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp htD
  have hbR : Tendsto (fun k => Real.exp (-d k*t)*R₀+B*K/d k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul, mul_zero, zero_add] using
      (hdec.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hInv)
  have hbS : Tendsto (fun k => Q*((R₀+t*(B*K))/d k)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.mul hInv)
  have hbounds : ∀ᶠ k in atTop,
      ‖R (D k) (C k) (U k) (V k) (q₀ k) t‖ ≤ Real.exp (-d k*t)*R₀+B*K/d k ∧
      ‖S (D k) (C k) (U k) (V k) (q₀ k) t -
        NormedSpace.exp (t • reduced (C k) (U k) (V k)) *ᵥ
          S (D k) (C k) (U k) (V k) (q₀ k) 0‖ ≤ Q*((R₀+t*(B*K))/d k) := by
    filter_upwards [hdata, tendsto_atTop.1 hd 1, tendsto_atTop.1 hd (2*(Q*t*B))]
      with k hdataₖ hd1 hdbig
    obtain ⟨ha, hG, hBk, hHk, hRk, hSk⟩ := hdataₖ
    let G := reduced (C k) (U k) (V k)
    let Bk := fastCouplingBound (C k) (V k)
    let Hk := slowCouplingBound (C k) (U k) (V k)
    let Ek := Real.exp (t*‖G‖)
    let Qk := Ek^2*Hk
    let X := R (D k) (C k) (U k) (V k) (q₀ k)
    let Y := S (D k) (C k) (U k) (V k) (q₀ k)
    let Kk := slowBound G t Hk (d k) (X 0) (Y 0)
    have hd0 : 0 < d k := (show (0 : ℝ) < 1 by norm_num).trans_le hd1
    have hEk : Ek ≤ E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG ht.le)
    have hEkn : 0 ≤ Ek := (Real.exp_pos _).le
    have hBkn : 0 ≤ Bk := fastCouplingBound_nonneg _ _
    have hHkn : 0 ≤ Hk := slowCouplingBound_nonneg _ _ _
    have hQkn : 0 ≤ Qk := mul_nonneg (sq_nonneg _) hHkn
    have hQk : Qk ≤ Q :=
      mul_le_mul (pow_le_pow_left₀ hEkn hEk 2) hHk hHkn (sq_nonneg _)
    have hQ0 : Qk*‖X 0‖ ≤ Q*R₀ := mul_le_mul hQk hRk (norm_nonneg _) hQ
    have hdiv : Qk*‖X 0‖/(d k) ≤ Q*R₀ := by
      apply (div_le_iff₀ hd0).2
      exact hQ0.trans (le_mul_of_one_le_right (mul_nonneg hQ hR₀) hd1)
    have hKk : Kk ≤ K := by
      unfold Kk K slowBound
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hEk hSk (norm_nonneg _) hE) hdiv) (by norm_num)
    have hKkn : 0 ≤ Kk := by unfold Kk slowBound; positivity
    have hBK : Bk*Kk ≤ B*K := mul_le_mul hBk hKk hKkn hB
    have hbig : 2*(Qk*t*Bk) ≤ d k :=
      (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hQk ht.le)
        hBk hBkn (mul_nonneg hQ ht.le)) (by norm_num)).trans hdbig
    obtain ⟨_, hFast, hSlow⟩ := literal_coupled_bounds (D k) (C k) (U k) (V k) (q₀ k) t
      ha ht.le hd0 hbig t ⟨ht.le, le_rfl⟩
    constructor
    · exact hFast.trans (add_le_add (mul_le_mul_of_nonneg_left hRk (Real.exp_pos _).le)
        (div_le_div_of_nonneg_right hBK hd0.le))
    · have hSmall : (‖X 0‖+t*(Bk*Kk))/d k ≤ (R₀+t*(B*K))/d k :=
        div_le_div_of_nonneg_right (add_le_add hRk (mul_le_mul_of_nonneg_left hBK ht.le)) hd0.le
      have hSn : 0 ≤ (‖X 0‖+t*(Bk*Kk))/d k := by positivity
      exact hSlow.trans (mul_le_mul hQk hSmall hSn hQ)
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hbounds.mono fun _ h => h.1) hbR
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hbounds.mono fun _ h => h.2) hbS

end C153.RegularFastSlow
