/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.FiniteHorizonInvariant

/-! # One outgoing link at the Schrödinger–Poisson scaling -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter LeanDirac Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Spatial reference data at the native middle layer. The matter l³ scale
    is `eps`, as expected for matter of size `eps²` over an `eps⁻³` volume. -/
structure SlowSpatialReference (h eps : ℝ) (ref : History) (n : ℕ) (D : ℝ) : Prop where
  matterPointwise : ∀ i, ‖(ref (n + 1)).1 i‖ ≤ eps ^ 2
  regulatorPointwise : ∀ i, ‖(ref (n + 1)).2 i - 19‖ ≤ eps ^ 2
  matterBonds : BondBound 3 (ref (n + 1)).1 (eps ^ 2)
  regulatorBonds : BondBound 3 (fun i => (ref (n + 1)).2 i - 19) (eps ^ 2)
  area : SpatialBound 3 (stencil infiniteC19 (fun i => (ref (n + 1)).2 i * (ref (n + 1)).1 i))
    (eps ^ 2)
  matterThird : SpatialBound 3 (ref (n + 1)).1 eps
  regulatorSixth : SpatialBound 6 (fun i => (ref (n + 1)).2 i - 19) 1
  matterDefect : SpatialBound 2 (fun i => matterStepDefect h ref n i / (h : ℂ) ^ 2) D
  regulatorDefect : SpatialBound 2 (fun i => regulatorStepDefect h ref n i / (h : ℂ) ^ 2) D

private theorem slow_increment_budgets (h eps K D : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1)
    (he : 0 < eps) (he₁ : eps ≤ 1) (hK : 0 ≤ K) (hKs : 15 * K ≤ eps ^ 2) (hD : D ≤ eps ^ 2 * K) :
    let P := eps ^ 2
    let U := 2 * K / eps
    let S := 15 * K
    2 * h * K + h ^ 2 * (240 * K) + h ^ 2 * (38 * (2 * P * U + eps * S) + (22 * P * S + (11 * P ^
      2 * U + 3 * P * (eps * S))) + D) ≤ 1400 * h * K ∧
    2 * h * K + h ^ 2 * (240 * K) + h ^ 2 * (57 * P * U + (7 * P * S + (6 * P ^ 2 * U + P * (eps *
      S))) +
      20 * P ^ 2 * (1 ^ 2 * S + S ^ 2 * S) + D) ≤ 1400 * h * K := by
  intro P U S
  have hP₁ : P ≤ 1 := by dsimp only [P]; simpa using pow_le_pow_left₀ he.le he₁ 2
  have hPε : P ≤ eps := by dsimp only [P]; rw [pow_two]; exact mul_le_of_le_one_right he.le he₁
  have hP₀ : 0 ≤ P := sq_nonneg eps
  have hU₀ : 0 ≤ U := by dsimp only [U]; positivity
  have hS₀ : 0 ≤ S := by dsimp only [S]; positivity
  have hPU : P * U ≤ 2 * K := by
    refine (mul_le_mul_of_nonneg_right hPε hU₀).trans_eq ?_
    dsimp only [U]
    field_simp [he.ne']
  have hP2U : P ^ 2 * U ≤ 2 * K := by
    rw [show P ^ 2 * U = (P * U) * P by ring]
    exact (mul_le_of_le_one_right (mul_nonneg hP₀ hU₀) hP₁).trans hPU
  have hPS : P * S ≤ S := mul_le_of_le_one_left hS₀ hP₁
  have hεS : eps * S ≤ S := mul_le_of_le_one_left hS₀ he₁
  have hPεS : P * (eps * S) ≤ S :=
    (mul_le_of_le_one_left (mul_nonneg he.le hS₀) hP₁).trans hεS
  have hS₁ : S ≤ 1 := hKs.trans hP₁
  have hS3 : S ^ 2 * S ≤ S := by
    have ht : S ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hS₀ hS₁ 2
    exact mul_le_of_le_one_left hS₀ ht
  have hP2 : P ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hP₀ hP₁ 2
  have hwell : P ^ 2 * (1 ^ 2 * S + S ^ 2 * S) ≤ 2 * S := by
    refine (mul_le_of_le_one_left (by positivity) hP2).trans ?_
    norm_num
    linarith only [hS3]
  have hDc : D ≤ K := hD.trans (mul_le_of_le_one_left hK hP₁)
  have hm : 240 * K + (38 * (2 * P * U + eps * S) + (22 * P * S + (11 * P ^ 2 * U + 3 * P * (eps *
    S))) + D) ≤ 1360 * K := by
    have hS : S = 15 * K := rfl
    nlinarith only [hPU, hP2U, hPS, hεS, hPεS, hDc, hS]
  have hc : 240 * K + (57 * P * U + (7 * P * S + (6 * P ^ 2 * U + P * (eps * S))) +
      20 * P ^ 2 * (1 ^ 2 * S + S ^ 2 * S) + D) ≤ 1360 * K := by
    have hS : S = 15 * K := rfl
    nlinarith only [hPU, hP2U, hPS, hPεS, hwell, hDc, hS, hK]
  have hh₂ : h ^ 2 ≤ h := by rw [pow_two]; exact mul_le_of_le_one_right hh.le hh₁
  have hcap := mul_le_mul_of_nonneg_right hh₂ (show 0 ≤ 1360 * K by positivity)
  have hK₀ : 0 ≤ h * K := mul_nonneg hh.le hK
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg h)
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg h)
  exact ⟨by nlinarith only [hm', hcap, hK₀], by nlinarith only [hc', hcap, hK₀]⟩

/-- The exact native step re-enters the spatial energy class at the intended
    scaling with a constant independent of resolution. The output includes
    the weak-field bound needed by the next coercivity application. -/
theorem slow_outgoing_admissible (h eps : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (hh : 0 < h) (hh₁ : h ≤ 1) (he : 0 < eps) (he₁ : eps ≤ 1)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) {K D : ℝ}
    (hK : 0 < K) (hKs : K ≤ eps ^ 2 / 2000000) (hD : D ≤ eps ^ 2 * K)
    (href : SlowSpatialReference h eps ref n D)
    (hcNext : ∀ i, ‖(ref (n + 2)).2 i - 19‖ ≤ eps ^ 2 / 1216) :
    let live := polarizedHistory h p0 c0 p1 c1
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    IncomingEnergyBounds h eps z u v n K →
    Tendsto (u (n + 1)) cofinite (𝓝 0) → Tendsto (v (n + 1)) cofinite (𝓝 0) →
    Tendsto (u (n + 2)) cofinite (𝓝 0) → Tendsto (v (n + 2)) cofinite (𝓝 0) →
    IncomingEnergyBounds h eps z u v (n + 1) (14010 * K) ∧
    (∀ i, ‖(live (n + 2)).2 i - 19‖ ≤ eps ^ 2 / 608) := by
  intro live u v hin hfu hfv hnfu hnfv
  have hP₁ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hsmall : 15 * K ≤ eps ^ 2 := by nlinarith only [hKs, sq_nonneg eps]
  have hArea : SpatialBound 3 (stencil infiniteC19
      (fun i => (19 + ((ref (n + 1)).2 i - 19)) * (ref (n + 1)).1 i)) (eps ^ 2) := by
    have heq (i : CubicSite) : 19 + ((ref (n + 1)).2 i - 19) = (ref (n + 1)).2 i := by ring
    simp only [heq]
    exact href.area
  obtain ⟨hp, hc, _⟩ := live_outgoing_from_reference h eps z mu carrier p0 c0 p1 c1 ref n
    (K := K) (P := eps ^ 2) (A := eps) (B := 1) (Dp := D) (Dc := D)
    hh hK hsmall hP₁ he zero_lt_one hin href.matterPointwise href.regulatorPointwise
      href.matterBonds
    href.regulatorBonds hArea href.matterThird href.regulatorSixth hfu hfv href.matterDefect
      href.regulatorDefect
  obtain ⟨hpm, hcm⟩ := slow_increment_budgets h eps K D hh hh₁ he he₁ hK.le hsmall hD
  have hψ : SpatialBound 2 (fun i => u (n + 2) i - z * u (n + 1) i) (h * 1400 * K) := hp.mono (by
    linarith only [hpm])
  have hχ : SpatialBound 2 (fun i => v (n + 2) i - v (n + 1) i) (h * 1400 * K) := hc.mono (by
    linarith only [hcm])
  refine ⟨?_, ?_⟩
  · have ht := incoming_bounds_of_outgoing_increments h eps z u v n hh hh₁ he he₁ carrier.unit hK.le
      (by norm_num : (0 : ℝ) ≤ 1400) hin hψ hχ hnfu hnfv
    norm_num at ht
    exact ht
  · intro i
    have hm := hin.regulatorSixth.site_le (by decide) i
    have hm' := hχ.site_le (by decide) i
    have hdiff : ‖v (n + 2) i‖ ≤ 15 * K + h * 1400 * K := by
      rw [show v (n + 2) i = v (n + 1) i + (v (n + 2) i - v (n + 1) i) by ring]
      exact (norm_add_le _ _).trans (add_le_add hm hm')
    have heq : (live (n + 2)).2 i - 19 = v (n + 2) i + ((ref (n + 2)).2 i - 19) := by
      dsimp only [v]
      ring
    rw [heq]
    have ht := mul_le_mul_of_nonneg_right hh₁ (show 0 ≤ 1400 * K by positivity)
    exact (norm_add_le _ _).trans ((add_le_add hdiff (hcNext i)).trans (by
      nlinarith only [ht, hKs, sq_nonneg eps]))

end
end C19SchrodingerPoisson
