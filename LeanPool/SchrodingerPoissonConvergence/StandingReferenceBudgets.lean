/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingWeightedCertificate
public import LeanPool.SchrodingerPoissonConvergence.StandingConvergence

/-! # One dilation gives every spatial input for the live standing theorem -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter Complex LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Scaling a native bond bound by the magnitude of a constant complex factor. -/
theorem bond_bound_scale {f : Profile CubicSite} {N : ℕ} {M : ℝ}
    (z : ℂ) (h : BondBound N f M) :
    BondBound N (fun i => z * f i) (‖z‖ * M) := by
  intro j
  have he (i : CubicSite) :
      edgeDifference infiniteC19 (fun i => z * f i) i j = z * edgeDifference infiniteC19 f i j := by
    unfold edgeDifference
    ring
  exact (h j).mul_const z |>.of_site_norm_le (fun i => by rw [he])

private theorem small_dilation_powers (b : ℝ) (h₁ : b ≤ 1) (h₀ : 0 < b) {n : ℕ}
    (hn : 1 ≤ n) : b ^ n ≤ b := by
  simpa only [pow_one] using pow_le_pow_of_le_one h₀.le h₁ hn

private theorem weighted_area_budget (A V : MacroPoint → ℝ) {freq C m : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) (hm₁ : m ≤ 1)
    (H : StandingWeightedProfile A V freq C) :
    let p := matter (m ^ 4) (realSample (m ^ 2) A)
    let c := regulator (m ^ 4) (fun i => V (samplePoint (m ^ 2) i))
    SpatialBound 3 (stencil infiniteC19 (fun i => c i * p i)) (6720 * C * m ^ 6) := by
  let e := m ^ 4
  let p := matter e (realSample (m ^ 2) A)
  let c := regulator e (fun i => V (samplePoint (m ^ 2) i))
  have he : 0 ≤ e := by positivity
  have hd (i : CubicSite) : 1 ≤ 1 + m ^ 2 * latticeTaxicab i :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (latticeTaxicab_nonneg i))
  let B := fun x => V x * A x
  let area := stencil infiniteC19 (fun i => c i * p i)
  have hSite (i : CubicSite) : ‖area i‖ ≤ 280 * C * m ^ 8 / (1 + m ^ 2 * latticeTaxicab i) ^ 2 := by
    let W := 1 + m ^ 2 * latticeTaxicab i
    let mA := scaledStencil infiniteC19 e (realSample (m ^ 2) A) i
    let mB := scaledStencil infiniteC19 e (realSample (m ^ 2) B) i
    have heNe : e ≠ 0 := by dsimp only [e]; positivity
    have hA := scaled_stencil_weighted (m ^ 2) C (sq_pos_of_pos hm) (pow_le_one₀ hm.le hm₁) hC
      A H.matterSmooth H.lapMatter H.fourthMatter i
    have hB := scaled_stencil_weighted (m ^ 2) C (sq_pos_of_pos hm) (pow_le_one₀ hm.le hm₁) hC
      B (H.regulatorSmooth.mul H.matterSmooth) H.lapProduct H.fourthProduct i
    have he₂ : (m ^ 2) ^ 2 = e := by dsimp only [e]; ring
    rw [he₂] at hA hB
    have hAw : ‖mA‖ ≤ 14 * C / W ^ 2 := hA.trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le (hd i)) _)
        (pow_le_pow_right₀ (hd i) (by decide)))
    have hBw : ‖mB‖ ≤ 14 * C / W ^ 2 := hB.trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le (hd i)) _)
        (pow_le_pow_right₀ (hd i) (by decide)))
    have hProduct : (fun i => c i * p i) =
        (fun i => (19 * (e : ℂ)) * realSample (m ^ 2) A i) +
        (fun i => (e : ℂ) ^ 2 * realSample (m ^ 2) B i) := by
      funext j
      simp only [c, p, regulator, matter, Pi.add_apply, realSample, B]
      push_cast
      ring
    let g₁ : Profile CubicSite := fun j => (19 * (e : ℂ)) * realSample (m ^ 2) A j
    let g₂ : Profile CubicSite := fun j => (e : ℂ) ^ 2 * realSample (m ^ 2) B j
    have hAreaEq : area i = 19 * (e : ℂ) ^ 2 * mA + (e : ℂ) ^ 3 * mB := calc
      area i = stencil infiniteC19 (fun j => g₁ j + g₂ j) i :=
        congrArg (fun F => stencil infiniteC19 F i) hProduct
      _ = stencil infiniteC19 g₁ i + stencil infiniteC19 g₂ i := stencil_add _ _ _ _
      _ = (19 * (e : ℂ)) * stencil infiniteC19 (realSample (m ^ 2) A) i +
          (e : ℂ) ^ 2 * stencil infiniteC19 (realSample (m ^ 2) B) i := by
        rw [show stencil infiniteC19 g₁ i = (19 * (e : ℂ)) * stencil infiniteC19 (realSample (m ^
          2) A) i
          from stencil_scale _ _ _ _, show stencil infiniteC19 g₂ i =
          (e : ℂ) ^ 2 * stencil infiniteC19 (realSample (m ^ 2) B) i from stencil_scale _ _ _ _]
      _ = _ := by
        rw [stencil_eq_scaled infiniteC19 heNe (realSample (m ^ 2) A) i,
          stencil_eq_scaled infiniteC19 heNe (realSample (m ^ 2) B) i]
        change (19 * (e : ℂ)) * ((e : ℂ) * mA) + (e : ℂ) ^ 2 * ((e : ℂ) * mB) = _
        ring
    rw [hAreaEq]
    have hN := norm_add_le (19 * (e : ℂ) ^ 2 * mA) ((e : ℂ) ^ 3 * mB)
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg he, show ‖(19 : ℂ)‖ = 19 by norm_num] at hN
    have he₁ : e ≤ 1 := pow_le_one₀ hm.le hm₁
    have hE₃ : e ^ 3 ≤ e ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg e) he₁
    calc
      _ ≤ _ := hN
      _ ≤ (19 * e ^ 2) * (14 * C / W ^ 2) + e ^ 2 * (14 * C / W ^ 2) := add_le_add
        (mul_le_mul_of_nonneg_left hAw (by positivity))
        (mul_le_mul hE₃ hBw (norm_nonneg _) (sq_nonneg _))
      _ = _ := by change _ = 280 * C * m ^ 8 / W ^ 2; dsimp only [e]; ring
  have hAreaN := spatial_bound_of_radial_sample m (280 * C * m ^ 8) hm hm₁ (by positivity)
    3 2 2 (by decide) (by decide) (by decide) area hSite
  have hmNe := hm.ne'
  have heq : 24 * (280 * C * m ^ 8) / m ^ 2 = 6720 * C * m ^ 6 := by
    field_simp [hmNe]
    ring
  rwa [heq] at hAreaN

theorem weighted_standing_reference_ready (A V : MacroPoint → ℝ) (freq C : ℝ)
    (hC : 0 ≤ C) (H : StandingWeightedProfile A V freq C) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ D ≥ 0,
      ∀ t h : ℝ, 0 < t → t ≤ 1 → h ≠ 0 →
        let m := b * t
        let p := matter (m ^ 4) (realSample (m ^ 2) A)
        let c := regulator (m ^ 4) (fun i => V (samplePoint (m ^ 2) i))
        let k := 361 + 38 * m ^ 4 * freq
        let z := standingRoot h k
        SpatialBound 3 p (t ^ 2 / 4864) ∧ SpatialBound 2 p 1 ∧
        (∀ i, ‖c i - 19‖ ≤ t ^ 4 / 1216) ∧
        Tendsto p cofinite (𝓝 0) ∧ Tendsto c cofinite (𝓝 19) ∧
        (0 ≤ centeredPhaseRateSq h k →
          ∀ n, SlowSpatialReference h (t ^ 2) (standingReference z p c) n (D * t ^ 9)) := by
  obtain ⟨K, hK, hSample⟩ := standing_samples_of_weighted_profile A V freq C hC H
  let b := 1 / (1 + 200000 * C)
  have hb : 0 < b := by positivity
  have hb₁ : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1 + 200000 * C)).mpr (by linarith)
  have hbC : C * b ≤ 1 / 200000 := by
    dsimp only [b]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 1 + 200000 * C)).mpr
    linarith
  have hCb (n : ℕ) (hn : 1 ≤ n) : C * b ^ n ≤ 1 / 200000 :=
    (mul_le_mul_of_nonneg_left (small_dilation_powers b hb₁ hb hn) hC).trans hbC
  refine ⟨b, hb, hb₁, 6 * K, by positivity, fun t h ht ht₁ hh => ?_⟩
  let m := b * t
  let e := m ^ 4
  let p := matter e (realSample (m ^ 2) A)
  let c := regulator e (fun i => V (samplePoint (m ^ 2) i))
  let u := fun i => c i - 19
  let k := 361 + 38 * m ^ 4 * freq
  let z := standingRoot h k
  have hm : 0 < m := mul_pos hb ht
  have hm₁ : m ≤ 1 := (mul_le_of_le_one_right hb.le ht₁).trans hb₁
  have he : 0 ≤ e := by positivity
  have hd (i : CubicSite) : 1 ≤ 1 + m ^ 2 * latticeTaxicab i :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (latticeTaxicab_nonneg i))
  have hu : u = fun i => (e : ℂ) * realSample (m ^ 2) V i := by
    funext i
    simp only [u, c, regulator, realSample]
    push_cast
    ring
  have hpAmp (i : CubicSite) : ‖p i‖ ≤ C * e / (1 + m ^ 2 * latticeTaxicab i) ^ 3 := by
    have hF := H.matterDecay (samplePoint (m ^ 2) i)
    rw [macroTaxicab, samplePoint_taxicab _ (sq_nonneg m)] at hF
    unfold p matter realSample
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_left hF he).trans_eq (by ring)
  have hcAmp (i : CubicSite) : ‖u i‖ ≤ C * e / (1 + m ^ 2 * latticeTaxicab i) := by
    have hF := H.regulatorDecay (samplePoint (m ^ 2) i)
    rw [macroTaxicab, samplePoint_taxicab _ (sq_nonneg m)] at hF
    rw [hu, norm_mul, realSample, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_left hF he).trans_eq (by ring)
  obtain ⟨hp₃, hp₂⟩ := standing_matter_sample_budgets t b C ht hb hm₁ hC p hpAmp
  have hc₆ := standing_regulator_sample_budget t b C ht hb hm₁ hC u hcAmp
  have hp₃' : SpatialBound 3 p (t ^ 2 / 4864) := hp₃.mono (by
    nlinarith only [mul_le_mul_of_nonneg_right (hCb 2 (by decide)) (sq_nonneg t)])
  have hp₂' : SpatialBound 2 p 1 := hp₂.mono (by
    have h := mul_le_mul_of_nonneg_right hbC ht.le
    linarith only [h, ht₁])
  have hc₆' : SpatialBound 6 u 1 := hc₆.mono (by
    have h := mul_le_mul_of_nonneg_right (hCb 3 (by decide)) (pow_nonneg ht.le 3)
    have ht₃ := pow_le_one₀ ht.le ht₁ (n := 3)
    linarith only [h, ht₃])
  have hAmp : C * e ≤ t ^ 4 / 1216 := by
    change C * (b * t) ^ 4 ≤ _
    rw [mul_pow, ← mul_assoc]
    calc
      _ ≤ (1 / 1216 : ℝ) * t ^ 4 := mul_le_mul_of_nonneg_right ((hCb 4 (by decide)).trans
        (by norm_num : (1 / 200000 : ℝ) ≤ 1 / 1216)) (pow_nonneg ht.le 4)
      _ = _ := by ring
  have hpPt (i : CubicSite) : ‖p i‖ ≤ t ^ 4 := by
    refine (hpAmp i).trans ((div_le_self (by positivity) (one_le_pow₀ (hd i))).trans ?_)
    linarith only [hAmp, pow_nonneg ht.le 4]
  have hcPt (i : CubicSite) : ‖u i‖ ≤ t ^ 4 / 1216 :=
    (hcAmp i).trans ((div_le_self (by positivity) (hd i)).trans hAmp)
  have hpFar := tendsto_of_radial_sample_decay (m ^ 2) (C * e) (sq_pos_of_pos hm) (by positivity)
    3 (by decide) p hpAmp
  have huFar := tendsto_of_radial_sample_decay (m ^ 2) (C * e) (sq_pos_of_pos hm) (by positivity)
    1 (by decide) u (by simpa only [pow_one] using hcAmp)
  have hcFar : Tendsto c cofinite (𝓝 19) := by
    simpa only [u, sub_add_cancel, zero_add] using huFar.add_const (19 : ℂ)
  refine ⟨hp₃', hp₂', hcPt, hpFar, hcFar, fun hStable n => ?_⟩
  let ref := standingReference z p c
  obtain ⟨hz, _⟩ := standing_root_laws h k hStable
  let phase := z ^ (n + 1)
  have hz₁ : ‖z‖ = 1 := hz
  have hPhaseNorm : ‖phase‖ = 1 := by simp [phase, hz₁]
  have hpMid : (ref (n + 1)).1 = fun i => phase * p i := rfl
  have hcMid : (ref (n + 1)).2 = c := rfl
  have hBonds (F : MacroPoint → ℝ) (hF : ContDiff ℝ 4 F)
      (hfirst : ∀ x j s, |s| ≤ 1 → |deriv (spatialLine F x j) s| ≤
        C / (1 + macroTaxicab x) ^ 2) : BondBound 3 (realSample (m ^ 2) F) (24 * C) := by
    apply sample_bond_third_radial m C hm hm₁ hC F (hF.of_le (by norm_num))
    intro i j s hs
    have h := hfirst (samplePoint (m ^ 2) i) j s (by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans (pow_le_one₀ hm.le hm₁))
    rwa [macroTaxicab, samplePoint_taxicab _ (sq_nonneg m)] at h
  have hBondCap : e * (24 * C) ≤ t ^ 4 := by
    change (b * t) ^ 4 * (24 * C) ≤ _
    rw [mul_pow]
    calc
      b ^ 4 * t ^ 4 * (24 * C) = (24 * (C * b ^ 4)) * t ^ 4 := by ring
      _ ≤ (1 : ℝ) * t ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith only [hCb 4 (by decide)]) (pow_nonneg ht.le 4)
      _ = _ := one_mul _
  have hpBond := bond_bound_scale (e : ℂ) (hBonds A H.matterSmooth H.firstMatter)
  have hcBond := bond_bound_scale (e : ℂ) (hBonds V H.regulatorSmooth H.firstRegulator)
  have hpB : BondBound 3 p (e * (24 * C)) := by
    change BondBound 3 (fun i => (e : ℂ) * realSample (m ^ 2) A i) _
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he] using hpBond
  have hcB : BondBound 3 u (e * (24 * C)) := by
    simpa only [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he] using hcBond
  have hArea : SpatialBound 3 (stencil infiniteC19 (fun i => c i * p i)) (t ^ 4) := by
    have h := weighted_area_budget A V hC hm hm₁ H
    apply h.mono
    change 6720 * C * (b * t) ^ 6 ≤ t ^ 4
    rw [mul_pow]
    have hT : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
    have hB : 6720 * C * b ^ 6 ≤ 1 := by linarith only [hCb 6 (by decide)]
    calc
      _ = (6720 * C * b ^ 6) * t ^ 6 := by ring
      _ ≤ 1 * t ^ 4 := mul_le_mul hB hT (pow_nonneg ht.le _) zero_le_one
      _ = _ := one_mul _
  obtain ⟨sample⟩ := hSample m hm hm₁
  obtain ⟨hdP, hdC⟩ := standing_defect_certificate h m K freq hh hm hK _ _ sample hStable n
  have hDCap : 6 * K * m ^ 9 ≤ 6 * K * t ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (mul_le_of_le_one_left ht.le hb₁) _)
      (by positivity)
  have hzArea : stencil infiniteC19 (fun i => (ref (n + 1)).2 i * (ref (n + 1)).1 i) =
      fun i => phase * stencil infiniteC19 (fun i => c i * p i) i := by
    funext i
    rw [hcMid, hpMid]
    have heq : (fun i => c i * (phase * p i)) = fun i => phase * (c i * p i) := by
      funext j
      ring
    rw [heq, stencil_scale]
  have hpM := hp₃'.mul_const phase
  have hpBmid := bond_bound_scale phase hpB
  have hpMidPt (i : CubicSite) : ‖(ref (n + 1)).1 i‖ ≤ t ^ 4 := by
    simpa only [hpMid, norm_mul, hPhaseNorm, one_mul] using hpPt i
  have heps₄ : (t ^ 2) ^ 2 = t ^ 4 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [heps₄] using hpMidPt
  · rw [hcMid, heps₄]
    exact fun i => (hcPt i).trans (by linarith only [pow_nonneg ht.le 4])
  · rw [hpMid, heps₄]
    exact fun j => (hpBmid j).mono (by simpa only [hPhaseNorm, one_mul] using hBondCap)
  · rw [hcMid, heps₄]
    exact fun j => (hcB j).mono hBondCap
  · rw [hzArea, heps₄]
    simpa only [hPhaseNorm, one_mul] using hArea.mul_const phase
  · rw [hpMid]
    apply hpM.mono
    rw [hPhaseNorm, one_mul]
    linarith only [sq_nonneg t]
  · rw [hcMid]
    exact hc₆'
  · exact hdP.mono hDCap
  · exact hdC.mono hDCap

end
end C19SchrodingerPoisson
