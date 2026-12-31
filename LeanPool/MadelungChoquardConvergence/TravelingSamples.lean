/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.TravelingReference
public import LeanPool.MadelungChoquardConvergence.MovingWindow

/-! # Temporal regulator budgets for a translated reference -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19Core.CoarseGraining C19SchrodingerPoisson
open Stage1Native.SharedAction
noncomputable section

/-- Macroscopic offset associated with a directed C19 neighbor. -/
abbrev offsetVector (d : C19Neighbor) : MacroPoint :=
  fun j => (c19Coord j d : ℝ)

/-- The translated regulator of the standing profile is Lipschitz in
macroscopic time along any one of the declared C19 directions. -/
theorem regulator_translation_time_lipschitz {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (d : C19Neighbor) (k : ℝ)
    (hC : 0 ≤ C) (x : MacroPoint) (s t : ℝ) :
    |translatedProfile V (k • offsetVector d) t x -
      translatedProfile V (k • offsetVector d) s x| ≤ (C * |k|) * |t - s| := by
  let line := spatialLine V x d
  have hder (r : ℝ) : ‖deriv line r‖ ≤ C := by
    have hshift : spatialLine V (x + r • offsetVector d) d = fun q => line (q + r) := by
      funext q
      change V ((x + r • offsetVector d) + q • offsetVector d) = V (x + (q + r) • offsetVector d)
      rw [add_smul, add_comm (q • offsetVector d), add_assoc]
    have h := profile.firstRegulator (x + r • offsetVector d) d 0 (by simp)
    rw [hshift, deriv_comp_add_const, zero_add] at h
    rw [Real.norm_eq_abs]
    exact h.trans (div_le_self hC (by
      have hM : 0 ≤ macroTaxicab (x + r • offsetVector d) := by
        unfold macroTaxicab
        positivity
      have hQ : 1 ≤ 1 + macroTaxicab (x + r • offsetVector d) := by linarith
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hQ 2))
  have hdiff : Differentiable ℝ line := by
    apply (profile.regulatorSmooth.differentiable (by norm_num)).comp
    fun_prop
  have hLip := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => hdiff r) (fun r _ => hder r) (x := -s * k) (y := -t * k)
    (Set.mem_univ _) (Set.mem_univ _)
  have he (q : ℝ) : translatedProfile V (k • offsetVector d) q x = line (-q * k) := by
    unfold translatedProfile line spatialLine
    rw [smul_smul, neg_mul, neg_smul, sub_eq_add_neg]
  rw [he, he]
  rw [show -t * k - (-s * k) = -(t - s) * k by ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg] at hLip
  simpa only [mul_comm |t - s| |k|, ← mul_assoc] using hLip

/-- Scaled native regulator samples of a translated comparison potential. -/
def sampledMovingRegulator (h eps : ℝ) (V : MacroPoint → ℝ) (v : MacroPoint)
    (n : ℕ) : Profile CubicSite :=
  regulator (eps ^ 2) (fun i => translatedProfile V v ((n : ℝ) * (h * eps ^ 2)) (samplePoint eps i))

/-- First time differences of the moving χ samples suffice for the centered
work budgets at a fine timestep. No condition is imposed on how live χ
advances away from these comparison samples. -/
theorem sampled_regulator_temporal_budget {h eps K C : ℝ}
    (hh : 0 ≤ h) (he : 0 < eps) (hsmall : C * h * eps ≤ K)
    (V : MacroPoint → ℝ) (v : MacroPoint)
    (hLip : ∀ x s t, |translatedProfile V v t x - translatedProfile V v s x| ≤ C * |t - s|)
    (n : ℕ) (i : CubicSite) :
    let b := fun j l => sampledMovingRegulator h eps V v j l - 19
    ‖centeredAlignedIncrement 1 b n i‖ ≤ h * eps ^ 4 * C ∧
    ‖centeredAlignedMean 1 b n i - b (n + 1) i‖ ≤ eps ^ 3 * K := by
  intro b
  have ha (j : ℕ) : ‖b (j + 1) i - b j i‖ ≤ C * h * eps ^ 4 := by
    have hl := hLip (samplePoint eps i) ((j : ℝ) * (h * eps ^ 2)) ((↑(j + 1) : ℝ) * (h * eps ^ 2))
    have heq : (↑(j + 1) : ℝ) * (h * eps ^ 2) - (j : ℝ) * (h * eps ^ 2) = h * eps ^ 2 := by
      push_cast; ring
    rw [heq, abs_of_nonneg (mul_nonneg hh (sq_nonneg eps))] at hl
    have hb (m : ℕ) :
        b m i = ((eps ^ 2 * translatedProfile V v ((m : ℝ) * (h * eps ^ 2)) (samplePoint eps i) :
          ℝ) : ℂ) :=
          by
      unfold b sampledMovingRegulator regulator
      push_cast
      ring
    rw [hb, hb, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_nonneg (sq_nonneg eps)]
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg eps)).trans_eq (by ring)
  have h₀ := ha n
  have h₁ := ha (n + 1)
  have hs : C * h * eps ^ 4 ≤ eps ^ 3 * K := by
    have hstep := mul_le_mul_of_nonneg_right hsmall (pow_nonneg he.le 3)
    linarith only [show C * h * eps ^ 4 = C * h * eps * eps ^ 3 by ring, hstep]
  constructor
  · unfold centeredAlignedIncrement
    rw [star_one, one_mul, one_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := norm_add_le (b (n + 2) i - b (n + 1) i) (b (n + 1) i - b n i)
    rw [sub_add_sub_cancel] at h
    linarith only [h, h₀, h₁]
  · unfold centeredAlignedMean
    rw [star_one, one_mul, one_mul,
      show (b (n + 2) i + b n i) / 2 - b (n + 1) i =
        ((b (n + 2) i - b (n + 1) i) - (b (n + 1) i - b n i)) / 2 by ring,
      norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := norm_sub_le (b (n + 2) i - b (n + 1) i) (b (n + 1) i - b n i)
    linarith only [h, h₀, h₁, hs]

/-- The χ shift and centering parts of the moving budget for the concrete
translated standing profile, at a compatible fine timestep. -/
theorem traveling_regulator_temporal_parts {A V : MacroPoint → ℝ} {freq C h eps K : ℝ}
    (profile : StandingWeightedProfile A V freq C) (d : C19Neighbor) (k : ℝ)
    (hC : 0 ≤ C) (hh : 0 ≤ h) (he : 0 < eps) (hsmall : (C * |k|) * h * eps ≤ K)
    (n : ℕ) (i : CubicSite) :
    let b := fun j l => sampledMovingRegulator h eps V (k • offsetVector d) j l - 19
    ‖centeredAlignedIncrement 1 b n i‖ ≤ h * eps ^ 4 * (C * |k|) ∧
    ‖centeredAlignedMean 1 b n i - b (n + 1) i‖ ≤ eps ^ 3 * K :=
  sampled_regulator_temporal_budget hh he hsmall
    V (k • offsetVector d) (regulator_translation_time_lipschitz profile d k hC) n i

end
end C19Madelung
