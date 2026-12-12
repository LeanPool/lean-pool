/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeT5StrongVector

/-! # The literal no-half Hellinger coefficient on the original fixed window -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace C173.RookPath
open Pathwise Hierarchy
open Call38 (pairStiffness)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

omit [IsProbabilityMeasure P] in
private theorem squared_norm_of_strong {Y : Type*} [MeasurableSpace Y]
    {I : Type*} {l : Filter I} {Q : Measure Y} {f : I → Y → ℝ} {q : Y → ℝ}
    (hq : MemLp q 2 Q) (hf : ∀ᶠ u in l, MemLp (f u) 2 Q)
    (hE : Tendsto (fun u ↦ ∫ y, (f u y - q y) ^ 2 ∂Q) l (𝓝 0)) :
    Tendsto (fun u ↦ ∫ y, (f u y) ^ 2 ∂Q) l (𝓝 (∫ y, (q y) ^ 2 ∂Q)) := by
  let Sq (g : Y → ℝ) := ∫ y, (g y) ^ 2 ∂Q
  have hSq (g : Y → ℝ) : 0 ≤ Sq g := integral_nonneg fun _ ↦ sq_nonneg _
  have hBound : ∀ᶠ u in l, dist (Real.sqrt (Sq (f u))) (Real.sqrt (Sq q)) ≤
      Real.sqrt (Sq (f u-q)) := by
    filter_upwards [hf] with u hu
    have hd := dist_norm_norm_le (hu.toLp (f u)) (hq.toLp q)
    rw [← hu.toLp_sub hq] at hd
    simp only [Lp.norm_toLp, C173.eLpNorm_two_eq_sqrt_integral_sq hu,
      C173.eLpNorm_two_eq_sqrt_integral_sq hq, C173.eLpNorm_two_eq_sqrt_integral_sq (hu.sub hq),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
    exact hd
  have hyv : Tendsto (fun u ↦ Real.sqrt (Sq (f u-q))) l (𝓝 0) := by
    have ht := (Real.continuous_sqrt.tendsto 0).comp hE
    change Tendsto (fun u ↦ Real.sqrt (Sq (f u-q))) l (𝓝 (Real.sqrt 0)) at ht
    rw [Real.sqrt_zero] at ht
    exact ht
  have ht : Tendsto (fun u ↦ Real.sqrt (Sq (f u))) l (𝓝 (Real.sqrt (Sq q))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hyv
      (Eventually.of_forall fun _ ↦ dist_nonneg) hBound
  simpa only [Real.sq_sqrt (hSq _)] using ht.pow 2

/-- Exact positive leading coefficient for the actual fixed-window
Rook--Shrikhande Hellinger law, with the manuscript no-half convention.
Native target families are only supplied for strictly positive coupling. -/
theorem actual_rook_shrikhande_path_hellinger_coefficient {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    let c := (∫ y, (q y) ^ 2 ∂Q)/4
    0 < c ∧ Tendsto (fun u ↦ hierarchySquaredHellinger Q
      (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily Q S' u) / u ^ 8)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 c) := by
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let q := nativePathFourth (H := H) R S
  obtain ⟨hq, hRootM, hRoot⟩ :=
    native_profile_strong_unshifted_fourth_contrast hα hκ hT R S hiR hiS hH R' S'
  let r (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q R' u).rnDeriv Q y).toReal
  let s (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q S' u).rnDeriv Q y).toReal
  let z (u : ℝ) (y : Call34.BrightPath H) := (u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))
  have hqM : MemLp (fun y ↦ q y/2) 2 Q := by
    simpa only [div_eq_inv_mul] using hq.const_mul (2 : ℝ)⁻¹
  have hzM : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, MemLp (z u) 2 Q := by
    filter_upwards [hRootM] with u hu
    have hr : MemLp (fun y ↦ z u y - q y / 2) 2 Q := hu
    have he : (fun y ↦ z u y-q y/2) + (fun y ↦ q y/2) = z u := by
      funext y
      change (z u y-q y/2) + q y/2 = z u y
      ring
    rw [← he]
    exact hr.add hqM
  have ht := squared_norm_of_strong hqM hzM hRoot
  have hqscale : (∫ y, (q y/2) ^ 2 ∂Q) = (∫ y, (q y) ^ 2 ∂Q)/4 := by
    simp only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, integral_div]
  rw [hqscale] at ht
  have hZ (u : ℝ) : (∫ y, (z u y) ^ 2 ∂Q) =
      hierarchySquaredHellinger Q (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily
        Q S' u)/u ^ 8 := by
    unfold z hierarchySquaredHellinger
    have hpow : ((u ^ 4)⁻¹) ^ 2 = (u ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
    simp only [mul_pow, hpow, integral_const_mul, div_eq_inv_mul, r, s]
  have hLim := ht.congr' (Eventually.of_forall hZ)
  refine ⟨?_, hLim⟩
  obtain ⟨Δ, c, hΔ, hc, hL⟩ := actual_rook_shrikhande_path_hellinger_lower (M := M) (M' := M')
    hα hκ hT R S hiR hiS hH
  have hlow : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      c ≤ hierarchySquaredHellinger Q (positiveWindowLawFamily Q R' u)
        (positiveWindowLawFamily Q S' u)/u ^ 8 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_le_nhds hΔ).filter_mono nhdsWithin_le_nhds] with u hu hU
    have hu' : 0 < u := hu
    rw [le_div_iff₀ (pow_pos hu' 8), positiveWindowLawFamily_pos Q R' hu',
      positiveWindowLawFamily_pos Q S' hu']
    exact hL u hu' hU (R' u hu') (S' u hu')
  exact hc.trans_le (ge_of_tendsto hLim hlow)

end C173.RookPath
