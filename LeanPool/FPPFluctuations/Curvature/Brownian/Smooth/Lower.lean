/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Localization
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Central
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.CompactCost
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Covariance
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Directions
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Forcing
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Crossing
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.MeasureTheory.Function.L2Space

/-! The covariance with the central Gaussian direction gives a uniform positive curvature. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal BigOperators

private theorem smooth_abs_le_one_add_sq (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
  nlinarith only [sq_nonneg (|a| - 1 / 2), sq_abs a]

private theorem smooth_abs_integral_le_one_add_sq {Ω : Type*} [MeasurableSpace Ω]
    (G : Measure Ω) [IsProbabilityMeasure G] (f : Ω → ℝ) (hf : Measurable f)
    (hi : Integrable (fun z => f z ^ 2) G) :
    Integrable (fun z => |f z|) G ∧ (∫ z, |f z| ∂G) ≤ 1 + ∫ z, f z ^ 2 ∂G := by
  have ha := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi).integrable
    (by norm_num) |>.abs
  refine ⟨ha, ?_⟩
  have h := integral_mono ha ((integrable_const (1 : ℝ)).add hi)
    (fun z => smooth_abs_le_one_add_sq (f z))
  change ∫ z, |f z| ∂G ≤ ∫ z, (1 + f z ^ 2) ∂G at h
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h
  exact h

private theorem smooth_endpoint_abs_moment (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n K : ℕ) (t : ℝ) {x σ Cσ W E : ℝ} (hW' : 0 < W) (hWK : W ≤ K)
    (hx : |x| ≤ 1) (hσ : 0 < σ) (hσC : σ ≤ Cσ) (i : ℤ) (hi : |(i : ℝ)| ≤ W)
    (hci : Integrable (fun ω => |costField μ n t ω i|) P)
    (hce : (∫ ω, |costField μ n t ω i| ∂P) ≤ E) :
    let v := Real.toNNReal (σ ^ 2 / W)
    let G := P.prod (gaussIncrLaw (GridEdge K) v)
    let V (z : Config 1 × (GridEdge K → ℝ)) (y : ℝ) :=
      x * y + (-costField μ n t z.1 (round (y * W)) + gridWalk z.2 (round (y * W)))
    Integrable (fun z => |V z ((i : ℝ) / W)|) G ∧
      (∫ z, |V z ((i : ℝ) / W)| ∂G) ≤ 2 + E + Cσ ^ 2 := by
  intro v G V
  have hVa (y : ℝ) : Measurable (fun z => |V z y|) :=
    continuous_abs.measurable.comp (measurable_const.add
      (((loc_measurable_costField μ n t _).neg.comp measurable_fst).add
        ((measurable_gridWalk _).comp measurable_snd)))
  have hiK : |i| ≤ (K : ℤ) := by exact_mod_cast hi.trans hWK
  have hj : |(i : ℝ) / W| ≤ 1 := by rw [abs_div, abs_of_pos hW', div_le_one hW']; exact hi
  have htilt : |x * ((i : ℝ) / W)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hj (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hWalkLaw := (hasLaw_gridWalk K v i hiK).comp
    (measurePreserving_snd (μ := P) (ν := gaussIncrLaw (GridEdge K) v)).hasLaw
  obtain ⟨hwi, hwe⟩ := smooth_abs_moment_centered_gaussian hWalkLaw
  have hiv : (((i.natAbs : ℝ≥0) * v : ℝ≥0) : ℝ) ≤ Cσ ^ 2 := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hi (show 0 ≤ σ ^ 2 / W by positivity)
    rw [show W * (σ ^ 2 / W) = σ ^ 2 by field_simp] at h
    rw [NNReal.coe_natCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact h.trans (pow_le_pow_left₀ hσ.le hσC 2)
  have hc₁ := (measurePreserving_fst (μ := P) (ν := gaussIncrLaw (GridEdge K) v)).hasLaw
  have hci' : Integrable (fun z => |costField μ n t z.1 i|) G := hc₁.integrable_comp hci
  have hce' : (∫ z, |costField μ n t z.1 i| ∂G) ≤ E :=
    (hc₁.integral_comp hci.aestronglyMeasurable).trans_le hce
  have hle (z : Config 1 × (GridEdge K → ℝ)) :
      |V z ((i : ℝ) / W)| ≤ 1 + |costField μ n t z.1 i| + |gridWalk z.2 i| := by
    dsimp only [V]
    rw [smooth_round_gridSite hW']
    calc
      _ ≤ |x * ((i : ℝ) / W)| + (|-costField μ n t z.1 i| + |gridWalk z.2 i|) :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ _ := by rw [abs_neg]; linarith only [htilt]
  have hsum : Integrable (fun z => 1 + |costField μ n t z.1 i| + |gridWalk z.2 i|) G :=
    ((integrable_const (1 : ℝ)).add hci').add hwi
  have hi' := hsum.mono' (hVa _).aestronglyMeasurable (Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_abs] using hle z)
  refine ⟨hi', (integral_mono hi' hsum hle).trans ?_⟩
  have hwi' : Integrable (fun z : Config 1 × (GridEdge K → ℝ) => |gridWalk z.2 i|) G := hwi
  have he := integral_add ((integrable_const (1 : ℝ)).add hci') hwi'
  simp only [Pi.add_apply] at he
  rw [he, integral_add (integrable_const _) hci', integral_const, probReal_univ, one_smul]
  have hwe' : (∫ z, |gridWalk z.2 i| ∂G) ≤ 1 + (((i.natAbs : ℝ≥0) * v : ℝ≥0) : ℝ) := hwe
  linarith only [hce', hwe', hiv]

theorem smooth_jGauss_lower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (cσ Cσ : ℝ) (hcσ : 0 < cσ) (hcC : cσ ≤ Cσ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ σ : ℝ, cσ ≤ σ → σ ≤ Cσ → ∀ R : ℝ, 2 ≤ R →
        ∀ x : ℝ, |x| ≤ 1 → c ≤ iteratedDeriv 2 (jGauss μ P (k ^ 20) t σ R) x := by
  have hCσ := hcσ.trans_le hcC
  obtain ⟨C, _, _, hC, _, _, k₀, hk₀, hmom⟩ :=
    smooth_gaussMaximum_moments F hU P hP μ hμ Cσ hCσ
  obtain ⟨E, hE, hcost⟩ := smooth_costField_compact_moment F hU P hP μ hμ
  let B : ℝ := 1 + C + 2 * (2 + E + Cσ ^ 2) + (1 + Cσ ^ 2)
  let δ : ℝ := cσ / 8
  let M : ℝ := (4 * B + 1) / δ
  let q : ℝ := 2 * M * ((gaussianReal 0 1).real (Ici M)) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hq : 0 < q := by
    dsimp only [q]
    exact mul_pos (mul_pos (by norm_num) hM) (sq_pos_of_pos (smooth_gaussian_tail_real_pos M))
  have hMd : 2 * (2 * B) < M * δ := by
    dsimp only [M]
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith
  refine ⟨q / (2 * Cσ), by positivity, k₀, ?_⟩
  intro k hk t ht σ hσ₀ hσC R hR x hx
  let n : ℕ := k ^ 20
  let W := scaleW μ n t
  let K := ⌈R * W⌉₊
  let v := Real.toNNReal (σ ^ 2 / W)
  let G := P.prod (gaussIncrLaw (GridEdge K) v)
  let L : ℕ := ⌊W⌋₊
  let Q := Real.sqrt (2 * (L : ℝ))
  have hσ := hcσ.trans_le hσ₀
  obtain ⟨hW, hm⟩ := hmom k hk t ht
  change 4 ≤ W at hW
  have hW' : 0 < W := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hK : R * W ≤ (K : ℝ) := Nat.le_ceil _
  have hWK : W ≤ (K : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hR₁ hW'.le
    rw [one_mul] at h
    exact h.trans hK
  have hL : (L : ℝ) ≤ W := Nat.floor_le hW'.le
  have hLK : L ≤ K := by exact_mod_cast hL.trans hWK
  have hK₁ : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
  have hn : 2 ≤ n := (hk₀.trans hk).trans (Nat.le_self_pow (by decide : 20 ≠ 0) k)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv
  obtain ⟨hQ, _, _, _, hfactor, hvar, hwalk⟩ := smooth_centralBounds hW hLK hσ
  let f (ω : Config 1) (i : ℤ) := -costField μ n t ω i
  have hf (i : ℤ) : Measurable fun ω => f ω i := (loc_measurable_costField μ n t i).neg
  let s := smoothGridSites W R
  let hs := smooth_gridSites_nonempty (mul_nonneg hR₀ hW'.le)
  let D := smoothGaussMaximum (K := K) μ n t hR₀ hW'.le x
  let U := smoothGridArgmax (K := K) W R f x
  let w := smoothCentralDirection K W
  let p : ℝ := (L : ℝ) / W
  let m : ℝ := -(L : ℝ) / W
  let V (z : Config 1 × (GridEdge K → ℝ)) (y : ℝ) :=
    x * y + (f z.1 (round (y * W)) + gridWalk z.2 (round (y * W)))
  let V₀ (z : Config 1 × (GridEdge K → ℝ)) (y : ℝ) :=
    x * y + (f z.1 (round (y * W)) +
      gridWalk (smoothGaussianResidual w z.2) (round (y * W)))
  let a (y : ℝ) := Real.sqrt v * gridWalk w (round (y * W))
  let Y (z : Config 1 × (GridEdge K → ℝ)) :=
    |((L : ℝ) / Q) * smoothGaussianDot w z.2|
  have hw := smooth_centralDirection_unit hW hLK
  have hp : p ∈ s := (smooth_centralSites_mem hW hR).1
  have hminus : m ∈ s := (smooth_centralSites_mem hW hR).2
  have hx₂ : |x| ≤ 2 := hx.trans (by norm_num)
  obtain ⟨hDi, hDv, _⟩ := hm σ hσ hσC K hK₁ x hx₂ R hR₁
  have hDmeas := smooth_measurable_gaussMaximum (K := K) μ n t hR₀ hW'.le x
  obtain ⟨hDa, hD⟩ := smooth_abs_integral_le_one_add_sq G D hDmeas hDi
  have hDV : (∫ z, |D z| ∂G) ≤ 1 + C := hD.trans (add_le_add_right hDv 1)
  have hYmeas : Measurable Y := continuous_abs.measurable.comp
    (measurable_const.mul ((smooth_measurable_gaussianDot w).comp measurable_snd))
  have hYlaw := gaussianReal_const_mul
    ((smooth_hasLaw_gaussianDot v w hw).comp
      (measurePreserving_snd (μ := P) (ν := gaussIncrLaw (GridEdge K) v)).hasLaw) ((L : ℝ) / Q)
  rw [mul_zero] at hYlaw
  obtain ⟨hYa, hY⟩ := smooth_abs_moment_centered_gaussian hYlaw
  have hYV : (∫ z, Y z ∂G) ≤ 1 + Cσ ^ 2 :=
    hY.trans (add_le_add_right (hvar.trans (pow_le_pow_left₀ hσ.le hσC 2)) 1)
  have hVa (y : ℝ) : Measurable (fun z => |V z y|) :=
    continuous_abs.measurable.comp (measurable_const.add (((hf _).comp measurable_fst).add
      ((measurable_gridWalk _).comp measurable_snd)))
  have hEnd (i : ℤ) (hi : |(i : ℝ)| ≤ W) :=
    smooth_endpoint_abs_moment P μ n K t hW' hWK hx hσ hσC i hi
      (hcost n hn t ht (by linarith) i hi).1 (hcost n hn t ht (by linarith) i hi).2
  have hL₀ : (0 : ℝ) ≤ L := by positivity
  obtain ⟨hpa, hpe⟩ := hEnd (L : ℤ)
    (by simpa only [Int.cast_natCast, abs_of_nonneg hL₀] using hL)
  obtain ⟨hma, hme⟩ := hEnd (-(L : ℤ))
    (by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hL₀] using hL)
  rw [Int.cast_natCast] at hpa hpe
  rw [Int.cast_neg, Int.cast_natCast] at hma hme
  have hYa' : Integrable Y G := hYa
  let T (z : Config 1 × (GridEdge K → ℝ)) := |D z| + |V z p| + |V z m| + Y z
  have hT : Measurable T := (((continuous_abs.measurable.comp hDmeas).add (hVa p)).add
    (hVa m)).add hYmeas
  have hTi : Integrable T G := ((hDa.add hpa).add hma).add hYa'
  have hTe : (∫ z, T z ∂G) ≤ B := by
    have h₁ := integral_add ((hDa.add hpa).add hma) hYa'
    have h₂ := integral_add (hDa.add hpa) hma
    have h₃ := integral_add hDa hpa
    simp only [Pi.add_apply] at h₁ h₂
    dsimp only [T, p, m]
    rw [h₁, h₂, h₃]
    dsimp only [B]
    linarith only [hDV, hpe, hme, hYV]
  let A := {z | T z ≤ 2 * B}
  have hA : MeasurableSet A := measurableSet_le hT measurable_const
  have hAhalf : 1 / 2 ≤ G.real A :=
    smooth_half_measure_good G T hT hTi (by intro z; dsimp [T, Y]; positivity) B hB hTe
  have hYbound (z : Config 1 × (GridEdge K → ℝ)) (y : ℝ) : |V₀ z y - V z y| ≤ Y z := by
    have he : V₀ z y - V z y = -(smoothGaussianDot w z.2 * gridWalk w (round (y * W))) := by
      dsimp only [V₀, V, smoothGaussianResidual]
      rw [smooth_gridWalk_sub, gridWalk_smul]
      ring
    rw [he, abs_neg, abs_mul]
    dsimp only [Y]
    rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) hQ.le), mul_comm ((L : ℝ) / Q)]
    exact mul_le_mul_of_nonneg_left (hwalk _) (abs_nonneg _)
  have hg (z : Config 1 × (GridEdge K → ℝ)) (hz : z ∈ A) :
      (∀ y ∈ s, V₀ z y ≤ 2 * B) ∧ - (2 * B) ≤ V₀ z p ∧ - (2 * B) ≤ V₀ z m := by
    change T z ≤ 2 * B at hz
    dsimp only [T] at hz
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hmax : V z y ≤ D z := Finset.le_sup' (V z) hy
      linarith only [hmax, le_abs_self (D z), abs_nonneg (V z p), abs_nonneg (V z m),
        le_abs_self (V₀ z y - V z y), hYbound z y, hz]
    · linarith only [neg_abs_le (V z p), neg_abs_le (V₀ z p - V z p), hYbound z p,
        abs_nonneg (D z), abs_nonneg (V z m), hz]
    · linarith only [neg_abs_le (V z m), neg_abs_le (V₀ z m - V z m), hYbound z m,
        abs_nonneg (D z), abs_nonneg (V z p), hz]
  have hgap (y : ℝ) (hy : y ∈ s) :
      (y ≤ 1 / 2 → δ ≤ a p - a y) ∧ (-1 / 2 ≤ y → δ ≤ a y - a m) := by
    obtain ⟨hplus, hminus'⟩ := smooth_central_gaps hW hLK hσ hR y hy
    have hδσ : δ ≤ σ / 8 := div_le_div_of_nonneg_right hσ₀ (by norm_num)
    exact ⟨fun h => hδσ.trans (hplus h), fun h => hδσ.trans (hminus' h)⟩
  have hCov := smooth_grid_covariance_lower P hW' hR₀ v f hf x w hw
    (smooth_centralDirection_nonneg K W) A hA M hM.le
    (fun z hz g h => by
      rw [smooth_gridArgmax_restore_eq]
      exact smooth_argmax_forced_right s hs hδ hMd hp (hg z hz).1 (hg z hz).2.1
        (fun y hy => (hgap y hy).1) h)
    (fun z hz g h => by
      rw [smooth_gridArgmax_restore_eq]
      exact smooth_argmax_forced_left s hs hδ hMd hminus (hg z hz).1 (hg z hz).2.2
        (fun y hy => (hgap y hy).2) h)
  let wout (j : GridEdge K) := 1 - smoothCentralEdges L j
  have hwout (j : GridEdge K) : 0 ≤ wout j := sub_nonneg.mpr (smooth_centralEdges_le_one _ _)
  have hCovout := smooth_grid_covariance_nonneg P hW' hR₀ v f hf x wout hwout
  have hScore (ξ : GridEdge K → ℝ) :
      smoothGridScore W v ξ = (Q * smoothGaussianDot w ξ + smoothGaussianDot wout ξ) / (W * (v :
        ℝ)) := by
    unfold smoothGridScore smoothGaussianDot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w, smoothCentralDirection, L, wout]
    change ξ j = Q * (Q⁻¹ * smoothCentralEdges L j * ξ j) + (1 - smoothCentralEdges L j) * ξ j
    have hQ' : Q ≠ 0 := hQ.ne'
    simp only [← mul_assoc, mul_inv_cancel₀ hQ', one_mul]
    ring
  have he (ξ : Config 1 × (GridEdge K → ℝ)) :
      U ξ * smoothGridScore W v ξ.2 =
        (Q * (U ξ * smoothGaussianDot w ξ.2) + U ξ * smoothGaussianDot wout ξ.2) / (W * (v : ℝ)) :=
          by
    rw [hScore]
    ring
  have hIi := smooth_integrable_argmax_mul_dot P hW' hR₀ v f hf x w
  have hIo := smooth_integrable_argmax_mul_dot P hW' hR₀ v f hf x wout
  rw [funext (smooth_jGauss_eq_integral_larger_window μ P n t σ hR₀ hW'
    (show ⌈R * W⌉₊ ≤ K from le_rfl))]
  change iteratedDeriv 2 (fun b => ∫ z, smoothGridMaximum hs
    (fun i => f z.1 i + gridWalk z.2 i) b ∂G) x ≥ _
  rw [smooth_iteratedDeriv_two_gridMaximum P hK₁ hW' hR₀ hK hv f hf
    (fun i => (smooth_integrable_costField F hU P hP μ hn t i).neg) x]
  change q / (2 * Cσ) ≤ ∫ z, U z * smoothGridScore W v z.2 ∂G
  simp_rw [he]
  rw [integral_div, integral_add (hIi.const_mul _) hIo, integral_const_mul]
  have hden : 0 < W * (v : ℝ) := mul_pos hW' hv'
  have hNum : Q * (Real.sqrt v * (q * (1 / 2))) ≤
      Q * (∫ z, U z * smoothGaussianDot w z.2 ∂G) +
        ∫ z, U z * smoothGaussianDot wout z.2 ∂G :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hAhalf hq.le) (Real.sqrt_nonneg _)).trans hCov) hQ.le).trans
      (le_add_of_nonneg_right hCovout)
  calc
    _ = (1 / Cσ) * (q * (1 / 2)) := by ring
    _ ≤ (Q * Real.sqrt v / (W * (v : ℝ))) * (q * (1 / 2)) :=
      mul_le_mul_of_nonneg_right ((one_div_le_one_div_of_le hσ hσC).trans hfactor) (by positivity)
    _ = (Q * (Real.sqrt v * (q * (1 / 2)))) / (W * (v : ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hNum hden.le

end FPPCurvature
