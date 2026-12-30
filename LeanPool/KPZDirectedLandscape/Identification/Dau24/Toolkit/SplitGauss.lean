/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.SplitPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import Mathlib.Probability.Independence.Basic
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.BridgeShift
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Dau24 toolkit: Gaussian facts behind the two-time bridge split

Let `X = brownianBridgePath h x y (r • w)` under the standard Wiener law (a bridge of variance
`r²` on `[s, t]`), and `s ≤ a < b ≤ t`.

* `dau24_split_indep`: the outer path `dau24SplitOuter X` and the middle noise
  `dau24SplitNoise X` are independent;
* `dau24_split_noise_law`: the middle noise is a centered bridge on `[a, b]` of the same
  variance.

Both are Gaussian computations: the noise is uncorrelated with every evaluation of `X` outside
`(a, b)` (the bridge covariance is affine in each variable on either side), and its covariance is
the bridge covariance of `[a, b]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

variable {s t a b : ℝ}

private theorem isGaussianProcess_bridge (hst : s < t) (x y r : ℝ) :
    IsGaussianProcess (fun (u : Set.Icc s t) (w : C(ℝ≥0, ℝ)) =>
      brownianBridgePath hst x y (r • w) u) (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  ⟨fun I => (BridgeDisintegrationAux.bridge_scaled_eval hst x y r _
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun i : I => i.val)).1⟩

private theorem memLp_bridge (hst : s < t) (x y r : ℝ) (u : Set.Icc s t) :
    MemLp (fun w : C(ℝ≥0, ℝ) => brownianBridgePath hst x y (r • w) u) 2
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  ((isGaussianProcess_bridge hst x y r).hasGaussianLaw_eval u).memLp_two

private theorem cov_bridge (hst : s < t) (x y r : ℝ) (u u' : Set.Icc s t) :
    cov[fun w : C(ℝ≥0, ℝ) => brownianBridgePath hst x y (r • w) u,
      fun w => brownianBridgePath hst x y (r • w) u'; (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] =
      r ^ 2 * (min (u.val - s) (u'.val - s) - (u.val - s) * (u'.val - s) / (t - s)) := by
  have h := (BridgeDisintegrationAux.bridge_scaled_eval hst x y r _
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal ![u, u']).2.2 0 1
  simpa using h

private theorem integral_bridge (hst : s < t) (x y r : ℝ) (u : Set.Icc s t) :
    (∫ w, brownianBridgePath hst x y (r • w) u ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) =
      x + (u.val - s) / (t - s) * (y - x) := by
  have h := (BridgeDisintegrationAux.bridge_scaled_eval hst x y r _
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal ![u]).2.1 0
  simpa using h

private theorem memLp_bridge_sub (hst : s < t) (x y r : ℝ) (u u' : Set.Icc s t) :
    MemLp (fun w : C(ℝ≥0, ℝ) => brownianBridgePath hst x y (r • w) u -
      brownianBridgePath hst x y (r • w) u') 2 (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  (memLp_bridge hst x y r u).sub (memLp_bridge hst x y r u')

private theorem cov_noise_bridge (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) (ρ : Set.Icc a b) (u : Set.Icc s t) :
    cov[fun w : C(ℝ≥0, ℝ) => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ,
      fun w => brownianBridgePath hst x y (r • w) u; (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] =
      r ^ 2 * ((min (ρ.val - s) (u.val - s) - (ρ.val - s) * (u.val - s) / (t - s)) -
        (min (a - s) (u.val - s) - (a - s) * (u.val - s) / (t - s)) -
        (ρ.val - a) / (b - a) * ((min (b - s) (u.val - s) - (b - s) * (u.val - s) / (t - s)) -
          (min (a - s) (u.val - s) - (a - s) * (u.val - s) / (t - s)))) := by
  have hm := memLp_bridge hst x y r
  have hd := memLp_bridge_sub hst x y r
  simp only [dau24SplitNoise_apply]
  rw [covariance_fun_sub_left (hd _ _) ((hd _ _).const_mul _) (hm u),
    covariance_fun_sub_left (hm _) (hm _) (hm u), covariance_const_mul_left,
    covariance_fun_sub_left (hm _) (hm _) (hm u), cov_bridge, cov_bridge, cov_bridge]
  simp only [dau24SplitIncl, dau24PtA, dau24PtB, ContinuousMap.coe_mk]
  ring

/-- The middle noise is uncorrelated with the bridge outside `(a, b)`. -/
private theorem cov_noise_bridge_eq_zero (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) (ρ : Set.Icc a b) (u : Set.Icc s t) (hu : u.val ≤ a ∨ b ≤ u.val) :
    cov[fun w : C(ℝ≥0, ℝ) => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ,
      fun w => brownianBridgePath hst x y (r • w) u;
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] = 0 := by
  rw [cov_noise_bridge]
  have hT : t - s ≠ 0 := by linarith
  have hD : b - a ≠ 0 := by linarith
  obtain ⟨hρ1, hρ2⟩ := ρ.property
  rcases hu with hu | hu
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
    field_simp
    ring
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
    field_simp
    ring

/-- The covariance of the noise with the noise is that with the bridge at the second time. -/
private theorem cov_noise_noise_eq (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) (ρ ρ' : Set.Icc a b) :
    cov[fun w : C(ℝ≥0, ℝ) => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ,
      fun w => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ';
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] =
    cov[fun w : C(ℝ≥0, ℝ) => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ,
      fun w => brownianBridgePath hst x y (r • w) (dau24SplitIncl hsa hbt ρ');
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] := by
  have hm := memLp_bridge hst x y r
  have hd := memLp_bridge_sub hst x y r
  have hN : MemLp (fun w : C(ℝ≥0, ℝ) =>
      dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ) 2
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
    (hd _ _).sub ((hd _ _).const_mul _)
  conv_lhs => enter [2]; ext w; rw [dau24SplitNoise_apply]
  rw [covariance_fun_sub_right hN (hd _ _) ((hd _ _).const_mul _),
    covariance_fun_sub_right hN (hm _) (hm _), covariance_const_mul_right,
    covariance_fun_sub_right hN (hm _) (hm _),
    cov_noise_bridge_eq_zero hst hsa hab hbt x y r ρ (dau24PtA hsa hab hbt) (Or.inl (le_refl a)),
    cov_noise_bridge_eq_zero hst hsa hab hbt x y r ρ (dau24PtB hsa hab hbt) (Or.inr (le_refl b))]
  ring

/-- The middle noise is uncorrelated with every evaluation of the outer path. -/
private theorem cov_noise_outer (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) (ρ : Set.Icc a b) (u : Set.Icc s t) :
    cov[fun w : C(ℝ≥0, ℝ) => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ,
      fun w => dau24SplitOuter hsa hab hbt (brownianBridgePath hst x y (r • w)) u;
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] = 0 := by
  have hm := memLp_bridge hst x y r
  have hd := memLp_bridge_sub hst x y r
  have hN (ρ : Set.Icc a b) : MemLp (fun w : C(ℝ≥0, ℝ) =>
      dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ) 2
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
    (hd _ _).sub ((hd _ _).const_mul _)
  simp only [dau24SplitOuter_apply]
  rw [covariance_fun_sub_right (hN ρ) (hm u) (hN _), cov_noise_noise_eq]
  set v := dau24SplitIncl hsa hbt (dau24SplitClamp hab u)
  have hv : v.val = max a (min u.val b) := rfl
  rcases le_total u.val a with hua | hua
  · rw [cov_noise_bridge_eq_zero hst hsa hab hbt x y r ρ u (Or.inl hua),
      cov_noise_bridge_eq_zero hst hsa hab hbt x y r ρ v (Or.inl (by
        rw [hv, min_eq_left (hua.trans hab.le), max_eq_left hua])), sub_zero]
  rcases le_total b u.val with hub | hub
  · rw [cov_noise_bridge_eq_zero hst hsa hab hbt x y r ρ u (Or.inr hub),
      cov_noise_bridge_eq_zero hst hsa hab hbt x y r ρ v (Or.inr (by
        rw [hv, min_eq_right hub, max_eq_right hab.le])), sub_zero]
  · have hvu : v = u := Subtype.ext (by rw [hv, min_eq_left hub, max_eq_right hua])
    rw [hvu, sub_self]

/-- The middle noise has the covariance of the centered bridge on `[a, b]`. -/
private theorem cov_noise_noise (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) (ρ ρ' : Set.Icc a b) :
    cov[fun w : C(ℝ≥0, ℝ) => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ,
      fun w => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ';
        (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] =
      r ^ 2 * (min (ρ.val - a) (ρ'.val - a) - (ρ.val - a) * (ρ'.val - a) / (b - a)) := by
  rw [cov_noise_noise_eq, cov_noise_bridge]
  have hi : (dau24SplitIncl hsa hbt ρ').val = ρ'.val := rfl
  rw [hi]
  have hT : t - s ≠ 0 := by linarith
  have hD : b - a ≠ 0 := by linarith
  obtain ⟨hρ1, hρ2⟩ := ρ.property
  obtain ⟨hρ1', hρ2'⟩ := ρ'.property
  rw [min_eq_left (show a - s ≤ ρ'.val - s by linarith),
    min_eq_right (show ρ'.val - s ≤ b - s by linarith)]
  rcases le_total ρ.val ρ'.val with h | h
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    field_simp
    ring

private theorem integral_noise (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) (ρ : Set.Icc a b) :
    (∫ w, dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ
      ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) = 0 := by
  have hm := memLp_bridge hst x y r
  have hd := memLp_bridge_sub hst x y r
  have hi (u : Set.Icc s t) := (hm u).integrable one_le_two
  simp only [dau24SplitNoise_apply]
  rw [integral_sub ((hd _ _).integrable one_le_two) (((hd _ _).const_mul _).integrable one_le_two),
    integral_sub (hi _) (hi _), integral_const_mul, integral_sub (hi _) (hi _),
    integral_bridge, integral_bridge, integral_bridge]
  simp only [dau24SplitIncl, dau24PtA, dau24PtB, ContinuousMap.coe_mk]
  have hT : t - s ≠ 0 := by linarith
  have hD : b - a ≠ 0 := by linarith
  field_simp
  ring

private theorem isGaussianProcess_outer_noise (hst : s < t) (hsa : s ≤ a) (hab : a < b)
    (hbt : b ≤ t) (x y r : ℝ) :
    IsGaussianProcess (Sum.elim
      (fun (u : Set.Icc s t) (w : C(ℝ≥0, ℝ)) =>
        dau24SplitOuter hsa hab hbt (brownianBridgePath hst x y (r • w)) u)
      (fun (ρ : Set.Icc a b) (w : C(ℝ≥0, ℝ)) =>
        dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) ρ))
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  classical
  apply (isGaussianProcess_bridge hst x y r).of_isGaussianProcess
  set pa := dau24PtA hsa hab hbt
  set pb := dau24PtB hsa hab hbt
  rintro (u | ρ)
  · set v := dau24SplitIncl hsa hbt (dau24SplitClamp hab u)
    set l := ((dau24SplitClamp hab u : Set.Icc a b).val - a) / (b - a)
    let I : Finset (Set.Icc s t) := {u, v, pa, pb}
    let p (z : Set.Icc s t) (hz : z ∈ I) : (I → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨z, hz⟩
    refine ⟨I, p u (by simp [I]) - (p v (by simp [I]) - p pa (by simp [I]) -
      l • (p pb (by simp [I]) - p pa (by simp [I]))), fun w => ?_⟩
    simp only [Sum.elim_inl, dau24SplitOuter_apply, dau24SplitNoise_apply]
    rfl
  · set l := (ρ.val - a) / (b - a)
    set v := dau24SplitIncl hsa hbt ρ
    let I : Finset (Set.Icc s t) := {v, pa, pb}
    let p (z : Set.Icc s t) (hz : z ∈ I) : (I → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨z, hz⟩
    refine ⟨I, p v (by simp [I]) - p pa (by simp [I]) -
      l • (p pb (by simp [I]) - p pa (by simp [I])), fun w => ?_⟩
    simp only [Sum.elim_inr, dau24SplitNoise_apply]
    rfl

private theorem indepFun_paths {Ω K₁ K₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace K₁] [TopologicalSpace K₂]
    [SecondCountableTopology K₁] [SecondCountableTopology K₂]
    [LocallyCompactSpace K₁] [LocallyCompactSpace K₂]
    {P : Ω → C(K₁, ℝ)} {Q : Ω → C(K₂, ℝ)}
    (h : IndepFun (fun ω u => P ω u) (fun ω u => Q ω u) μ) : IndepFun P Q μ := by
  unfold IndepFun Kernel.IndepFun at h ⊢
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
    Function.comp_def] using h

/-- **Two-time split, independence.** Under the Wiener law, the outer path and the middle noise
of the bridge `brownianBridgePath h x y (r • w)` are independent. -/
theorem dau24_split_indep (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) :
    IndepFun (fun w => dau24SplitOuter hsa hab hbt (brownianBridgePath hst x y (r • w)))
      (fun w => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)))
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  have mΦ := dau24_measurable_brownianBridgePath_smul hst x y r
  apply indepFun_paths
  apply (isGaussianProcess_outer_noise hst hsa hab hbt x y r).indepFun_of_covariance_eq_zero
  · exact fun u => ((ContinuousMap.measurable_eval u).comp
      ((dau24_measurable_splitOuter hsa hab hbt).comp mΦ)).aemeasurable
  · exact fun ρ => ((ContinuousMap.measurable_eval ρ).comp
      ((dau24_measurable_splitNoise hsa hab hbt).comp mΦ)).aemeasurable
  · intro u ρ
    rw [covariance_comm]
    exact cov_noise_outer hst hsa hab hbt x y r ρ u

/-- **Two-time split, middle law.** Under the Wiener law, the middle noise of the bridge
`brownianBridgePath h x y (r • w)` is the centered bridge on `[a, b]` of the same variance. -/
theorem dau24_split_noise_law (hst : s < t) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (x y r : ℝ) :
    (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
        (fun w => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w))) =
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
        (fun w => brownianBridgePath hab 0 0 (r • w)) := by
  have mΦ := dau24_measurable_brownianBridgePath_smul hst x y r
  have mN : Measurable (fun w =>
      dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w))) :=
    (dau24_measurable_splitNoise hsa hab hbt).comp mΦ
  have mB := dau24_measurable_brownianBridgePath_smul hab 0 0 r
  have : IsProbabilityMeasure ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (fun w => dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)))) :=
    (Measure.isProbabilityMeasure_map_iff mN.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (fun w => brownianBridgePath hab 0 0 (r • w))) :=
    (Measure.isProbabilityMeasure_map_iff mB.aemeasurable).2 inferInstance
  apply eq_of_finset_eval_map_eq_on_dense _ _ Set.univ dense_univ
  intro F
  have mE : Measurable (fun f : C(Set.Icc a b, ℝ) => fun u : F => f u.val.val) :=
    Measurable.of_eval fun u => ContinuousMap.measurable_eval _
  rw [Measure.map_map mE mN, Measure.map_map mE mB]
  have hN := ((isGaussianProcess_outer_noise hst hsa hab hbt x y r).comp_right
    (fun u : (Set.univ : Set (Set.Icc a b)) => Sum.inr u.val)).hasGaussianLaw F
  have hB := BridgeDisintegrationAux.bridge_scaled_eval hab 0 0 r _
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun u : F => u.val.val)
  apply BridgeDisintegrationAux.gaussian_map_eq_of_mean_covariance hN hB.1
  · intro i
    rw [hB.2.1 i]
    change (∫ w, dau24SplitNoise hsa hab hbt (brownianBridgePath hst x y (r • w)) i.val.val
      ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) = _
    rw [integral_noise]
    ring
  · intro i j
    rw [hB.2.2 i j]
    exact cov_noise_noise hst hsa hab hbt x y r i.val.val j.val.val

end KPZIdentification.Dau24.Toolkit
