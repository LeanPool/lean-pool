/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Suffix

/-! Free scalar Brownian conditioning given both exterior pieces of an interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓦" => C(ℝ≥0, ℝ)

local instance exterior_locallyCompact (a b : ℝ≥0) :
    LocallyCompactSpace ↥(Set.Iic a ∪ Set.Ici b) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

private def exteriorPath (a b : ℝ≥0) (x : ℝ) (w : 𝓦) :
    C(↥(Set.Iic a ∪ Set.Ici b), ℝ) :=
  ⟨fun v => x + w v.val, by fun_prop⟩

private def segmentPath (a b : ℝ≥0) (x : ℝ) (w : 𝓦) :
    C(Set.Icc (a : ℝ) (b : ℝ), ℝ) :=
  ⟨fun u => x + w ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩

private theorem measurable_exteriorPath (a b : ℝ≥0) (x : ℝ) :
    Measurable (exteriorPath a b x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro v
  exact measurable_const.add (ContinuousMap.measurable_eval v.val)

private theorem indepFun_paths_of_eval
    {I J : Type*} [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    [TopologicalSpace J] [LocallyCompactSpace J] [SecondCountableTopology J]
    {μ : Measure 𝓦} {X : 𝓦 → C(I, ℝ)} {Y : 𝓦 → C(J, ℝ)}
    (h : IndepFun (fun w u => X w u) (fun w v => Y w v) μ) : IndepFun X Y μ := by
  unfold IndepFun Kernel.IndepFun at h ⊢
  simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
    Function.comp_def] using h

private theorem indepFun_suffixNoise_exterior_zero (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {a b : ℝ≥0} (hab : a < b) :
    IndepFun (suffixNoise hab) (exteriorPath a b 0) (W : Measure 𝓦) := by
  classical
  let r (u : Set.Icc (a : ℝ) (b : ℝ)) : ℝ≥0 := ⟨u.val, a.coe_nonneg.trans u.property.1⟩
  let θ (u : Set.Icc (a : ℝ) (b : ℝ)) : ℝ := (u.val - a) / ((b : ℝ) - a)
  let Z (u : Set.Icc (a : ℝ) (b : ℝ)) (w : 𝓦) :=
    w (r u) - w a - θ u * (w b - w a)
  let P (v : ↥(Set.Iic a ∪ Set.Ici b)) (w : 𝓦) := w v.val
  -- Residuals and all exterior evaluations are finite linear images of Brownian evaluations.
  have hG : IsGaussianProcess (Sum.elim Z P) (W : Measure 𝓦) := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (u | v)
    · refine ⟨{r u, a, b},
        { toFun := fun z => z ⟨r u, by simp⟩ - z ⟨a, by simp⟩ -
            θ u * (z ⟨b, by simp⟩ - z ⟨a, by simp⟩)
          map_add' := by intros; dsimp; ring
          map_smul' := by intros; dsimp; ring }, fun _ => rfl⟩
    · refine ⟨{v.val},
        { toFun := fun z => z ⟨v.val, by simp⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }, fun _ => rfl⟩
  have hLp (t : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  -- On the left all minima coincide; on the right the chord cancels the increment.
  have hcov (u) (v) : cov[Z u, P v; (W : Measure 𝓦)] = 0 := by
    dsimp only [Z, P]
    rw [covariance_fun_sub_left (X := fun w => w (r u) - w a)
        (Y := fun w => θ u * (w b - w a))
        ((hLp _).sub (hLp _)) (((hLp _).sub (hLp _)).const_mul _) (hLp _),
      covariance_const_mul_left,
      covariance_fun_sub_left (hLp _) (hLp _) (hLp _),
      covariance_fun_sub_left (hLp _) (hLp _) (hLp _)]
    simp only [hW.covariance_fun_eval]
    rcases v.property with hv | hv
    · have hva : v.val ≤ a := hv
      have hvr : v.val ≤ r u := hv.trans u.property.1
      have hvb : v.val ≤ b := hv.trans hab.le
      rw [min_eq_right hvr, min_eq_right hva, min_eq_right hvb]
      ring
    · have hbv : b ≤ v.val := hv
      have hrv : r u ≤ v.val := u.property.2.trans hv
      have hav : a ≤ v.val := hab.le.trans hv
      rw [min_eq_left hrv, min_eq_left hav, min_eq_left hbv]
      change u.val - (a : ℝ) - θ u * ((b : ℝ) - a) = 0
      dsimp only [θ]
      rw [div_mul_cancel₀ _ (sub_pos.mpr (show (a : ℝ) < b from hab)).ne']
      ring
  have hi := hG.indepFun_of_covariance_eq_zero
    (fun u => (((ContinuousMap.measurable_eval (r u)).sub (ContinuousMap.measurable_eval a)).sub
      (((ContinuousMap.measurable_eval b).sub (ContinuousMap.measurable_eval a)).const_mul
        (θ u))).aemeasurable)
    (fun v => (ContinuousMap.measurable_eval v.val).aemeasurable) hcov
  -- Evaluation sigma-fields generate the continuous-path sigma-fields, also on the unbounded
  -- exterior.
  apply indepFun_paths_of_eval
  convert hi using 1
  · funext w u
    exact suffixNoise_apply hab w u
  · funext w v
    exact zero_add (w v.val)

private theorem indepFun_suffixNoise_exterior (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {a b : ℝ≥0} (hab : a < b) (x : ℝ) :
    IndepFun (suffixNoise hab) (exteriorPath a b x) (W : Measure 𝓦) := by
  have hm : Measurable (fun e : C(↥(Set.Iic a ∪ Set.Ici b), ℝ) =>
      ContinuousMap.const _ x + e) := (continuous_const.add continuous_id).measurable
  have hi := (indepFun_suffixNoise_exterior_zero W hW hab).comp measurable_id hm
  have heq : (fun e : C(↥(Set.Iic a ∪ Set.Ici b), ℝ) => ContinuousMap.const _ x + e) ∘
      exteriorPath a b 0 = exteriorPath a b x := by
    funext w
    ext v
    exact congrArg (x + ·) (zero_add (w v.val))
  simpa only [Function.id_comp, heq] using hi

private noncomputable def exteriorAssemble {a b : ℝ≥0} (hab : a < b)
    (e : C(↥(Set.Iic a ∪ Set.Ici b), ℝ))
    (z : C(Set.Icc (a : ℝ) (b : ℝ), ℝ)) : C(Set.Icc (a : ℝ) (b : ℝ), ℝ) :=
  suffixAssemble hab (e ⟨a, Or.inl le_rfl⟩) (e ⟨b, Or.inr le_rfl⟩) z

private theorem continuous_exteriorAssemble {a b : ℝ≥0} (hab : a < b) :
    Continuous (Function.uncurry (exteriorAssemble hab)) := by
  have ha : Continuous (fun q : C(↥(Set.Iic a ∪ Set.Ici b), ℝ) ×
      C(Set.Icc (a : ℝ) (b : ℝ), ℝ) => q.1 ⟨a, Or.inl le_rfl⟩) :=
    (continuous_eval_const _).comp continuous_fst
  have hb : Continuous (fun q : C(↥(Set.Iic a ∪ Set.Ici b), ℝ) ×
      C(Set.Icc (a : ℝ) (b : ℝ), ℝ) => q.1 ⟨b, Or.inr le_rfl⟩) :=
    (continuous_eval_const _).comp continuous_fst
  exact continuous_snd.add
    ((continuous_brownianBridgePath_joint_provider (s := (a : ℝ)) (t := (b : ℝ)) hab).comp
      ((ha.prodMk hb).prodMk (continuous_const (y := (ContinuousMap.const ℝ≥0 0 : 𝓦)))))

private theorem exteriorAssemble_eq_segment {a b : ℝ≥0} (hab : a < b)
    (x : ℝ) (w : 𝓦) :
    exteriorAssemble hab (exteriorPath a b x w) (suffixNoise hab w) =
      segmentPath a b x w := by
  ext u
  rw [exteriorAssemble, suffixAssemble_apply, suffixNoise_apply]
  change w ⟨u.val, a.coe_nonneg.trans u.property.1⟩ - w a -
      (u.val - a) / ((b : ℝ) - a) * (w b - w a) + (x + w a) +
        (u.val - a) / ((b : ℝ) - a) * ((x + w b) - (x + w a)) =
      x + w ⟨u.val, a.coe_nonneg.trans u.property.1⟩
  ring

private theorem map_exteriorAssemble (W : ProbabilityMeasure 𝓦)
    {a b : ℝ≥0} (hab : a < b) (e : C(↥(Set.Iic a ∪ Set.Ici b), ℝ)) :
    (brownianBridgeLaw (show (a : ℝ) < b from hab) 0 0 W :
      Measure C(Set.Icc (a : ℝ) (b : ℝ), ℝ)).map (exteriorAssemble hab e) =
        (brownianBridgeLaw (show (a : ℝ) < b from hab)
          (e ⟨a, Or.inl le_rfl⟩) (e ⟨b, Or.inr le_rfl⟩) W :
            Measure C(Set.Icc (a : ℝ) (b : ℝ), ℝ)) := by
  change ((W : Measure 𝓦).map (brownianBridgePath (s := (a : ℝ)) (t := (b : ℝ)) hab 0 0)).map
    (exteriorAssemble hab e) = _
  have hm := (continuous_exteriorAssemble hab).measurable.of_uncurry_left (x := e)
  rw [Measure.map_map hm (measurable_brownianBridgePath (s := (a : ℝ)) (t := (b : ℝ)) hab 0 0)]
  congr 1
  funext w
  ext u
  rw [Function.comp_apply, exteriorAssemble, suffixAssemble_apply]
  simp only [brownianBridgePath, ContinuousMap.coe_mk]
  ring

/-- Given the entire exterior of an interval, a translated scalar Brownian path
has the free bridge law between its two observed endpoints. This includes intervals
starting at zero and an exterior extending to infinity.
Source: CH, RNFKeqn and RNFKeqnSpec, free scalar conditioning input. -/
theorem hasCondDistrib_segment_given_exterior (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (x : ℝ) {a b : ℝ≥0} (hab : a < b) :
    let O : 𝓦 → C(↥(Set.Iic a ∪ Set.Ici b), ℝ) :=
      fun w => ⟨fun v => x + w v.val, by fun_prop⟩
    let S : 𝓦 → C(Set.Icc (a : ℝ) (b : ℝ), ℝ) :=
      fun w => ⟨fun u => x + w ⟨u.val, a.coe_nonneg.trans u.property.1⟩, by fun_prop⟩
    ∃ K : Kernel C(↥(Set.Iic a ∪ Set.Ici b), ℝ) C(Set.Icc (a : ℝ) (b : ℝ), ℝ),
      IsMarkovKernel K ∧
      (∀ e, K e = (brownianBridgeLaw (show (a : ℝ) < b from hab)
        (e ⟨a, Or.inl le_rfl⟩) (e ⟨b, Or.inr le_rfl⟩) W :
          Measure C(Set.Icc (a : ℝ) (b : ℝ), ℝ))) ∧
      HasCondDistrib S O K W.toMeasure ∧
      W.toMeasure.map (fun w => (O w, S w)) = (W.toMeasure.map O) ⊗ₘ K := by
  -- Sample the independent centered residual and add the observed endpoint chord.
  let ν := brownianBridgeLaw (show (a : ℝ) < b from hab) 0 0 W
  let K := sampleKernel ν (exteriorAssemble hab) (continuous_exteriorAssemble hab).measurable
  have hs := hasCondDistrib_sample_of_indep W.toMeasure ν
    (exteriorPath a b x) (suffixNoise hab) (measurable_exteriorPath a b x)
    (measurable_suffixNoise hab) (indepFun_suffixNoise_exterior W hW hab x).symm
    (map_suffixNoise W hW hab) (exteriorAssemble hab) (continuous_exteriorAssemble hab).measurable
  have heq : (fun w => exteriorAssemble hab (exteriorPath a b x w) (suffixNoise hab w)) =
      segmentPath a b x := by
    funext w
    exact exteriorAssemble_eq_segment hab x w
  rw [heq] at hs
  refine ⟨K, inferInstance, ?_, hs, hs.map_eq⟩
  intro e
  exact map_exteriorAssemble W hab e

end PathLaws.BrownianBridgeGibbs
