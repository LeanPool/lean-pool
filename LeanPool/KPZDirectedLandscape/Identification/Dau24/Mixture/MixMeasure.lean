/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.Numerator
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Gibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Update
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # U7m, steps N3–N4: the mixing measure on drifts

For the Gibbs window `[-S, S]` and `J = [-S, 0] ∪ [T, S]`, write `G_L` for the free bridge of the
top line (`topBridge`), `ZL = G_L(NI)` for the full avoidance probability. The mixing measure of
DAU24-PLAN §2.6 is

`m(B) = E[ ZL⁻¹ · G_L(NI_J ∩ {(X(T) - X(0))/T ∈ B}) ]`

(`mixMeasure`, evaluated in `lintegral_mixMeasure`; by Dau24 Lemma 3.1 this is the plan's
`E[Z⁻¹; Δ/T ∈ B]`). `airyIncrementWindow_le_mix` is the domination

`P(A(·) - A(0) ∈ U) ≤ sqrt(T/(T-ℓ)) ∫ P(W + σ· ∈ U) m(dσ)`,

from the Gibbs property (DAU-BG1) and `bridge_jAvoid_midIncr_le`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs
  KPZIdentification.Dau24.Interface

variable {S : ℝ} {T ℓ : ℝ≥0}

private theorem measurable_topEnds (S : ℝ) :
    Measurable fun L : LineEnsemble => (L 0 (-S), L 0 S) := by
  have h (t : ℝ) : Measurable fun L : LineEnsemble => L 0 t :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply 0)
  exact (h (-S)).prodMk (h S)

/-- The free bridge of the top line on `[-S, S]`, as a kernel of the ensemble. -/
@[expose] noncomputable def topBridgeKernel (hS : -S < S) :
    Kernel LineEnsemble C(Icc (-S) S, ℝ) :=
  (bridgeKernel hS (scaledPathLaw 2 standardWienerPathLaw)).comap
    (fun L : LineEnsemble => (L 0 (-S), L 0 S)) (by exact measurable_topEnds S)

theorem topBridgeKernel_apply (hS : -S < S) (L : LineEnsemble) :
    topBridgeKernel hS L = topBridge hS L := rfl

instance (hS : -S < S) : IsMarkovKernel (topBridgeKernel hS) := by
  unfold topBridgeKernel; infer_instance

/-- Joint measurability of avoidance on a closed set of times `K`. -/
private theorem measurableSet_joint_avoid {K : Set (Icc (-S) S)} (hK : IsClosed K) :
    MeasurableSet {p : LineEnsemble × C(Icc (-S) S, ℝ) | ∀ u ∈ K, p.1 1 u < p.2 u} := by
  have hU : IsOpen {f : C(Icc (-S) S, ℝ) | MapsTo f K (Ioi 0)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK.isCompact isOpen_Ioi
  have hc : Continuous fun p : LineEnsemble × C(Icc (-S) S, ℝ) =>
      p.2 - (p.1 1).restrict (Icc (-S) S) :=
    continuous_snd.sub ((ContinuousMap.continuous_restrict _).comp
      ((continuous_apply 1).comp continuous_fst))
  convert (hU.preimage hc).measurableSet using 1
  ext p
  exact forall₂_congr fun u _ => sub_pos.symm

/-- The joint outer-avoidance event `{(L, X) | L₁ < X on J}`. -/
@[expose] def jointJ (S T : ℝ) : Set (LineEnsemble × C(Icc (-S) S, ℝ)) :=
  {p | p.2 ∈ jAvoid S T (p.1 1)}

theorem measurableSet_jointJ : MeasurableSet (jointJ S T) :=
  measurableSet_joint_avoid (K := {u : Icc (-S) S | u.val ≤ 0 ∨ (T : ℝ) ≤ u.val})
    ((isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal))

/-- The full avoidance probability `ZL = G_L(NI)` is measurable in the ensemble. -/
theorem measurable_topAvoid_prob (hS : -S < S) :
    Measurable fun L : LineEnsemble => topBridge hS L (topAvoid (-S) S L) := by
  have h := measurableSet_joint_avoid (S := S) (K := univ) isClosed_univ
  convert Kernel.measurable_kernel_prodMk_left (κ := topBridgeKernel hS) h using 2 with L
  rw [topBridgeKernel_apply]
  congr 1
  ext X
  simp [topAvoid, wallAvoid]

/-- The outer avoidance probability `G_L(NI_J)` is measurable in the ensemble. -/
theorem measurable_jAvoid_prob (hS : -S < S) :
    Measurable fun L : LineEnsemble => topBridge hS L (jAvoid S T (L 1)) :=
  Kernel.measurable_kernel_prodMk_left (κ := topBridgeKernel hS) (measurableSet_jointJ (T := T))

/-- The density `ZL⁻¹ 1{X ∈ NI_J}` on pairs (ensemble, bridge). -/
@[expose] noncomputable def mixDensity (hS : -S < S) (T : ℝ)
    (p : LineEnsemble × C(Icc (-S) S, ℝ)) : ℝ≥0∞ :=
  (topBridge hS p.1 (topAvoid (-S) S p.1))⁻¹ * (jointJ S T).indicator 1 p

theorem measurable_mixDensity (hS : -S < S) : Measurable (mixDensity hS (T : ℝ)) :=
  ((measurable_topAvoid_prob hS).comp measurable_fst).inv.mul
    (measurable_one.indicator measurableSet_jointJ)

/-- **The mixing measure** `m(B) = E[ZL⁻¹ G_L(NI_J ∩ {midDrift ∈ B})]`. -/
@[expose] noncomputable def mixMeasure (P : ProbabilityMeasure LineEnsemble) (hS : -S < S)
    (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) : Measure ℝ :=
  (((P : Measure LineEnsemble) ⊗ₘ topBridgeKernel hS).withDensity (mixDensity hS T)).map
    (fun p => midDrift hS0 hTS p.2)

theorem lintegral_mixMeasure (P : ProbabilityMeasure LineEnsemble) (hS : -S < S)
    (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ, f σ ∂mixMeasure P hS hS0 hTS =
      ∫⁻ L, (topBridge hS L (topAvoid (-S) S L))⁻¹ *
        ∫⁻ X in jAvoid S T (L 1), f (midDrift hS0 hTS X) ∂topBridge hS L
        ∂(P : Measure LineEnsemble) := by
  have hd := measurable_mixDensity (T := T) hS
  have hg : Measurable fun p : LineEnsemble × C(Icc (-S) S, ℝ) => f (midDrift hS0 hTS p.2) :=
    hf.comp ((measurable_midDrift hS0 hTS).comp measurable_snd)
  have hpm : Measurable fun p : LineEnsemble × C(Icc (-S) S, ℝ) => midDrift hS0 hTS p.2 :=
    (measurable_midDrift hS0 hTS).comp measurable_snd
  rw [mixMeasure, lintegral_map hf hpm,
    lintegral_withDensity_eq_lintegral_mul _ hd hg, Measure.lintegral_compProd (hd.mul hg)]
  refine lintegral_congr fun L => ?_
  have hJ := measurableSet_jAvoid (S := S) (T := T) (L 1)
  have hgm : Measurable fun X : C(Icc (-S) S, ℝ) => f (midDrift hS0 hTS X) :=
    hf.comp (measurable_midDrift hS0 hTS)
  rw [topBridgeKernel_apply, ← lintegral_indicator hJ,
    ← lintegral_const_mul _ (hgm.indicator hJ)]
  refine lintegral_congr fun X => ?_
  simp only [Pi.mul_apply, mixDensity, mul_assoc]
  congr 1
  by_cases hX : X ∈ jAvoid S T (L 1)
  · rw [indicator_of_mem hX, indicator_of_mem (show (L, X) ∈ jointJ S T from hX), Pi.one_apply,
      one_mul]
  · rw [indicator_of_notMem hX, indicator_of_notMem (show (L, X) ∉ jointJ S T from hX), zero_mul]

/-- **N1–N3.** The window increments are dominated by the `mixMeasure`-mixture of drifted
Brownian motions: `P(A(·) - A(0) ∈ U) ≤ sqrt(T/(T-ℓ)) ∫ P(W + σ· ∈ U) m(dσ)`. -/
theorem airyIncrementWindow_le_mix {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) (hS : -S < S) (hS0 : -S ≤ 0) (hT : (0 : ℝ) < T)
    (hTS : (T : ℝ) ≤ S) (hℓT : ℓ < T) {U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ)}
    (hU : MeasurableSet U) :
    (P : Measure LineEnsemble).map (airyIncrementWindow ℓ 0) U ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - ℓ : ℝ≥0) : ℝ))) *
        ∫⁻ σ, driftedWienerWindowLaw ℓ σ U ∂mixMeasure P hS hS0 hTS := by
  have hV := measurable_midIncr hS0 hTS hℓT.le hU
  set V := midIncr hS0 hTS hℓT.le ⁻¹' U
  set c := ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - ℓ : ℝ≥0) : ℝ)))
  have hpath : ∀ L : LineEnsemble, airyIncrementWindow ℓ 0 L =
      midIncr hS0 hTS hℓT.le (topWindow (-S) S L) := by
    intro L
    ext u
    rw [midIncr_apply]
    change L 0 (0 + u.val) - L 0 0 = L 0 u.val - L 0 0
    rw [zero_add]
  have hgibbs := (top_gibbs_lintegral hP hS (fun q => V.indicator 1 q.2)
    ((measurable_one.indicator hV).comp measurable_snd)).2
  have hlhs : (P : Measure LineEnsemble).map (airyIncrementWindow ℓ 0) U =
      ∫⁻ L, V.indicator 1 (topWindow (-S) S L) ∂(P : Measure LineEnsemble) := by
    rw [Measure.map_apply (measurable_airyIncrementWindow ℓ 0) hU,
      ← lintegral_indicator_one (measurable_airyIncrementWindow ℓ 0 hU)]
    refine lintegral_congr fun L => ?_
    by_cases h : airyIncrementWindow ℓ 0 L ∈ U
    · rw [indicator_of_mem (show L ∈ airyIncrementWindow ℓ 0 ⁻¹' U from h),
        indicator_of_mem (show topWindow (-S) S L ∈ V from by rwa [mem_preimage, ← hpath])]
      rfl
    · rw [indicator_of_notMem (show L ∉ airyIncrementWindow ℓ 0 ⁻¹' U from h),
        indicator_of_notMem (show topWindow (-S) S L ∉ V from by rwa [mem_preimage, ← hpath])]
  rw [hlhs, hgibbs, lintegral_mixMeasure P hS hS0 hTS (measurable_driftedWienerWindowLaw_apply ℓ
    hU),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun L => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [lintegral_indicator_one hV, Measure.restrict_apply hV]
  refine (measure_mono ?_).trans
    (bridge_jAvoid_midIncr_le hS hS0 hT hTS hℓT (L 0 (-S)) (L 0 S) (L 1) hU)
  rintro X ⟨hXV, hXA⟩
  exact ⟨fun u _ => hXA u, hXV⟩

end KPZIdentification.Dau24.Mixture

end
