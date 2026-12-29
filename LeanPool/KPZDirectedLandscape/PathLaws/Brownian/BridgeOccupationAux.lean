/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Time reversal and splitting for the bridge estimate in [BI-4.3]. -/

@[expose] public section

namespace PathLaws.BridgeOccupationAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Reverse the actual nonnegative time interval, as used in [BI-4.3]. -/
def reverseTime (T : ℝ≥0) (u : Iic T) : Iic T :=
  ⟨T - u.val, by exact (tsub_le_self : T - u.val ≤ T)⟩

/-- Time reversal preserves Lebesgue time on the finite interval [BI-4.3]. -/
theorem map_reverseTime (T : ℝ≥0) :
    (occupationTimeMeasure T).map (reverseTime T) = occupationTimeMeasure T := by
  have hc : Continuous (reverseTime T) :=
    by unfold reverseTime; fun_prop
  have hinv (u : Iic T) : reverseTime T (reverseTime T u) = u := by
    apply Subtype.ext
    exact tsub_tsub_cancel_of_le u.property
  have he := (hc.isClosedEmbedding (Function.LeftInverse.injective hinv)).measurableEmbedding
  have hcoe : MeasurableEmbedding (fun u : Iic T => (u.val : ℝ)) :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hr : MeasurableEmbedding (fun x : ℝ => (T : ℝ) - x) :=
    by
      apply Continuous.measurableEmbedding (show Continuous (fun x : ℝ => (T : ℝ) - x) by fun_prop)
      intro a b h
      linarith only [h]
  have hcomap : (occupationTimeMeasure T).comap (reverseTime T) = occupationTimeMeasure T := by
    unfold occupationTimeMeasure
    rw [Measure.comap_comap he.measurableSet_image' hcoe.injective
      hcoe.measurableSet_image' (volume : Measure ℝ)]
    have hcomp : (fun u : Iic T => ((reverseTime T u).val : ℝ)) =
        (fun u : Iic T => (T : ℝ) - (u.val : ℝ)) := by
      funext u
      exact NNReal.coe_sub u.property
    change (volume : Measure ℝ).comap (fun u : Iic T => ((reverseTime T u).val : ℝ)) = _
    rw [hcomp]
    have h := Measure.comap_comap hcoe.measurableSet_image' hr.injective
      hr.measurableSet_image' (volume : Measure ℝ)
    change ((volume : Measure ℝ).comap (fun x : ℝ => (T : ℝ) - x)).comap
      (fun u : Iic T => (u.val : ℝ)) =
        (volume : Measure ℝ).comap (fun u : Iic T => (T : ℝ) - (u.val : ℝ)) at h
    rw [← h]
    have hp := hr.comap_map (volume : Measure ℝ)
    rw [(volume.measurePreserving_sub_left (T : ℝ)).map_eq] at hp
    rw [hp]
  have hrange : range (reverseTime T) = univ :=
    range_eq_univ.mpr (Function.LeftInverse.surjective hinv)
  calc
    _ = ((occupationTimeMeasure T).comap (reverseTime T)).map (reverseTime T) := by rw [hcomap]
    _ = _ := by rw [he.map_comap, hrange, Measure.restrict_univ]

/-- Split time occupation into the first half and the reversed second half,
as in the Cauchy--Schwarz argument of [BI-4.3]. -/
theorem lintegral_half_split (T : ℝ≥0) (f : Iic T → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ u, f u ∂occupationTimeMeasure T) =
      (∫⁻ u : Iic (T / 2), f ⟨u.val,
          u.property.trans (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le))⟩
        ∂occupationTimeMeasure (T / 2)) +
      (∫⁻ u : Iic (T / 2), f (reverseTime T ⟨u.val,
          u.property.trans (half_le_self (show (0 : ℝ≥0) ≤ T from
        zero_le))⟩)
        ∂occupationTimeMeasure (T / 2)) := by
  let a : Iic T := ⟨T / 2, half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)⟩
  let b : Iic T := ⟨T, le_rfl⟩
  have hab : a ≤ b := half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)
  have hhalf : T - T / 2 = T / 2 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)), NNReal.coe_div,
      NNReal.coe_ofNat]
    ring
  have hs := OccupationExponential.lintegral_prefix_add_interval f a b hab
  have hrev : Measurable (reverseTime (T / 2)) := by unfold reverseTime; fun_prop
  let g : Iic (T / 2) → ℝ≥0∞ := fun u =>
    f (reverseTime T ⟨u.val, u.property.trans (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le))⟩)
  have hg : Measurable g := hf.comp (by dsimp [g, reverseTime]; fun_prop)
  have hr := lintegral_map hg hrev (μ := occupationTimeMeasure (T / 2))
  rw [map_reverseTime] at hr
  let F : ℝ≥0 → ℝ≥0∞ := fun t => if ht : t ≤ T then f ⟨t, ht⟩ else 0
  have hs' : (∫⁻ u, f u ∂occupationTimeMeasure T) =
      (∫⁻ u : Iic (T / 2), F u.val ∂occupationTimeMeasure (T / 2)) +
      (∫⁻ u : Iic (T - T / 2), F (T / 2 + u.val)
        ∂occupationTimeMeasure (T - T / 2)) := by
    change (∫⁻ u, f u ∂occupationTimeMeasure T) = _ at hs
    rw [hs]
    apply congrArg₂ (fun x y : ℝ≥0∞ => x + y)
    · apply lintegral_congr
      intro u
      have hu : u.val ≤ T :=
          le_trans (show u.val ≤ T / 2 from u.property) (half_le_self (show (0 : ℝ≥0)
        ≤ T from zero_le))
      rw [show F u.val = f ⟨u.val, hu⟩ from dite_eq_left hu]
      rfl
    · apply lintegral_congr
      intro u
      have hu : T / 2 + u.val ≤ T := by
        exact (add_le_add (le_refl (T / 2)) (show u.val ≤ _ from u.property)).trans_eq
            (add_tsub_cancel_of_le
          (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)))
      rw [show F (T / 2 + u.val) = f ⟨T / 2 + u.val, hu⟩ from dite_eq_left hu]
      rfl
  rw [hhalf] at hs'
  rw [hs']
  congr 1
  · apply lintegral_congr
    intro u
    exact dite_eq_left (u.property.trans (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)))
  · rw [hr]
    apply lintegral_congr
    intro u
    have hu : T / 2 + u.val ≤ T := by
      calc
        T / 2 + u.val ≤ T / 2 + T / 2 := add_le_add (le_refl (T / 2)) (show u.val ≤
            _ from u.property)
        _ = T := add_halves T
    rw [show F (T / 2 + u.val) = f ⟨T / 2 + u.val, hu⟩ from dite_eq_left hu]
    congr 1
    apply Subtype.ext
    change T / 2 + u.val = T - (T / 2 - u.val)
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub (tsub_le_self.trans (half_le_self (show (0 : ℝ≥0) ≤ T from
      zero_le))),
      NNReal.coe_sub u.property, NNReal.coe_div, NNReal.coe_ofNat]
    ring

/-- The variance-two Brownian segment satisfies P7's line estimate [BI-4.3]. -/
theorem scaled_segment_bound
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (α : ℝ≥0) :
    (∀ᵐ w ∂(scaledPathLaw 2 W : Measure C(ℝ≥0, ℝ)),
      potentialOccupation V (fun u : Iic T => w u.val) ≠ ⊤) ∧
    (∫⁻ w, potentialOccupationExponential α V (fun u : Iic T => w u.val)
      ∂(scaledPathLaw 2 W : Measure C(ℝ≥0, ℝ))) ≤
        ENNReal.ofReal (occupationExponentialBound T α) := by
  have hB := (isBrownianReal_iff_forall_isBrownianVectorOn_provider
    (fun t (w : C(ℝ≥0, ℝ)) => w t) (W : Measure C(ℝ≥0, ℝ))
    (fun t => ContinuousMap.measurable_eval t)).mp hW T
  let L : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => Real.sqrt 2
  have hcov : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * L.transpose =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hL : L = Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [L]
    rw [hL, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hD := hB.linear_image_provider L
  rw [hcov] at hD
  have hb := brownian_potentialOccupationExponential_le_provider hD V hV hmass 0 α
  have hpath (w : C(ℝ≥0, ℝ)) :
      (fun u : Iic T => (0 : ℝ) +
        (WithLp.toLp 2 (L.mulVec (fun i =>
          (WithLp.toLp 2 (fun _ : Fin 1 => w u.val) : EuclideanSpace ℝ (Fin 1)) i)) :
            EuclideanSpace ℝ (Fin 1)) 0) =
      (fun u : Iic T => (Real.sqrt 2 • w) u.val) := by
    funext u
    simp [L, Matrix.mulVec, dotProduct]
  simp_rw [hpath] at hb
  have hm : Measurable (fun w : C(ℝ≥0, ℝ) =>
      potentialOccupationExponential α V (fun u : Iic T => w u.val)) :=
    (measurable_potentialOccupation_provider V hV
      (fun u (w : C(ℝ≥0, ℝ)) => w u.val) (by fun_prop) α).2
  have ho : Measurable (fun w : C(ℝ≥0, ℝ) =>
      potentialOccupation V (fun u : Iic T => w u.val)) :=
    (measurable_potentialOccupation_provider V hV
      (fun u (w : C(ℝ≥0, ℝ)) => w u.val) (by fun_prop) α).1
  constructor
  · change ∀ᵐ w ∂(W : Measure C(ℝ≥0, ℝ)).map (fun w => Real.sqrt (2 : ℝ≥0) • w), _
    apply (ae_map_iff (show AEMeasurable (fun w : C(ℝ≥0, ℝ) => Real.sqrt (2 : ℝ≥0) • w)
      (W : Measure C(ℝ≥0, ℝ)) from (by fun_prop : Measurable _).aemeasurable) ?_).mpr
    · exact hb.1
    · exact (measurableSet_eq_fun ho measurable_const).compl
  · change (∫⁻ w, _ ∂(W : Measure C(ℝ≥0, ℝ)).map (fun w => Real.sqrt (2 : ℝ≥0) • w)) ≤ _
    rw [lintegral_map hm (by fun_prop)]
    exact hb.2.1

/-- A finite occupation has its usual real exponential [BI-4.3]. -/
theorem finite_exp (α : ℝ≥0) (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    EReal.exp (((α : ℝ≥0∞) * x).toEReal) =
      ENNReal.ofReal (Real.exp ((α : ℝ) * x.toReal)) := by
  have hp : (α : ℝ≥0∞) * x ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hx
  calc
    _ = ENNReal.ofReal (Real.exp (((α : ℝ≥0∞) * x).toReal)) :=
      congrArg EReal.exp (EReal.coe_ennreal_toReal hp).symm
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Unit variance scaling preserves the path law [BI-4.3]. -/
theorem scaledPathLaw_one (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    scaledPathLaw 1 W = W := by
  apply Subtype.ext
  change (W : Measure C(ℝ≥0, ℝ)).map (fun w => Real.sqrt (1 : ℝ≥0) • w) = _
  simp only [NNReal.coe_one, Real.sqrt_one, one_smul]
  change (W : Measure C(ℝ≥0, ℝ)).map id = _
  exact Measure.map_id

end PathLaws.BridgeOccupationAux

end
