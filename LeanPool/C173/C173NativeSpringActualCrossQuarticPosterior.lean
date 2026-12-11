/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSexticRemainder
public import LeanPool.C173.C173NativeSpringTrapQuarticCrossClock
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Cross Quartic Posterior -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47 C173.Call38 C173.Call40 C173.Call43 C173.Call44
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)


/-- Actual native fourth moment in the canonical translated dark kernel,
at the same native stationary time and unweighted observed coordinate. -/
theorem native_spring_quartic_translated_vertex_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (i : Site) (t : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let m := y t / 16
    let v := nativeProfileDarkVariance α κ T
    (∫ x, (x t i) ^ 4 ∂μ) = m ^ 4 + 6 * v * m ^ 2 + 3 * v ^ 2 := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let m := y t/16
  let v := nativeProfileDarkVariance α κ T
  have hK : (pairStiffness G α κ).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  have hw := native_pair_conditional_occurrence G hK hα hκ hT path hind hH y
    (fun _ : Unit => 0) (fun _ => i) (fun _ => t) [(), (), (), ()]
  have he (x : StatePath Site H) : pairLabels G α κ (fun _ : Unit => 0) (fun _ => i)
      (fun _ => t) x () = x t i := by
    change ((pairStiffness G α κ) ^ ((0 : Fin 2).val) *ᵥ x t) i = _
    simp
  change (∫ x, Call29.occurrenceProduct
      (pairLabels G α κ (fun _ : Unit => 0) (fun _ => i) (fun _ => t) x) [(), (), (), ()] ∂μ)
    = Call17.wickFuel (fun _ : Unit => α ^ ((0 : Fin 2).val) * m)
      (fun _ _ => darkCovEntry G α κ T t t 0 0 i i) 4 [(), (), (), ()] at hw
  have cv : darkCovEntry G α κ T t t 0 0 i i = v := nativeProfileDarkDiagonal00 G α κ T t i
  simp only [Call29.occurrenceProduct, he, mul_one, cv, Fin.val_zero, pow_zero, one_mul] at hw
  have e (x : StatePath Site H) : (x t i) ^ 4 =
      x t i * (x t i * (x t i * x t i)) := by ring
  change (∫ x, (x t i) ^ 4 ∂μ) = _
  simp_rw [e]
  rw [hw]
  simp only [Call17.wickFuel, Call17.chooseOne, List.map_nil, List.map_cons, List.sum_nil,
    List.sum_cons, add_zero, mul_one]
  ring

/-- Actual mixed B5 trap/quartic cross-action expectation is a constant
plus precisely the original readout-square and readout-quartic force
clock powers. Ordinary force integration of the quartet is proved
using its native Gaussian four-leg moment, not an endpoint sample. -/
theorem native_spring_actual_cross_quartic_posterior_one_slot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let v := nativeProfileDarkVariance α κ T
    let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂vertexTimeMeasure H .force
    let C (x : StatePath Site H) :=
      nativeGraphActionCross (pairSimpleGraph G) H.coe_nonneg x T (0, 0, 1) (1, 0, 0)
    Integrable C μ ∧ (∫ x, C x ∂μ) =
      -(16/(2 * T)) * (nativeProfileReadoutPower y 4/16 ^ 4+
        (6 * v/16 ^ 2) * nativeProfileReadoutPower y 2 + 3 * v ^ 2 * τ) := by
  let K := pairStiffness G α κ
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let ν := vertexTimeMeasure H .force
  let v := nativeProfileDarkVariance α κ T
  let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂ν
  let _ : IsFiniteMeasure ν := vertex_time_finite H .force
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ (by
      rw [pairStiffness_eq_harmonicGraphMatrix]
      exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ) hT path hind hH
        y (fun _ : Unit => pairLegRow G α κ 0 0)
        (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  have hK : K.PosDef := by
    change (pairStiffness G α κ).PosDef
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  let F (i : Site) (p : StatePath Site H × Horizon (H : ℝ)) := (p.1 p.2 i) ^ 4
  have iF (i : Site) : Integrable (F i) (μ.prod ν) := by
    let kind : Fin 1 → VertexKind := fun _ => .endpointZero
    let site : Fin 1 → Site := fun _ => i
    have e (x : StatePath Site H) (t : Horizon (H : ℝ)) :
        actionTupleProduct K kind site x (fun _ => t) = F i (x, t) := by
      rw [action_tuple_eq_vertex_prod, Fin.prod_univ_one]
      rfl
    have cont : Continuous (F i) :=
      (((continuous_apply i).comp (continuous_fst.eval continuous_snd)).pow 4)
    obtain ⟨M, hM⟩ := native_tuple_abs_moments_uniform K hK hT path hind hH y kind site 1
      one_ne_zero
    refine integrable_prod_of_uniform_sections _ cont.aestronglyMeasurable M ?_ ?_
    · intro t
      have eC : Continuous (fun x : StatePath Site H => F i (x, t)) :=
        cont.comp (continuous_id.prodMk continuous_const)
      apply (integrable_norm_iff eC.aestronglyMeasurable).mp
      simpa only [e, pow_one] using (hM (fun _ => t)).1
    · intro t
      simpa only [e, pow_one] using (hM (fun _ => t)).2
  let J (i : Site) (x : StatePath Site H) := ∫ t, F i (x, t) ∂ν
  let C (x : StatePath Site H) :=
    nativeGraphActionCross (pairSimpleGraph G) H.coe_nonneg x T (0, 0, 1) (1, 0, 0)
  have hC : C = fun x => (-(1/(2 * T))) * (∑ i : Site, J i x) := by
    funext x
    rw [show C x = -(∫ t in 0..(H : ℝ), ∑ i : Site, (extendPath H.coe_nonneg x t i) ^ 4)/(2 * T)
      from native_spring_trap_quartic_cross_one_clock (pairSimpleGraph G) H.coe_nonneg x T]
    have ic (i : Site) :
        (∫ t, F i (x, t) ∂ν) =
          ∫ t in 0..(H : ℝ), (extendPath H.coe_nonneg x t i) ^ 4 :=
      closed_bulk_interval H x (fun z => (z i) ^ 4)
    have U (i : Site) : IntervalIntegrable (fun t => (extendPath H.coe_nonneg x t i) ^ 4)
        MeasureTheory.volume 0 (H : ℝ) :=
      (((continuous_apply i).comp (x.continuous.comp continuous_projIcc)).pow
        4).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum (fun i _ => U i)]
    simp only [J, ic]
    ring
  have iJ (i : Site) : Integrable (J i) μ := (iF i).integral_prod_left
  have mean (i : Site) :
      (∫ x, J i x ∂μ) =
        nativeProfileReadoutPower y 4/16 ^ 4+
        (6 * v/16 ^ 2) * nativeProfileReadoutPower y 2 + 3 * v ^ 2 * τ := by
    have swap := integral_integral_swap (μ := μ) (ν := ν) (f := fun (x : StatePath Site H)
      (t : Horizon (H : ℝ)) => (x t i) ^ 4) (iF i)
    change (∫ x, J i x ∂μ) = (∫ t, ∫ x, (x t i) ^ 4 ∂μ ∂ν) at swap
    rw [swap]
    have hMean : (∫ t, ∫ x, (x t i) ^ 4 ∂μ ∂ν) =
        ∫ t, (y t/16) ^ 4 + 6 * v * (y t/16) ^ 2 + 3 * v ^ 2 ∂ν :=
      integral_congr_ae (Eventually.of_forall fun t =>
        native_spring_quartic_translated_vertex_mean G hα hκ hT path hind hH y i t)
    rw [hMean]
    let f (n : ℕ) (t : Horizon (H : ℝ)) := (y t) ^ n
    let a (t : Horizon (H : ℝ)) := (1/16 ^ 4) * f 4 t
    let b (t : Horizon (H : ℝ)) := (6 * v/16 ^ 2) * f 2 t
    let c (_ : Horizon (H : ℝ)) := 3 * v ^ 2
    have he (t : Horizon (H : ℝ)) :
        (y t/16) ^ 4 + 6 * v * (y t/16) ^ 2 + 3 * v ^ 2 = (a + b + c) t := by
      dsimp only [a, b, c, f, Pi.add_apply]
      ring
    change (∫ t, (y t/16) ^ 4 + 6 * v * (y t/16) ^ 2 + 3 * v ^ 2 ∂ν) = _
    simp_rw [he]
    have fI (n : ℕ) : Integrable (f n) ν :=
      (y.continuous.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hA : Integrable a ν := (fI 4).const_mul _
    have hB : Integrable b ν := (fI 2).const_mul _
    have hC : Integrable c ν := integrable_const _
    have e₁ : (∫ t, (a + b + c) t ∂ν) = (∫ t, (a + b) t ∂ν)+∫ t, c t ∂ν :=
      integral_add (hA.add hB) hC
    have e₂ : (∫ t, (a + b) t ∂ν) = (∫ t, a t ∂ν)+∫ t, b t ∂ν := integral_add hA hB
    rw [e₁, e₂]
    have E (n : ℕ) : (∫ t, f n t ∂ν) = nativeProfileReadoutPower y n := rfl
    simp only [a, b, c, integral_const_mul, E, τ, integral_const, smul_eq_mul, mul_one,
      div_eq_mul_inv, one_mul]
    ring
  change Integrable C μ ∧ (∫ x, C x ∂μ) = -(16/(2 * T)) * (nativeProfileReadoutPower y 4/16
    ^ 4 + (6 * v/16 ^ 2) * nativeProfileReadoutPower y 2 + 3 * v ^ 2 * τ)
  rw [hC]
  have hJ : Integrable (fun x => ∑ i : Site, J i x) μ :=
    integrable_finsetSum _ (fun i _ => iJ i)
  refine ⟨hJ.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => iJ i)]
  simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

end C173.SpringBridge
