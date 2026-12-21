/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitGeometry
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleLikelihood

/-! The shared original bulk and reverse stationary inputs in Brownian tail
route Step 4, using `eq:BDPstatcoupling` and KH `cor:BLPP-Burke`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem measurable_path_dilation (r : ℝ) (hr : 0 < r) :
    Measurable (rectanglePathDilation r hr) :=
  ((ContinuousMap.continuous_precomp
    ⟨fun t : ℝ≥0 => (NNReal.mk r hr.le) ^ 2 * t,
      continuous_const.mul continuous_id⟩).const_smul r⁻¹).measurable

private theorem input_aemeasurable (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    AEMeasurable (fun M => (fun i => boundaryIncrement i M,
      fun i => rectangleBrownianInput M i)) P := by
  have hE := AEMeasurable.of_eval fun i =>
    ((boundaryIncrement_independent_hasLaw n P hB hind).2 i).aemeasurable
  have hG := AEMeasurable.of_eval fun i =>
    brownian_continuousPath_aemeasurable P _ ((rectangle_input_law n P hB hind).2.2.1 i)
  exact hE.prodMk hG

/-- Parabolic dilation preserves the entire Brownian input marginal, obtained
by projecting the joint dilation law (`eq:BDPstatcoupling`, tail route Step 4). -/
theorem shortExit_brownian_input_map_dilate (n : ℕ+) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    (rectangleBrownianInputLaw n P).map
      (fun g i => rectanglePathDilation r hr (g i)) = rectangleBrownianInputLaw n P := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  let D := fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) i => rectanglePathDilation r hr (g i)
  have hD : Measurable D := measurable_pi_iff.mpr fun i =>
    (measurable_path_dilation r hr).comp (measurable_pi_apply i)
  -- Project the dilated joint product, so no extra independence is assumed.
  have hs := congrArg (fun μ => μ.map Prod.snd)
    (rectangle_input_map_dilate n r r hr hr P hB hind)
  simp only [div_self hr.ne'] at hs
  rw [Measure.map_map measurable_snd (measurable_rectangleInputDilation n r hr),
    Measure.map_snd_prod, measure_univ, one_smul] at hs
  change (((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    (rectangleBrownianInputLaw n P)).map (D ∘ Prod.snd)) = _ at hs
  rw [← Measure.map_map hD measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul] at hs
  exact hs

/-- The reverse rectangle inputs on the actual KH sample retain the unscaled
rate-one exponentials and the Brownian product law (`eq:BDPstatcoupling`, KH
`cor:BLPP-Burke`, tail route Step 4). -/
theorem shortExit_rectangle_input_hasLaw (n : ℕ+) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    HasLaw (fun M => (fun i => boundaryIncrement i M,
      fun i => rectanglePathDilation r hr (rectangleBrownianInput M i)))
      ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
        (rectangleBrownianInputLaw n P)) P := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  let D := fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) i => rectanglePathDilation r hr (g i)
  have hD : Measurable D := measurable_pi_iff.mpr fun i =>
    (measurable_path_dilation r hr).comp (measurable_pi_apply i)
  have hm := input_aemeasurable n P hB hind
  -- Reattach the unchanged exponential vector by the product map id × D.
  refine ⟨(measurable_id.prodMap hD).comp_aemeasurable hm, ?_⟩
  change P.map (Prod.map id D ∘ fun M =>
    (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (measurable_id.prodMap hD).aemeasurable hm, (rectangle_input_law n P hB hind).2.2.2,
    ← Measure.map_prod_map _ _ measurable_id hD, Measure.map_id]
  change (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    ((rectangleBrownianInputLaw n P).map D) = _
  rw [show (rectangleBrownianInputLaw n P).map D = rectangleBrownianInputLaw n P from
    shortExit_brownian_input_map_dilate n r hr P hB hind]

private theorem product_hasLaw {Ω Ω' X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → X} {g : Ω' → Y} {μ : Measure X} {ν : Measure Y}
    (hf : HasLaw f μ P) (hg : HasLaw g ν Q) :
    HasLaw (fun ω : Ω × Ω' => (f ω.1, g ω.2)) (μ.prod ν) (P.prod Q) := by
  -- Product sampling makes the complete random elements independent.
  exact (indepFun_prod₀ hf.aemeasurable hg.aemeasurable).hasLaw_prod
    (hf.comp measurePreserving_fst.hasLaw) (hg.comp measurePreserving_snd.hasLaw)

/-- An independent original row zero and the whole reverse rectangle have
the exact product law on the common sample space (`eq:BDPstatcoupling`, KH
`cor:BLPP-Burke`, tail route Step 4). -/
theorem shortExit_joint_input_hasLaw (n : ℕ+) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let W := P.map (fun M => rectangleBrownianInput M 0)
    HasLaw (fun ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val =>
      (ω.1, (fun i => boundaryIncrement i ω.2,
        fun i => rectanglePathDilation r hr (rectangleBrownianInput ω.2 i))))
      (W.prod ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
        (rectangleBrownianInputLaw n P))) (W.prod P) := by
  dsimp only
  have hm := brownian_continuousPath_aemeasurable P _
    ((rectangle_input_law n P hB hind).2.2.1 0)
  have := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  exact product_hasLaw HasLaw.id (shortExit_rectangle_input_hasLaw n r hr P hB hind)

private theorem marginal_map_dilate (n : ℕ+) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (i : Fin (n.val + 1)) :
    (P.map (fun M => rectangleBrownianInput M i)).map (rectanglePathDilation r hr) =
      P.map (fun M => rectangleBrownianInput M i) := by
  classical
  have hm (j : Fin (n.val + 1)) := brownian_continuousPath_aemeasurable P _
    ((rectangle_input_law n P hB hind).2.2.1 j)
  have (j : Fin (n.val + 1)) :
      IsProbabilityMeasure (P.map (fun M => rectangleBrownianInput M j)) :=
    (Measure.isProbabilityMeasure_map_iff (hm j)).2 inferInstance
  have he : (rectangleBrownianInputLaw n P).map (Function.eval i) =
      P.map (fun M => rectangleBrownianInput M i) :=
    (measurePreserving_eval (fun j => P.map (fun M => rectangleBrownianInput M j)) i).map_eq
  -- Coordinate projection of the already established whole-vector dilation.
  have hs := congrArg (fun μ => μ.map (Function.eval i))
    (shortExit_brownian_input_map_dilate n r hr P hB hind)
  have hD : Measurable (fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) j =>
      rectanglePathDilation r hr (g j)) := measurable_pi_iff.mpr fun j =>
    (measurable_path_dilation r hr).comp (measurable_pi_apply j)
  rw [Measure.map_map (measurable_pi_apply i) hD, he] at hs
  rw [← he, Measure.map_map (measurable_path_dilation r hr) (measurable_pi_apply i), he]
  exact hs

/-- The original paths consist of an independent row zero and forward KH
increments based at minus the dilated horizon. The same KH sample is used
for every row and time (`eq:BDPstatcoupling`, tail route Step 4). -/
noncomputable def shortExitOriginalInputs (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val) :
    Fin (n.val + 1) → C(ℝ≥0, ℝ) :=
  Fin.cons ω.1 (fun j => rectanglePathDilation r hr
    (forwardIncrementHalfPath (-(((NNReal.mk r hr.le) ^ 2 * T : ℝ≥0) : ℝ))
      (ω.2.val j.castSucc)))

/-- Original row zero is the separately sampled path (`eq:BDPstatcoupling`,
Brownian tail route Step 4). -/
theorem shortExitOriginalInputs_zero (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val) :
    shortExitOriginalInputs n T r hr ω 0 = ω.1 := Fin.cons_zero _ _

/-- Each positive original row uses the prescribed KH coordinate and base
point (`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem shortExitOriginalInputs_succ (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val) (j : Fin n.val) :
    shortExitOriginalInputs n T r hr ω j.succ = rectanglePathDilation r hr
      (forwardIncrementHalfPath (-(((NNReal.mk r hr.le) ^ 2 * T : ℝ≥0) : ℝ))
        (ω.2.val j.castSucc)) := Fin.cons_succ _ _ j

/-- The literal original path vector has the accepted Brownian product law
on the product of its independent row zero and the KH realization
(`eq:BDPstatcoupling`, KH `cor:BLPP-Burke`, tail route Step 4). -/
theorem shortExit_original_input_hasLaw (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    HasLaw (shortExitOriginalInputs n T r hr) (rectangleBrownianInputLaw n P)
      ((P.map (fun M => rectangleBrownianInput M 0)).prod P) := by
  classical
  let A : ℝ≥0 := (NNReal.mk r hr.le) ^ 2 * T
  let ν := fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)
  have hmν (i : Fin (n.val + 1)) := brownian_continuousPath_aemeasurable P _
    ((rectangle_input_law n P hB hind).2.2.1 i)
  have (i : Fin (n.val + 1)) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hmν i)).2 inferInstance
  let f := fun (j : Fin n.val) (M : StationaryOCY.LastPassageModel n.val) =>
    forwardIncrementHalfPath (-(A : ℝ)) (M.val j.castSucc)
  have hfm (j : Fin n.val) : AEMeasurable (f j) P :=
    (continuous_forwardIncrementHalfPath (-(A : ℝ))).measurable.comp_aemeasurable
      (hB j.castSucc).aemeasurable_and_zero_provider.1
  -- Restrict the independent KH coordinates along the injection j ↦ j.castSucc.
  have hfi : iIndepFun f P :=
    (iIndepFun_forwardIncrementHalfPath hind (-(A : ℝ))).precomp (Fin.castSucc_injective _)
  let d := fun j M => rectanglePathDilation r hr (f j M)
  have hdm (j : Fin n.val) : AEMeasurable (d j) P :=
    (measurable_path_dilation r hr).comp_aemeasurable (hfm j)
  have hdi : iIndepFun d P := hfi.comp (fun _ => rectanglePathDilation r hr)
    (fun _ => measurable_path_dilation r hr)
  have hrow (j : Fin n.val) : P.map (d j) = ν j.succ := by
    -- Reanchoring and reversed increments have the same two-sided law.
    let restrict : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun w =>
      w.comp ⟨fun t => (t : ℝ), NNReal.continuous_coe⟩
    have hrestrict : Measurable restrict :=
      (ContinuousMap.continuous_precomp
        ⟨fun t : ℝ≥0 => (t : ℝ), NNReal.continuous_coe⟩).measurable
    have hi := (((hB j.castSucc).reanchor_provider (-(A : ℝ))).1.identDistrib_provider
      ((hB j.succ.rev).reversed_increments 0).1).comp hrestrict
    have he : P.map (f j) = ν j.succ := by
      simpa only [f, restrict, forwardIncrementHalfPath, reversedIncrementHalfPath,
        ν, rectangleBrownianInput, Fin.succ_ne_zero, ite_false, Function.comp_def] using hi.map_eq
    -- Use the projected Brownian dilation law for this individual coordinate.
    change P.map (rectanglePathDilation r hr ∘ f j) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_path_dilation r hr).aemeasurable (hfm j), he]
    exact marginal_map_dilate n r hr P hB hind j.succ
  have hd : HasLaw (fun M j => d j M) (Measure.pi (fun j => ν j.succ)) P := by
    refine ⟨AEMeasurable.of_eval hdm, ?_⟩
    rw [hdi.map_fun_eq_pi_map hdm]
    simp_rw [hrow]
  -- Adjoin row zero using the inverse finite-product splitting at zero.
  have hp := product_hasLaw (HasLaw.id (μ := ν 0)) hd
  have he := (measurePreserving_piFinSuccAbove ν 0).symm
  have he' : HasLaw (fun x : C(ℝ≥0, ℝ) × (Fin n.val → C(ℝ≥0, ℝ)) =>
      Fin.cons x.1 x.2) (rectangleBrownianInputLaw n P)
        ((ν 0).prod (Measure.pi (fun j => ν j.succ))) := by
    simpa only [Fin.zero_succAbove, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero', Equiv.coe_fn_mk,
      rectangleBrownianInputLaw, ν] using he.hasLaw
  exact he'.comp hp

/-- On the same sample, the dilated KH reversed positive rows are exactly
the time and row reversal of the original bulk throughout [0,T], including
both endpoints and the one-row case (`eq:BDPstatcoupling`, tail route Step 4). -/
theorem shortExit_bulk_profiles_eq_reverse (n : ℕ+) (T : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (ω : C(ℝ≥0, ℝ) × StationaryOCY.LastPassageModel n.val)
    (i : Fin (n.val - 1 + 1)) (t : ℝ≥0) (ht : t ≤ T) :
    shortExitBulkProfiles n
      (fun j => rectanglePathDilation r hr (rectangleBrownianInput ω.2 j)) i (t : ℝ) =
    shortExitReverseProfiles T
      (shortExitBulkProfiles n (shortExitOriginalInputs n T r hr ω)) i (t : ℝ) := by
  let c : ℝ≥0 := (NNReal.mk r hr.le) ^ 2
  let j : Fin n.val := ⟨i.rev.val, by have := n.pos; have := i.rev.isLt; omega⟩
  have hi : (⟨i.rev.val + 1, by have := n.pos; omega⟩ : Fin (n.val + 1)) = j.succ := rfl
  have hk : (⟨i.val + 1, by have := n.pos; omega⟩ : Fin (n.val + 1)).rev = j.castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, j]
    omega
  have hz : (⟨i.val + 1, by have := n.pos; omega⟩ : Fin (n.val + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero] at this
    omega
  have hsub : ((T : ℝ) - t) = ((T - t : ℝ≥0) : ℝ) := (NNReal.coe_sub ht).symm
  -- Reverse the local row order; both sides now read the same KH index.
  rw [shortExitBulkProfiles_apply, shortExitReverseProfiles_apply,
    shortExitBulkProfiles_apply, hsub, shortExitBulkProfiles_apply, hi,
    shortExitOriginalInputs_succ, rectanglePathDilation_apply,
    rectanglePathDilation_apply, rectanglePathDilation_apply]
  simp only [rectangleBrownianInput, hz, ite_false, hk, reversedIncrementHalfPath_apply,
    forwardIncrementHalfPath_apply, NNReal.coe_mul]
  -- At T and T-t the common anchoring constant cancels, without path regularity.
  have hT : -((c : ℝ) * T) + (c : ℝ) * T = 0 := by ring
  have ht' : -((c : ℝ) * T) + (c : ℝ) * ((T - t : ℝ≥0) : ℝ) =
      -((c : ℝ) * t) := by rw [NNReal.coe_sub ht]; ring
  change (ω.2.val j.castSucc 0 - ω.2.val j.castSucc (0 - (c : ℝ) * t)) / r =
    (ω.2.val j.castSucc (-((c : ℝ) * T) + (c : ℝ) * T) -
      ω.2.val j.castSucc (-((c : ℝ) * T))) / r -
    (ω.2.val j.castSucc (-((c : ℝ) * T) + (c : ℝ) * ((T - t : ℝ≥0) : ℝ)) -
      ω.2.val j.castSucc (-((c : ℝ) * T))) / r
  rw [hT, ht', zero_sub]
  ring

end PathLaws.DL

end
