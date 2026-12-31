/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-! # Finite transition densities -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.BridgeDisintegrationAux

local notation "𝓦" => C(ℝ≥0, ℝ)

/-- Scaled Brownian increments on an ordered finite grid have the product Gaussian law;
this is the transition-product input for the finite evaluation argument in [BI-4.3]. -/
theorem finite_grid_scaled_increment_law (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v : ℝ≥0) (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (hτ : Monotone τ) :
    (W : Measure 𝓦).map
      (fun w (i : Fin n) => Real.sqrt (v : ℝ) * (w (τ i.succ) - w (τ i.castSucc))) =
      Measure.pi (fun i : Fin n => gaussianReal 0 (v * (τ i.succ - τ i.castSucc))) := by
  have hs : NNReal.mk (Real.sqrt (v : ℝ) ^ 2) (sq_nonneg _) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  have hInd := (hW.hasIndepIncrements n τ hτ).comp
    (fun _ z => Real.sqrt (v : ℝ) * z) (fun _ => by fun_prop)
  have hLaw (i : Fin n) :
      (W : Measure 𝓦).map
        (fun w => Real.sqrt (v : ℝ) * (w (τ i.succ) - w (τ i.castSucc))) =
        gaussianReal 0 (v * (τ i.succ - τ i.castSucc)) := by
    have h := gaussianReal_const_mul
      ((hW.toIsPreBrownianReal.shift (τ i.castSucc)).hasLaw_eval
        (τ i.succ - τ i.castSucc)) (Real.sqrt (v : ℝ))
    simpa only [add_tsub_cancel_of_le (hτ i.castSucc_le_succ), hs, mul_zero] using h.map_eq
  have hm (i : Fin n) : AEMeasurable
      (fun w : 𝓦 => Real.sqrt (v : ℝ) * (w (τ i.succ) - w (τ i.castSucc))) (W : Measure 𝓦) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
      |>.aemeasurable
  have h := hInd.map_fun_eq_pi_map hm
  simpa only [Function.comp_def, hLaw] using h



/-- Brownian values on a finite grid are cumulative sums of the independent Gaussian increments;
this reconstructs the intermediate grid points in the transition-product proof of [BI-4.3]. -/
theorem finite_grid_scaled_level_law (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v : ℝ≥0) (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (hτ : Monotone τ) (h0 : τ 0 = 0) (x : ℝ) :
    (W : Measure 𝓦).map (fun w (i : Fin (n + 1)) => x + Real.sqrt (v : ℝ) * w (τ i)) =
      (Measure.pi (fun i : Fin n => gaussianReal 0 (v * (τ i.succ - τ i.castSucc)))).map
        (fun z (i : Fin (n + 1)) => x + Fin.partialSum z i) := by
  have mPartial (i : Fin (n + 1)) : Measurable (fun z : Fin n → ℝ => Fin.partialSum z i) := by
    induction i using Fin.induction with
    | zero => simpa only [Fin.partialSum_zero] using (measurable_const : Measurable (fun _ : Fin n
      → ℝ => (0 : ℝ)))
    | succ i ih =>
      simp_rw [Fin.partialSum_succ]
      change Measurable ((fun z : Fin n → ℝ => Fin.partialSum z i.castSucc) + fun z => z i)
      exact ih.add (measurable_pi_apply i)
  have mC : Measurable (fun z : Fin n → ℝ => fun i : Fin (n + 1) => x + Fin.partialSum z i) :=
    .of_eval fun i => measurable_const.add (mPartial i)
  have mI : Measurable (fun w : 𝓦 => fun i : Fin n => Real.sqrt (v : ℝ) *
      (w (τ i.succ) - w (τ i.castSucc))) :=
    .of_eval fun _ => ((ContinuousMap.measurable_eval _).sub
      (ContinuousMap.measurable_eval _)).const_mul _
  rw [← finite_grid_scaled_increment_law W hW v n τ hτ, Measure.map_map mC mI]
  apply Measure.map_congr
  filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
  funext i
  have htel (j : Fin (n + 1)) : Real.sqrt (v : ℝ) * w (τ j) =
      Fin.partialSum (fun k : Fin n => Real.sqrt (v : ℝ) *
        (w (τ k.succ) - w (τ k.castSucc))) j := by
    induction j using Fin.induction with
    | zero => simp only [h0, hw, mul_zero, Fin.partialSum_zero]
    | succ j ih =>
      rw [Fin.partialSum_succ, ← ih]
      ring
  change x + Real.sqrt (v : ℝ) * w (τ i) =
    x + Fin.partialSum (fun j : Fin n => Real.sqrt (v : ℝ) * (w (τ j.succ) - w (τ j.castSucc))) i
  rw [htel]

/-- On a strict time grid, the Brownian increment law is the product of its scalar transition
densities; this is the finite-grid density multiplication in [BI-4.3]. -/
theorem finite_grid_scaled_increment_density (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v : ℝ≥0) (hv : 0 < v) (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (hτ : StrictMono τ) :
    (W : Measure 𝓦).map
      (fun w (i : Fin n) => Real.sqrt (v : ℝ) * (w (τ i.succ) - w (τ i.castSucc))) =
      Measure.pi (fun i : Fin n => volume.withDensity
        (gaussianPDF 0 (v * (τ i.succ - τ i.castSucc)))) := by
  rw [finite_grid_scaled_increment_law W hW v n τ hτ.monotone]
  congr 1
  funext i
  exact gaussianReal_of_var_ne_zero _
    (mul_ne_zero hv.ne' (tsub_pos_iff_lt.mpr (hτ i.castSucc_lt_succ)).ne')
/-- Finite Brownian observations are the cumulative-sum image of the product of transition
densities, as used before integrating intermediate points in [BI-4.3]. -/
theorem finite_grid_scaled_level_density (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v : ℝ≥0) (hv : 0 < v) (n : ℕ) (τ : Fin (n + 1) → ℝ≥0)
    (hτ : StrictMono τ) (h0 : τ 0 = 0) (x : ℝ) :
    (W : Measure 𝓦).map (fun w (i : Fin (n + 1)) => x + Real.sqrt (v : ℝ) * w (τ i)) =
      (Measure.pi (fun i : Fin n => volume.withDensity
        (gaussianPDF 0 (v * (τ i.succ - τ i.castSucc))))).map
          (fun z (i : Fin (n + 1)) => x + Fin.partialSum z i) := by
  rw [finite_grid_scaled_level_law W hW v n τ hτ.monotone h0 x]
  congr 2
  funext i
  exact gaussianReal_of_var_ne_zero _
    (mul_ne_zero hv.ne' (tsub_pos_iff_lt.mpr (hτ i.castSucc_lt_succ)).ne')


/-- Continuous bounded nonnegative integral sections that agree after integration over every
finite-measure endpoint set agree at every endpoint. This removes the endpoint null set in
finite-grid Brownian disintegration in [BI-4.3]. -/
theorem lintegral_sections_eq_everywhere {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F G : ℝ → Ω → ℝ)
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hFc : ∀ w, Continuous (fun y => F y w)) (hGc : ∀ w, Continuous (fun y => G y w))
    (C D : ℝ) (hFb : ∀ y w, ‖F y w‖ ≤ C) (hGb : ∀ y w, ‖G y w‖ ≤ D)
    (hFn : ∀ y w, 0 ≤ F y w) (hGn : ∀ y w, 0 ≤ G y w)
    (hs : ∀ s : Set ℝ, MeasurableSet s → volume s < ∞ →
      (∫⁻ y in s, ∫⁻ w, ENNReal.ofReal (F y w) ∂P) =
        ∫⁻ y in s, ∫⁻ w, ENNReal.ofReal (G y w) ∂P) :
    ∀ y, (∫⁻ w, ENNReal.ofReal (F y w) ∂P) = ∫⁻ w, ENNReal.ofReal (G y w) ∂P := by
  have mF (y : ℝ) : Measurable (F y) := hF.comp (measurable_const.prodMk measurable_id)
  have mG (y : ℝ) : Measurable (G y) := hG.comp (measurable_const.prodMk measurable_id)
  have iF (y : ℝ) : Integrable (F y) P :=
    (integrable_const C).mono' (mF y).aestronglyMeasurable (Filter.Eventually.of_forall (hFb y))
  have iG (y : ℝ) : Integrable (G y) P :=
    (integrable_const D).mono' (mG y).aestronglyMeasurable (Filter.Eventually.of_forall (hGb y))
  have cF : Continuous (fun y => ∫ w, F y w ∂P) :=
    continuous_of_dominated (fun y => (mF y).aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall (hFb y)) (integrable_const C)
      (Filter.Eventually.of_forall hFc)
  have cG : Continuous (fun y => ∫ w, G y w ∂P) :=
    continuous_of_dominated (fun y => (mG y).aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall (hGb y)) (integrable_const D)
      (Filter.Eventually.of_forall hGc)
  have eF (y : ℝ) := ofReal_integral_eq_lintegral_ofReal (iF y) (Filter.Eventually.of_forall (hFn
    y))
  have eG (y : ℝ) := ofReal_integral_eq_lintegral_ofReal (iG y) (Filter.Eventually.of_forall (hGn
    y))
  have he := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (show Measurable (fun y => ∫⁻ w, ENNReal.ofReal (F y w) ∂P) from
      hF.ennreal_ofReal.lintegral_prod_right)
    (show Measurable (fun y => ∫⁻ w, ENNReal.ofReal (G y w) ∂P) from
      hG.ennreal_ofReal.lintegral_prod_right) hs
  have hr : (fun y => ∫ w, F y w ∂P) =ᵐ[volume] (fun y => ∫ w, G y w ∂P) := by
    filter_upwards [he] with y hy
    rw [← eF, ← eG] at hy
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hFn y)) (integral_nonneg (hGn y))).mp hy
  have hEq := (cF.ae_eq_iff_eq volume cG).mp hr
  intro y
  rw [← eF, ← eG, congrFun hEq y]


/-- Any finite collection of observations before `a` can be placed in a strict grid containing
zero and `a`; this supplies ordered evaluation events for [BI-4.3]. -/
theorem exists_finite_grid_refinement {ι : Type*} [Finite ι] (a : ℝ≥0)
    (τ : ι → ℝ≥0) (hτ : ∀ i, τ i ≤ a) :
    ∃ n : ℕ, ∃ t : Fin (n + 1) → ℝ≥0, StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = a ∧
      ∃ r : ι → Fin (n + 1), ∀ i, t (r i) = τ i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := insert (0 : ℝ≥0) (insert a (Finset.univ.image τ))
  have hS0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
  have hSa : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hPos : 0 < S.card := Finset.card_pos.mpr ⟨0, hS0⟩
  let n := S.card - 1
  have hn : S.card = n + 1 := (Nat.sub_add_cancel hPos).symm
  let e := S.orderIsoOfFin hn
  let t := fun i : Fin (n + 1) => (e i).val
  have hBound (j : S) : (j : ℝ≥0) ≤ a := by
    rcases Finset.mem_insert.mp j.property with hj | hj
    · exact hj ▸ zero_le
    rcases Finset.mem_insert.mp hj with hj | hj
    · exact hj.le
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    exact hi ▸ hτ i
  refine ⟨n, t, e.strictMono, ?_, ?_, (fun i => e.symm ⟨τ i, ?_⟩), ?_⟩
  · apply le_antisymm ?_ zero_le
    have h := e.monotone (Fin.zero_le (e.symm ⟨0, hS0⟩))
    change (e 0).val ≤ (e (e.symm ⟨0, hS0⟩)).val at h
    simpa only [e.apply_symm_apply] using h
  · apply le_antisymm (hBound _) ?_
    have h := e.monotone (Fin.le_last (e.symm ⟨a, hSa⟩))
    change (e (e.symm ⟨a, hSa⟩)).val ≤ (e (Fin.last n)).val at h
    simpa only [e.apply_symm_apply] using h
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ
    (Finset.mem_univ i)))
  · intro i
    exact congrArg Subtype.val (e.apply_symm_apply _)


/-- On an ordered observation grid, multiply the Brownian transition product by the final
transition density and integrate the intermediate grid points. This is the joint endpoint
formula used for the prefix density in [BI-4.3]. -/
theorem finite_grid_terminal_transition (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T a : ℝ≥0) (hv : 0 < v) (ha : a < T) (x : ℝ)
    (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (hτ : StrictMono τ)
    (h0 : τ 0 = 0) (hlast : τ (Fin.last n) = a)
    (H : ((Fin (n + 1) → ℝ) × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ w, H ((fun i => x + Real.sqrt (v : ℝ) * w (τ i)), x + Real.sqrt (v : ℝ) * w T)
      ∂(W : Measure 𝓦)) =
    ∫⁻ w, ∫⁻ y, ENNReal.ofReal (gaussianPDFReal (x + Real.sqrt (v : ℝ) * w a) (v * (T - a)) y) *
      H ((fun i => x + Real.sqrt (v : ℝ) * w (τ i)), y) ∂volume ∂(W : Measure 𝓦) := by
  let B := fun w : 𝓦 => fun i : Fin (n + 1) => x + Real.sqrt (v : ℝ) * w (τ i)
  let D := fun w : 𝓦 => Real.sqrt (v : ℝ) * (w T - w a)
  let Q := Measure.pi (fun i : Fin n => volume.withDensity (gaussianPDF 0 (v * (τ i.succ - τ
    i.castSucc))))
  let C := fun z : Fin n → ℝ => fun i : Fin (n + 1) => x + Fin.partialSum z i
  have mB : Measurable B := .of_eval fun _ =>
    measurable_const.add ((ContinuousMap.measurable_eval _).const_mul _)
  have mD : Measurable D :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  have hPast (i : Fin (n + 1)) : τ i ≤ a := hlast ▸ hτ.monotone (Fin.le_last i)
  -- The earlier observations and final independent increment supply the full transition product.
  have hInd : IndepFun B D (W : Measure 𝓦) := by
    have h := (hW.indepFun_shift a).symm.comp
      (show Measurable (fun z : Set.Iic a → ℝ => fun i : Fin (n + 1) =>
        x + Real.sqrt (v : ℝ) * z ⟨τ i, hPast i⟩) from
        .of_eval fun _ => measurable_const.add ((measurable_pi_apply _).const_mul _))
      (show Measurable (fun z : ℝ≥0 → ℝ => Real.sqrt (v : ℝ) * z (T - a)) from
        (measurable_pi_apply _).const_mul _)
    simpa only [Function.comp_def, add_tsub_cancel_of_le ha.le] using h
  have hDLaw : (W : Measure 𝓦).map D = gaussianReal 0 (v * (T - a)) := by
    have hs : NNReal.mk (Real.sqrt (v : ℝ) ^ 2) (sq_nonneg _) = v := by
      apply NNReal.eq
      exact Real.sq_sqrt v.coe_nonneg
    have h := gaussianReal_const_mul ((hW.toIsPreBrownianReal.shift a).hasLaw_eval (T - a))
      (Real.sqrt (v : ℝ))
    simpa only [D, add_tsub_cancel_of_le ha.le, hs, mul_zero] using h.map_eq
  have hGrid : (W : Measure 𝓦).map B = Q.map C :=
    finite_grid_scaled_level_density W hW v hv n τ hτ h0 x
  have hPair := hInd.map_prod_eq_prod_map_map mB.aemeasurable mD.aemeasurable
  rw [hGrid, hDLaw] at hPair
  let J := fun p : (Fin (n + 1) → ℝ) × ℝ => H (p.1, p.1 (Fin.last n) + p.2)
  have mJ : Measurable J := hH.comp (measurable_fst.prodMk
    (((measurable_pi_apply _).comp measurable_fst).add measurable_snd))
  have hShift (b : Fin (n + 1) → ℝ) :
      (∫⁻ z, H (b, b (Fin.last n) + z) ∂gaussianReal 0 (v * (T - a))) =
        ∫⁻ y, ENNReal.ofReal (gaussianPDFReal (b (Fin.last n)) (v * (T - a)) y) * H (b, y) := by
    have mHb : Measurable (fun y : ℝ => H (b, y)) := hH.comp measurable_prodMk_left
    have mAdd : Measurable (fun z : ℝ => b (Fin.last n) + z) := measurable_const.add measurable_id
    rw [← lintegral_map mHb mAdd,
      gaussianReal_map_const_add, zero_add,
      gaussianReal_of_var_ne_zero _ (mul_ne_zero hv.ne' (tsub_pos_iff_lt.mpr ha).ne')]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (hH.comp measurable_prodMk_left)
  have mInner : Measurable (fun b : Fin (n + 1) → ℝ => ∫⁻ z,
      H (b, b (Fin.last n) + z) ∂gaussianReal 0 (v * (T - a))) :=
    mJ.lintegral_prod_right'
  have mPartial (i : Fin (n + 1)) : Measurable (fun z : Fin n → ℝ => Fin.partialSum z i) := by
    induction i using Fin.induction with
    | zero => simpa only [Fin.partialSum_zero] using
        (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
    | succ i ih =>
      simp_rw [Fin.partialSum_succ]
      change Measurable ((fun z : Fin n → ℝ => Fin.partialSum z i.castSucc) + fun z => z i)
      exact ih.add (measurable_pi_apply i)
  have mC : Measurable C := .of_eval fun i => measurable_const.add (mPartial i)
  have mFinal : Measurable (fun b : Fin (n + 1) → ℝ => ∫⁻ y,
      ENNReal.ofReal (gaussianPDFReal (b (Fin.last n)) (v * (T - a)) y) * H (b, y)) := by
    simpa only [hShift] using mInner
  calc
    _ = ∫⁻ w, J (B w, D w) ∂(W : Measure 𝓦) := by
      apply lintegral_congr
      intro w
      congr 1
      ext
      · rfl
      · dsimp [B, D]
        rw [hlast]
        ring
    _ = ∫⁻ p, J p ∂((W : Measure 𝓦).map (fun w => (B w, D w))) :=
      (lintegral_map mJ (mB.prodMk mD)).symm
    _ = ∫⁻ b, ∫⁻ z, H (b, b (Fin.last n) + z) ∂gaussianReal 0 (v * (T - a)) ∂Q.map C := by
      rw [hPair, lintegral_prod J mJ.aemeasurable]
    _ = ∫⁻ b, ∫⁻ z, H (C b, C b (Fin.last n) + z)
        ∂gaussianReal 0 (v * (T - a)) ∂Q := lintegral_map mInner mC
    _ = ∫⁻ b, ∫⁻ y, ENNReal.ofReal (gaussianPDFReal (C b (Fin.last n)) (v * (T - a)) y) *
        H (C b, y) ∂volume ∂Q := by simp only [hShift]
    _ = _ := by
      rw [← lintegral_map mFinal mC, ← hGrid, lintegral_map mFinal mB]
      simp only [B, hlast]


/-- A Gaussian transition density is bounded by its normalizing factor, as used for dominated
endpoint limits in the finite-grid argument of [BI-4.3]. -/
theorem gaussianPDFReal_le_normalizer (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDFReal m v y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  unfold gaussianPDFReal
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Bounded nonnegative grid tests times a transition density have a uniform dominating
constant, as used in [BI-4.3]. -/
theorem gaussianPDFReal_mul_nnreal_norm_le (m : ℝ) (v : ℝ≥0) (y : ℝ)
    (z : ℝ≥0) (C : ℝ) (hz : (z : ℝ) ≤ C) :
    ‖gaussianPDFReal m v y * (z : ℝ)‖ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * C := by
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) z.coe_nonneg)]
  exact mul_le_mul (gaussianPDFReal_le_normalizer _ _ _) hz z.coe_nonneg (by positivity)


end PathLaws.BridgeDisintegrationAux

end
