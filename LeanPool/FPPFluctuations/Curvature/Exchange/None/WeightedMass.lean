/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The weighted measure on site pairs and the mass of the reference sample. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem none_pairMeasure_integral {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    [MeasurableSpace ι]
    (I : Finset ι) (P : Measure Ω) (W : ι → Ω → ℝ≥0∞) (hW : ∀ i, Measurable (W i))
    (f : ι × Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂(∑ i ∈ I,
      (P.withDensity (W i)).map (fun x => (i, x)))) =
      ∑ i ∈ I, ∫⁻ z, W i z * f (i, z) ∂P := by
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Measurable (fun x : Ω => (i, x)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hf hi]
  exact lintegral_withDensity_eq_lintegral_mul P (hW i) (show Measurable (fun z => f (i,
    z)) from hf.comp hi)

theorem none_measure_sections {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (I : Finset ι) (P : Measure Ω) (W : ι → Ω → ℝ≥0∞) (hW : ∀ i, Measurable (W i))
    (A : ι × Ω → Prop) (hA : ∀ i, MeasurableSet {z | A (i, z)}) :
    (∑ i ∈ I, (P.withDensity (W i)).map (fun x => (i, x))) {z | A z} =
      ∑ i ∈ I, ∫⁻ z, W i z * ({z | A (i, z)} : Set Ω).indicator 1 z ∂P := by
  let f : ι × Ω → ℝ≥0∞ := {z | A z}.indicator 1
  have hf : Measurable f := measurable_from_prod_countable_right fun i =>
    measurable_const.indicator (hA i)
  have hm : MeasurableSet {z | A z} := by
    have he : {z | A z} = f ⁻¹' {1} := by
      ext z
      by_cases hz : A z <;> simp [f, Set.indicator, hz]
    rw [he]
    exact hf (measurableSet_singleton _)
  rw [← lintegral_indicator_one hm, none_pairMeasure_integral I P W hW f hf]
  rfl

theorem none_ref_data (μ : PtNorm 1) (t h₀ : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h₂ : 2 ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000))
    (hW : 1 ≤ scaleW μ ((k : ℝ) ^ 20) t) :
    let pr := refProblem μ t (h₀ / 100) k
    pr.q = respTilt μ k t 0 ∧
    respLayers (h₀ / 100) k ≤ pr.m ∧ pr.m < 2 * respLayers (h₀ / 100) k ∧
    (∀ J, (pr.grp J).Nonempty) ∧
    (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) *
      scaleW μ ((k : ℝ) ^ 20) t) ∧
    (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
      scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) ∧
    (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) ∧ (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) := by
  let a := h₀ / 20000
  let n : ℝ := (k : ℝ) ^ 20
  let W := scaleW μ n t
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn : 0 < n := pow_pos hk' _
  have hW₀ : 0 ≤ W := by linarith only [hW]
  have hfloor₀ : (0 : ℝ) ≤ (⌊W⌋ : ℤ) := by exact_mod_cast Int.floor_nonneg.mpr hW₀
  have hhalf : W / 2 ≤ (⌊W⌋ : ℤ) := by
    by_cases hw₂ : 2 ≤ W
    · linarith only [Int.lt_floor_add_one W, hw₂]
    · have hft : (1 : ℤ) ≤ ⌊W⌋ := Int.le_floor.mpr (by simpa only [Int.cast_one] using (show 1 ≤
      W from hW))
      have hfr : (1 : ℝ) ≤ (⌊W⌋ : ℤ) := by exact_mod_cast hft
      linarith only [hfr, hw₂]
  have hwin : W ≤ n ^ a * W :=
    le_mul_of_one_le_left hW₀ (by linarith only [h₂])
  have hsep : n ^ (-a) * W ≤ (⌊W⌋ : ℤ) := by
    rw [Real.rpow_neg hn.le]
    calc
      (n ^ a)⁻¹ * W ≤ 2⁻¹ * W :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) h₂) hW₀
      _ = W / 2 := by ring
      _ ≤ _ := hhalf
  refine ⟨by simp [refProblem, respTilt], le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : 0 < respLayers (h₀ / 100) k := by
      unfold respLayers
      exact Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos (pow_pos hk' _) _) (pow_pos hk' _))
    change respLayers (h₀ / 100) k < 2 * respLayers (h₀ / 100) k
    omega
  · intro J
    cases J <;> exact Finset.singleton_nonempty _
  · intro J y hy
    cases J
    · have hy' : y = 0 := Finset.mem_singleton.mp hy
      subst y
      simpa only [Int.cast_zero, abs_zero] using hW₀.trans hwin
    · have hy' : y = ⌊W⌋ := Finset.mem_singleton.mp hy
      subst y
      simpa only [abs_of_nonneg hfloor₀] using (Int.floor_le W).trans hwin
  · intro y hy y' hy'
    have hya : y = 0 := Finset.mem_singleton.mp hy
    have hyb : y' = ⌊W⌋ := Finset.mem_singleton.mp hy'
    subst y y'
    simpa only [Int.cast_zero, sub_zero] using hsep
  · exact fun _ _ _ => le_rfl
  · intro J
    cases J
    · exact ⟨0, Finset.mem_singleton_self _, rfl⟩
    · exact ⟨⌊W⌋, Finset.mem_singleton_self _, rfl⟩

theorem none_lambda_nonneg (μ : PtNorm 1) (t : ℝ) (k : ℕ) (B₀ : ℝ)
    (pr : LayerProblem) (z : RSample) (o : Site) :
    0 ≤ siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
      (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) z o := by
  have hb : 0 ≤ lagWindow μ t B₀ (k ^ 20) (k ^ 19) := by
    unfold lagWindow scaleR
    exact mul_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
      (Real.sSup_nonneg fun _ h => h.1.le)
  unfold siteLambda siteXabs siteY
  refine add_nonneg (mul_nonneg (by positivity) ?_) (by split_ifs <;> norm_num)
  exact intervalIntegral.integral_nonneg (by linarith only [hb]) (fun _ _ => abs_nonneg _)

theorem none_ref_weight_eq_zero (μ : PtNorm 1) (t h₀ B₀ : ℝ) (k : ℕ) (pr : LayerProblem)
    (o : Site) (z : RSample) (ho : o.1 ≠ 0) (hW : scaleW μ ((k : ℝ) ^ 20) t < 1)
    (huniq : ∃! W : FullWalk (k ^ 19) (refProblem μ t (h₀ / 100) k).m,
      IsLexOptimal μ t (k ^ 19) (refProblem μ t (h₀ / 100) k) .A z W) :
    pairWeight μ t k h₀ B₀ pr true o z = 0 := by
  let ref := refProblem μ t (h₀ / 100) k
  let L := k ^ 19
  let d := respShift μ k t
  let bL := lagWindow μ t B₀ (k ^ 20) L
  let ω := primaryField z
  have hfloor : ⌊scaleW μ ((k : ℝ) ^ 20) t⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by simp only [Int.cast_zero]; unfold scaleW; positivity,
      by simpa only [Int.cast_zero, zero_add] using hW⟩
  have harr (i : ℕ) (y : ℤ) : arrival μ t L ref .A ω i y = arrival μ t L ref .B ω i y := by
    induction i generalizing y with
    | zero => simp [arrival, ref, refProblem, hfloor]
    | succ i ih => simp only [arrival, ih]
  have hc (v : ℝ) : ¬ ContribOK μ t L d (k ^ 20) ref bL z o v := by
    rintro ⟨⟨j, _, hj, htie, _⟩, _⟩
    have hh (y : ℤ) : ((arrival μ t L ref .A ω o.1 y).toReal : EReal) =
        arrival μ t L ref .A ω o.1 y := by
      have hy := htie y
      change arrival μ t L ref .A ω o.1 y ≠ arrival μ t L ref .B ω o.1 y + _ at hy
      rw [← harr] at hy
      exact EReal.coe_toReal (fun h => hy (by simp [h])) (fun h => hy (by simp [h]))
    have hl (y : ℤ) : LabelOne μ t L ref ω o.1 v y ↔ 0 < v := by
      have hlt : arrival μ t L ref .A ω o.1 y < arrival μ t L ref .A ω o.1 y + (v : EReal) ↔
        0 < v := by
        have hy := hh y
        generalize arrival μ t L ref .A ω o.1 y = u at hy ⊢
        rw [← hy, ← EReal.coe_add, EReal.coe_lt_coe_iff, lt_add_iff_pos_right]
      change (_ ∨ (o.1 ≠ 0 ∧ arrival μ t L ref .A ω o.1 y < arrival μ t L ref .B ω o.1 y + _)) ↔ _
      rw [← harr o.1 y]
      simp only [ho, false_and, false_or, hlt, and_iff_right ho]
    change cutoff μ t L ref ω o.1 v = _ at hj
    rw [cutoff, ite_eq_right ho] at hj
    by_cases hv : 0 < v
    · have hn : (((j + 1 : ℤ) : ℝ) : EReal) ≤ ((j : ℝ) : EReal) := by
        rw [← hj]
        exact le_sSup ⟨j + 1, (hl _).2 hv, rfl⟩
      simp only [EReal.coe_le_coe_iff, Int.cast_add, Int.cast_one] at hn
      linarith only [hn]
    · have hn : {u : EReal | ∃ y : ℤ, LabelOne μ t L ref ω o.1 v y ∧
          u = ((y : ℝ) : EReal)} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, hl, hv, false_and, exists_false, mem_empty_iff_false]
      rw [hn, sSup_empty] at hj
      exact EReal.coe_ne_bot _ hj.symm
  have hx : siteXabs μ t L d (k ^ 20) ref bL z o = 0 := by
    simp only [siteXabs, siteR, hc, ite_false, abs_zero, intervalIntegral.integral_zero, mul_zero]
  have hop (W : FullWalk L ref.m) :
      IsLexOptimal μ t L ref .B z W ↔ IsLexOptimal μ t L ref .A z W := by
    have he (y : ℤ) : arrival μ t L ref .A (primaryField z) 0 y =
        arrival μ t L ref .B (primaryField z) 0 y := harr 0 y
    simp only [IsLexOptimal, fullValue, levelMin, ← he]
  have hy : siteY μ t L d ref z o = 0 := by
    rw [siteY]
    split_ifs with he
    · obtain ⟨WA, WB, hA, hB, hdis, _⟩ := he
      obtain ⟨W, _, hW⟩ := huniq
      exact (hdis 0 (Nat.zero_le _) (by rw [hW WA hA, hW WB ((hop WB).1 hB)])).elim
    · rfl
  change ENNReal.ofReal (siteLambda μ t L d (k ^ 20) ref bL z o) = 0
  rw [siteLambda, hx, hy, add_zero, ENNReal.ofReal_zero]

theorem none_exchangeMass_one (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (Λ : Bool → Site → RSample → ℝ)
    (hΛ : ∀ e o z, pairWeight μ t k h₀ B₀ pr e o z = ENNReal.ofReal (Λ e o z))
    (hpos : ∀ e o z, 0 ≤ Λ e o z)
    (O : Bool → Finset Site)
    (hO : O false = siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m)
    (hO' : O true = siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k))
    (hI : ∀ e o, o ∈ O e → Integrable (Λ e o) (sampleLaw F))
    {M : ℝ} (hM : ∀ e, (∑ o ∈ O e, ∫ z, Λ e o z ∂sampleLaw F) ≤ M) :
    exchangeMass F μ t k h₀ B₀ pr (fun _ _ _ => 1) ≤ ENNReal.ofReal (M * M) := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let f e o := ENNReal.ofReal ∘ Λ e o
  have hprod (o : Site) (ho : o ∈ O false) (q : Site) (hq : q ∈ O true) :
      (∫⁻ z, f false o (sampleOf false z) * f true q (sampleOf true z) ∂pairLaw F) =
        (∫⁻ z, f false o z ∂sampleLaw F) * ∫⁻ z, f true q z ∂sampleLaw F := by
    have hf e r (hr : r ∈ O e) : AEMeasurable (f e r) (sampleLaw F) :=
      (hI e r hr).aemeasurable.ennreal_ofReal
    have hp := measurePreserving_sampleOf F
    have hm := ((hf false o ho).comp_fst).mul ((hf true q hq).comp_snd)
    rw [← lintegral_map' (f := fun z : RSample × RSample => f false o z.1 * f true q z.2)
      (hp.map_eq.symm ▸ hm) hp.measurable.aemeasurable, hp.map_eq,
      lintegral_prod_mul (hf false o ho) (hf true q hq)]
  have hs e : (∑ o ∈ O e, ∫⁻ z, f e o z ∂sampleLaw F) ≤ ENNReal.ofReal M := by
    have he (o : Site) (ho : o ∈ O e) : (∫⁻ z, f e o z ∂sampleLaw F) =
        ENNReal.ofReal (∫ z, Λ e o z ∂sampleLaw F) :=
      (ofReal_integral_eq_lintegral_ofReal (hI e o ho) (ae_of_all _ (hpos e o))).symm
    rw [Finset.sum_congr rfl he, ← ENNReal.ofReal_sum_of_nonneg
      (fun o _ => integral_nonneg (hpos e o))]
    exact ENNReal.ofReal_le_ofReal (hM e)
  unfold exchangeMass pairMass
  rw [← hO, ← hO']
  simp_rw [mul_one, hΛ]
  calc
    _ = (∑ o ∈ O false, ∫⁻ z, f false o z ∂sampleLaw F) *
        (∑ q ∈ O true, ∫⁻ z, f true q z ∂sampleLaw F) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o ho => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => hprod o ho q hq
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal M := mul_le_mul' (hs false) (hs true)
    _ = _ := (ENNReal.ofReal_mul ((Finset.sum_nonneg fun o _ =>
      integral_nonneg (hpos false o)).trans (hM false))).symm

end FPPCurvature
