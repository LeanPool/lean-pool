/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedWitness
public import LeanPool.C173.C173NativeSpringActualFubiniMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Fubini for four measured probes and arbitrary original finite mean-slot products -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

private theorem finite_occurrence_norm_pow_integrable {X L : Type} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {r : L → X → ℝ} (w : List L)
    (hM : ∀ i, AEMeasurable (r i) ν)
    (hI : ∀ i (n : ℕ), Integrable (fun x ↦ ‖r i x‖ ^ n) ν) :
    ∀ n : ℕ, Integrable (fun x ↦ ‖C173.Call29.occurrenceProduct (fun i ↦ r i x) w‖^n) ν := by
  have hm (w : List L) : AEMeasurable (fun x ↦ C173.Call29.occurrenceProduct (fun i ↦ r i x)
    w) ν := by
    induction w with
    | nil => exact aemeasurable_const
    | cons i w ih => exact (hM i).mul ih
  induction w with
  | nil =>
    intro n
    simpa only [C173.Call29.occurrenceProduct, norm_one, one_pow] using (integrable_const (μ
      := ν) (1 : ℝ))
  | cons i w ih =>
    intro n
    let A (x : X) := ‖r i x‖^n
    let B (x : X) := ‖C173.Call29.occurrenceProduct (fun j ↦ r j x) w‖^n
    have hA : Integrable (fun x ↦ (A x) ^ 2) ν := by
      simpa only [A, ← pow_mul] using hI i (n * 2)
    have hB : Integrable (fun x ↦ (B x) ^ 2) ν := by
      simpa only [B, ← pow_mul] using ih (n * 2)
    refine (hA.add hB).mono' ((hm (i::w)).norm.pow_const n).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have ha : 0 ≤ A x := pow_nonneg (norm_nonneg _) _
    have hb : 0 ≤ B x := pow_nonneg (norm_nonneg _) _
    change ‖‖r i x * C173.Call29.occurrenceProduct (fun j ↦ r j x) w‖^n‖ ≤ (A x) ^ 2 + (B x) ^ 2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, mul_pow]
    change A x * B x ≤ (A x) ^ 2 + (B x) ^ 2
    nlinarith [sq_nonneg (A x-B x), mul_nonneg ha hb]

private theorem fubini_occurrence_map {I J : Type} (f : I → J) (r : J → ℝ) (l : List I) :
    C173.Call29.occurrenceProduct r (l.map f) = C173.Call29.occurrenceProduct (fun i ↦ r (f
      i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, C173.Call29.occurrenceProduct, ih]

private theorem fubini_occurrence_append {J : Type} (r : J → ℝ) (u v : List J) :
    C173.Call29.occurrenceProduct r (u++v) =
      C173.Call29.occurrenceProduct r u * C173.Call29.occurrenceProduct r v := by
  induction u with
  | nil => simp [C173.Call29.occurrenceProduct]
  | cons i u ih => simp only [List.cons_append, C173.Call29.occurrenceProduct, ih, mul_assoc]

private theorem fubini_occurrence_measurable {X J : Type} [MeasurableSpace X]
    {r : J → X → ℝ} (hr : ∀ i, Measurable (r i)) (l : List J) :
    Measurable (fun x ↦ C173.Call29.occurrenceProduct (fun i ↦ r i x) l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih => exact (hr i).mul ih

/-- On the original scalar observation law and original time measure,
every finite repeated-slot monomial times the four measured probes and
a bounded scalar time coefficient is jointly integrable. This applies to
the native transformed row after separating only its time-dependent
covariance/flag factors, including the physical endpoint atoms. -/
theorem nativeProfile_four_bridge_actual_joint_integrable {ι Ω D S : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Measure S} [IsFiniteMeasure τ]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (d : D → S → Horizon (H : ℝ)) (hd : ∀ i, Measurable (d i)) (w : List D)
    (C : S → ℝ) (hC : Measurable C) (M : ℝ) (hM : ∀ t, ‖C t‖ ≤ M) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    Integrable (fun z : Call34.BrightPath H × S ↦
      C z.2 * (W z.1 * C173.Call29.occurrenceProduct (fun i ↦ z.1 (d i z.2)) w)) (ν.prod τ) := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let q (ω : Ω) : Call34.BrightPath H := Call34.observe (R.stateSegment H ω)
  let J := Fin 4 × Fin 3
  let e (j : J) : Horizon (H : ℝ) := if j.2 = 0 then a j.1 else if j.2 = 1 then b j.1 else c j.1
  let A (i : Fin 4) : J := (i, 0)
  let B (i : Fin 4) : J := (i, 1)
  let E (i : Fin 4) : J := (i, 2)
  let U (i : Fin 4) := measuredBrightBridge α (fun t : Horizon (H : ℝ) ↦ (t : ℝ))
    (fun t (y : Call34.BrightPath H) ↦ y t) (a i) (b i) (c i)
  obtain ⟨hG, _⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT R hRi hH e
  have hAug := nativeProfile_bridge_augment α (fun j ↦ (e j : ℝ))
    (fun j w ↦ q w (e j)) A B E hG
  have hUg (i : Fin 4) : HasGaussianLaw (fun w ↦ U i (q w)) P := by
    refine (hAug.eval (Sum.inl i)).congr ?_
    exact Eventually.of_forall fun _ ↦ rfl
  let f : Fin 4 ⊕ D → Ω × S → ℝ := Sum.elim
    (fun i z ↦ U i (q z.1)) (fun i z ↦ q z.1 (d i z.2))
  have hfM (i : Fin 4 ⊕ D) : AEMeasurable (f i) (P.prod τ) := by
    rcases i with i | i
    · exact (hUg i).aemeasurable.comp_fst
    · exact actual_bright_window_joint_aemeasurable R hH (d i) (hd i)
  have hfI (i : Fin 4 ⊕ D) (n : ℕ) : Integrable (fun z ↦ ‖f i z‖^n) (P.prod τ) := by
    rcases i with i | i
    · exact (((hUg i).memLp (p := (n : ℝ≥0∞)) (by simp)).integrable_norm_pow').comp_fst τ
    · exact actual_bright_window_joint_norm_pow_integrable G h16 hα hκ hT R hRi hH (d i) (hd i) n
  let l : List (Fin 4 ⊕ D) := (List.ofFn Sum.inl)++w.map Sum.inr
  let F (z : Call34.BrightPath H × S) := W z.1 * C173.Call29.occurrenceProduct (fun i ↦ z.1
    (d i z.2)) w
  have hRep (z : Ω × S) : C173.Call29.occurrenceProduct (fun i ↦ f i z) l = F (Prod.map q id
    z) := by
    simp only [l, List.ofFn_eq_map, fubini_occurrence_append, fubini_occurrence_map]
    rfl
  have hObs : Measurable (Call34.observe (ι := ι) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  have hState : AEMeasurable (R.stateSegment H) P := R.stateSegment_aemeasurable
    (NNReal.coe_pos.mpr hH)
  have hq : AEMeasurable q P := hObs.comp_aemeasurable hState
  have hMap : ν = P.map q := hObs.aemeasurable.map_map_of_aemeasurable hState
  have hMapProd : ν.prod τ = (P.prod τ).map (Prod.map q id) := by
    rw [hMap]
    simpa only [Measure.map_id] using
      Measure.map_prod_map_of_aemeasurable P τ hq (measurable_id.aemeasurable : AEMeasurable
        (id : S → S) τ)
  have hQ : AEMeasurable (Prod.map q (id : S → S)) (P.prod τ) := by fun_prop
  have hF : Measurable F := (nativeProfileFourBridgeProbe_continuous α a b c).measurable.comp
      measurable_fst |>.mul
      (fubini_occurrence_measurable (fun i ↦ continuous_eval.measurable.comp
        (measurable_fst.prodMk ((hd i).comp measurable_snd))) w)
  have hFI : Integrable F (ν.prod τ) := by
    rw [hMapProd, integrable_map_measure hF.aestronglyMeasurable hQ]
    have hm := finite_occurrence_norm_pow_integrable l hfM hfI 1
    have hm' : Integrable (fun x ↦ ‖(F ∘ (Prod.map q id)) x‖) (P.prod τ) :=
      (by simpa only [Function.comp_apply, ← hRep, pow_one] using hm)
    exact (integrable_norm_iff (hF.comp_aemeasurable hQ).aestronglyMeasurable).mp hm'
  change Integrable (fun z : Call34.BrightPath H × S ↦ C z.2 * F z) (ν.prod τ)
  exact (hFI.norm.const_mul M).mono'
    ((hC.comp measurable_snd).mul hF).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM z.2) (norm_nonneg _))

/-- Fubini on the actual observed harmonic readout and the original
tuple time measure. The product W is taken on the same observed
path on both sides. -/
theorem nativeProfile_four_bridge_actual_joint_Fubini {ι Ω D S : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Measure S} [IsFiniteMeasure τ]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (d : D → S → Horizon (H : ℝ)) (hd : ∀ i, Measurable (d i)) (w : List D)
    (C : S → ℝ) (hC : Measurable C) (M : ℝ) (hM : ∀ t, ‖C t‖ ≤ M) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, (∫ s, C s * (W y * C173.Call29.occurrenceProduct (fun i ↦ y (d i s)) w) ∂τ) ∂ν) =
      ∫ s, (∫ y, C s * (W y * C173.Call29.occurrenceProduct (fun i ↦ y (d i s)) w) ∂ν) ∂τ := by
  let : IsFiniteMeasure (homogeneousObservedLaw (H := H) R) := Measure.isFiniteMeasure_map _ _
  exact integral_integral_swap
    (nativeProfile_four_bridge_actual_joint_integrable G h16 hα hκ hT R hRi hH a b c d hd w
      C hC M hM)

end C173.Call47
