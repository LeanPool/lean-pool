/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourRegularProbeZero
public import LeanPool.C173.C173NativeProfileActualTupleTagged
public import LeanPool.C173.C173NativeProfileFourRowClock
public import LeanPool.C173.C173HierarchyMixedAction
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

/-! # Four measured probes annihilate original low-order conditional action tuples -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace C173.Call47

open Pathwise RootDensity Hierarchy Call35 Call40 Call44
open Call38 (PairGraph Site pairStiffness)

private theorem zero_sumRows {A X : Type} [MeasurableSpace X] {ν : Measure X} {W : X → ℝ}
    (l : List A) (F : A → X → ℝ) (h : ∀ a ∈ l, NativeProbeZero ν W (F a)) :
    NativeProbeZero ν W (fun x ↦ sumRows (fun a ↦ F a x) l) := by
  induction l with
  | nil => exact ⟨(integrable_zero X ℝ ν).congr (Eventually.of_forall (fun _ ↦ by simp [sumRows])),
      by simp [sumRows]⟩
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb)))

private theorem short_sumRows_integral {A X : Type} [MeasurableSpace X] (μ : Measure X)
    (l : List A) (F : A → X → ℝ) (h : ∀ a ∈ l, Integrable (F a) μ) :
    Integrable (fun x ↦ sumRows (fun a ↦ F a x) l) μ ∧
      (∫ x, sumRows (fun a ↦ F a x) l ∂μ) = sumRows (fun a ↦ ∫ x, F a x ∂μ) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨hi, he⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    refine ⟨ha.add hi, ?_⟩
    change (∫ x, F a x + sumRows (fun b ↦ F b x) l ∂μ) = _
    rw [integral_add ha hi, he]
    rfl

private theorem tagged_sum_filter {A : Type} (l : List A) (p : A → Bool) (F : A → ℝ) :
    sumRows (fun a ↦ if p a then F a else 0) l = sumRows F (l.filter p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp only [sumRows, List.map_cons, h, ↓reduceIte, List.sum_cons,
        List.filter_cons_of_pos, add_right_inj] at ih ⊢
      exact ih
    · simp only [sumRows, List.map_cons, h, Bool.false_eq_true, ↓reduceIte, List.sum_cons,
        zero_add, not_false_eq_true, List.filter_cons_of_neg] at ih ⊢
      exact ih

private theorem short_original_graph_rows {n : ℕ} (adj : ℕ → ℕ → Bool)
    (m : (Fin n × Bool) → ℝ) (C : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (l : List (Fin n × Bool)) :
    nativeProfileTaggedWick adj m C l =
      sumRows (fun site ↦ sumRows (rowValue m C) ((coloredRows l.length l).filter (fun r ↦
        (r.map nativeProfileCenterAtom).all (feasibleAtom adj site)))) (nativeSites n) := by
  unfold nativeProfileTaggedWick sumRows
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← coloredRows_value]
  calc
    _ = sumRows (fun r ↦ if (r.map nativeProfileCenterAtom).all (feasibleAtom adj s) then
      rowValue m C r else 0)
          (coloredRows l.length l) := by
      unfold sumRows
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      exact nativeProfile_tagged_row_factor adj s m C r
    _ = _ := tagged_sum_filter _ _ _

private theorem short_physical_clock_cont {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (r : Row (Fin n × Bool)) :
    Continuous (nativeProfilePhysicalRowClock (H := H) α κ T r) := by
  have hC (k : Color) (l q : Fin n × Bool) :
      Continuous (fun t : Fin n → Horizon H ↦ nativeProfilePhysicalColor α κ T t k l q) := by
    cases k <;> unfold nativeProfilePhysicalColor Call38.temporal <;> dsimp only <;> fun_prop
  unfold nativeProfilePhysicalRowClock
  apply continuous_const.mul
  induction r with
  | nil => exact continuous_const
  | cons a r ih =>
    cases a with
    | mean _ => exact ih
    | pair k l q => exact (hC k l q).mul ih

private theorem short_occurrence_cont {X J : Type} [TopologicalSpace X]
    (f : J → X → ℝ) (hf : ∀ i, Continuous (f i)) (w : List J) :
    Continuous (fun x ↦ Call29.occurrenceProduct (fun i ↦ f i x) w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact (hf a).mul ih

/-- Four measured probes kill any genuine conditional action tuple with
fewer than four physical vertex clocks. This is the original native
Gaussian tuple at any target spring; its dark covariance and conditional
measure have not been changed. The observer is any genuine same-α,T
harmonic reference, allowing exact common-law transport along spring. -/
theorem nativeProfile_four_probe_short_actual_tuple_zero {ι Ω Ω' : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ k T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    (g : PairGraph) (hKg : (pairStiffness g α k).PosDef)
    (S : GibbsQuarticPath P' (pairStiffness g α k) 0 0 T) (hSi : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    {n : ℕ} (hn : n < 4) (kind : Fin n → VertexKind) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (fun y ↦
      ∫ t, hierarchyTupleIntegrand (pairStiffness g α k) T
        (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) kind t
        ∂tupleTimeMeasure H kind) := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let τ := tupleTimeMeasure H kind
  let : IsFiniteMeasure τ := tuple_time_finite H kind
  let m (y : Call34.BrightPath H) (t : Fin n → Horizon (H : ℝ)) := nativeProfilePhysicalMean α y t
  let C (t : Fin n → Horizon (H : ℝ)) := nativeProfilePhysicalColor α k T t
  let rows (s : Fin n → ℕ) := (coloredRows (tupleLegs kind).length (tupleLegs kind)).filter (fun r ↦
    (r.map nativeProfileCenterAtom).all (feasibleAtom (StaticEq30.adjacency g) s))
  let F (r : Row (Fin n × Bool)) (y : Call34.BrightPath H) (t : Fin n → Horizon (H : ℝ)) :=
    rowValue (m y t) (C t) r
  have hTerm (r) : NativeProbeZero ν W (fun y ↦ ∫ t, F r y t ∂τ) := by
    let J := nativeProfilePhysicalRowClock (H := (H : ℝ)) α k T r
    have hJ : Continuous J := short_physical_clock_cont α k T r
    obtain ⟨M, hM⟩ := ((isCompact_univ : IsCompact (univ : Set (Fin n → Horizon (H :
      ℝ)))).image hJ.norm).bddAbove
    have hh := nativeProfile_four_probe_low_slot_clock_zero (τ := τ)
      G h16 hα hκ hT R hRi hH a b c hab hbc hsep
      (fun (i : Fin n) t ↦ t i) (fun i ↦ measurable_pi_apply i) ((nativeProfileRowMeans
        r).map Prod.fst)
      (by simpa using hn) J hJ.measurable M (fun t ↦ hM ⟨t, mem_univ t, rfl⟩)
    exact hh.ae_congr (Eventually.of_forall fun y ↦ integral_congr_ae
      (Eventually.of_forall (fun t ↦ (nativeProfile_physical_row_occurrence α k T r t y).symm)))
  have hInt (r) (y : Call34.BrightPath H) : Integrable (F r y) τ := by
    have h := (short_physical_clock_cont (H := (H : ℝ)) α k T r).mul (short_occurrence_cont
      (fun (i : Fin n) (t : Fin n → Horizon (H : ℝ)) ↦ y (t i))
      (fun i ↦ y.continuous.comp (continuous_apply i : Continuous (fun p : Fin n → Horizon
        (H : ℝ) ↦ p i)))
      ((nativeProfileRowMeans r).map Prod.fst))
    have hh := h.integrable_of_hasCompactSupport (μ := τ) (HasCompactSupport.of_compactSpace _)
    exact hh.congr (Eventually.of_forall (fun t ↦ (nativeProfile_physical_row_occurrence α k
      T r t y).symm))
  have hSumInner (s : Fin n → ℕ) (y : Call34.BrightPath H) :=
    short_sumRows_integral τ (rows s) (fun r t ↦ F r y t) (fun r _ ↦ hInt r y)
  have hSumOuter (y : Call34.BrightPath H) :=
    short_sumRows_integral τ (nativeSites n) (fun s t ↦ sumRows (fun r ↦ F r y t) (rows s))
      (fun s _ ↦ (hSumInner s y).1)
  have hV := zero_sumRows (nativeSites n)
    (fun s y ↦ sumRows (fun r ↦ ∫ t, F r y t ∂τ) (rows s))
    (fun s _ ↦ zero_sumRows (rows s) (fun r y ↦ ∫ t, F r y t ∂τ) (fun r _ ↦ hTerm r))
  apply (hV.const_mul (∏ i, hierarchyVertexWeight T (kind i))).ae_congr
  filter_upwards with y
  let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
  have he : hierarchyTupleIntegrand (pairStiffness g α k) T μ kind =
      fun t ↦ (∏ i, hierarchyVertexWeight T (kind i)) * sumRows (fun s ↦ sumRows (fun r ↦ F
        r y t) (rows s)) (nativeSites n) :=
    funext fun t ↦ (nativeProfile_actual_tuple_eq_tagged g hKg hα hk hT S hSi hH y kind t).trans
      (congrArg ((∏ i, hierarchyVertexWeight T (kind i))*·)
        (short_original_graph_rows (StaticEq30.adjacency g) (m y t) (C t) (tupleLegs kind)))
  change _ = ∫ t, hierarchyTupleIntegrand (pairStiffness g α k) T μ kind t ∂τ
  rw [he, integral_const_mul, (hSumOuter y).2]
  congr 1
  unfold sumRows
  apply congrArg List.sum
  exact List.map_congr_left (fun s _ ↦ (hSumInner s y).2.symm)


/-- On the original observed law, four probes kill every genuine native
conditional action moment with fewer than four action factors. In
particular this gives both raw second quartic moments E[A²|Y] and the
sextic clock E[B|Y], uniformly as literal identities at any physical
target spring. No graph comparison or two-bump kernel is used. -/
theorem nativeProfile_four_probe_short_actual_action_zero {ι Ω Ω' : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ k T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    (g : PairGraph) (hKg : (pairStiffness g α k).PosDef)
    (S : GibbsQuarticPath P' (pairStiffness g α k) 0 0 T) (hSi : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (r s : ℕ) (hn : r + s < 4) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (fun y ↦ ∫ x,
      (physicalActionA (pairStiffness g α k) T H (extendPath H.coe_nonneg x)) ^ r *
        (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s
      ∂Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) := by
  let l := words (List.replicate r linearKinds ++ List.replicate s quadraticKinds)
  let F (w : List VertexKind) (y : Call34.BrightPath H) :=
    ∫ t, hierarchyTupleIntegrand (pairStiffness g α k) T
      (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) w.get t
      ∂tupleTimeMeasure H w.get
  have hEach (w : List VertexKind) (hw : w ∈ l) :
      NativeProbeZero (homogeneousObservedLaw (H := H) R) (nativeProfileFourBridgeProbe α a
        b c) (F w) := by
    have h : w.length < 4 := (mixed_action_words_length r s w hw).symm ▸ hn
    exact nativeProfile_four_probe_short_actual_tuple_zero G h16 hα hκ hk hT R hRi g hKg S hSi
      hH a b c hab hbc hsep h w.get
  have hResult := zero_sumRows l F hEach
  apply hResult.ae_congr
  filter_upwards with y
  exact (native_mixed_action_integral_words (pairStiffness g α k) hKg hT S hSi hH y r s).2.symm

end C173.Call47
