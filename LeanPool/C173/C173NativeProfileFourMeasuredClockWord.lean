/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourRowClock
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Native observed four-probe contraction of one exact action word -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace C173.Call47

open Pathwise RootDensity Hierarchy Call35 Call40 Call41
open Call38 (PairGraph Site pairStiffness)

private theorem native_visible_sum_integral {A X : Type} [MeasurableSpace X] (μ : Measure X)
    (l : List A) (F : A → X → ℝ) (h : ∀ a ∈ l, Integrable (F a) μ) :
    Integrable (fun x ↦ sumRows (fun a ↦ F a x) l) μ ∧
      (∫ x, sumRows (fun a ↦ F a x) l ∂μ) = sumRows (fun a ↦ ∫ x, F a x ∂μ) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    have hA := h a List.mem_cons_self
    obtain ⟨hI, hE⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    constructor
    · exact hA.add hI
    · change (∫ x, F a x + sumRows (fun b ↦ F b x) l ∂μ) = _
      rw [integral_add hA hI, hE]
      rfl

private theorem native_row_color_continuous {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (k : Color) (l q : Fin n × Bool) :
    Continuous (fun t : Fin n → Horizon H ↦ nativeProfilePhysicalColor α κ T t k l q) := by
  cases k <;> unfold nativeProfilePhysicalColor Call38.temporal <;> dsimp only <;> fun_prop

private theorem native_row_mean_continuous {n : ℕ} {H : ℝ} (α : ℝ) (y : Call34.BrightPath H)
    (l : Fin n × Bool) :
    Continuous (fun t : Fin n → Horizon H ↦ nativeProfilePhysicalMean α y t l) := by
  exact continuous_const.mul ((y.continuous.comp (continuous_apply l.1)).div_const _)

private theorem native_row_value_continuous {L X : Type} [TopologicalSpace X]
    (m : X → L → ℝ) (C : X → Color → L → L → ℝ)
    (hm : ∀ l, Continuous (fun x ↦ m x l)) (hC : ∀ k l q, Continuous (fun x ↦ C x k l q))
    (r : Row L) : Continuous (fun x ↦ rowValue (m x) (C x) r) := by
  induction r with
  | nil => exact continuous_const
  | cons a r ih =>
    cases a with
    | mean l => exact (hm l).mul ih
    | pair k l q => exact (hC k l q).mul ih

private theorem native_sum_rows_continuous {A X : Type} [TopologicalSpace X]
    (f : A → X → ℝ) (h : ∀ a, Continuous (f a)) (l : List A) :
    Continuous (fun x ↦ sumRows (fun a ↦ f a x) l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (h a).add ih

private theorem native_tagged_clock_continuous {n : ℕ} {H : ℝ} (G : PairGraph)
    (α κ T : ℝ) (y : Call34.BrightPath H) (w : List (Fin n × Bool)) :
    Continuous (fun t : Fin n → Horizon H ↦ nativeProfileTaggedWick (StaticEq30.adjacency G)
      (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t) w) := by
  unfold nativeProfileTaggedWick
  simp_rw [← coloredRows_value]
  apply native_sum_rows_continuous
  intro site
  apply native_sum_rows_continuous
  intro row
  apply native_row_value_continuous
  · exact native_row_mean_continuous α y
  · intro k l q
    cases k <;> simp only [nativeProfileTaggedCov] <;>
      first
      | exact native_row_color_continuous α κ T _ l q
      | split <;> first | exact continuous_const | exact native_row_color_continuous α κ T _ l q

private theorem actual_native_tuple_time_integrable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) (k : Fin 4 → VertexKind) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    Integrable (hierarchyTupleIntegrand (pairStiffness G α κ) T μ k) (tupleTimeMeasure H k) := by
  let : IsFiniteMeasure (tupleTimeMeasure H k) := Call44.tuple_time_finite H k
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  change Integrable (hierarchyTupleIntegrand (pairStiffness G α κ) T μ k) (tupleTimeMeasure H k)
  have he : hierarchyTupleIntegrand (pairStiffness G α κ) T μ k =
      fun t ↦ (∏ i, hierarchyVertexWeight T (k i)) * nativeProfileTaggedWick
        (StaticEq30.adjacency G)
        (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t) (tupleLegs k) :=
    funext (nativeProfile_actual_tuple_eq_tagged G hK hα hκ hT R hiR hH y k)
  rw [he]
  exact (continuous_const.mul (native_tagged_clock_continuous G α κ T y (tupleLegs
    k))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem physical_row_clock_compact {H : ℝ≥0} (α κ T : ℝ) (r : Row (Fin 4 × Bool)) :
    Continuous (nativeProfilePhysicalRowClock (H := (H : ℝ)) α κ T r) ∧
    ∃ M : ℝ, ∀ t : Fin 4 → Horizon (H : ℝ), ‖nativeProfilePhysicalRowClock α κ T r t‖ ≤ M := by
  have hc : Continuous (nativeProfilePhysicalRowClock (H := (H : ℝ)) α κ T r) := by
    unfold nativeProfilePhysicalRowClock
    apply continuous_const.mul
    induction r with
    | nil => exact continuous_const
    | cons a r ih =>
      cases a with
      | mean _ => exact ih
      | pair k l q => exact (native_row_color_continuous α κ T k l q).mul ih
  refine ⟨hc, ?_⟩
  obtain ⟨M, hM⟩ := ((isCompact_univ : IsCompact (univ : Set (Fin 4 → Horizon (H :
    ℝ)))).image hc.norm).bddAbove
  exact ⟨M, fun t ↦ hM ⟨t, mem_univ t, rfl⟩⟩

/-- Every exact flagged row of an actual finite clock jointly integrates
against the physical four-probe witness on the original harmonic observation law. -/
theorem nativeProfile_four_bridge_actual_row_joint_integrable {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (kind : Fin 4 → VertexKind) (r : Row (Fin 4 × Bool)) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    Integrable (fun z : Call34.BrightPath H × (Fin 4 → Horizon (H : ℝ)) ↦
      W z.1 * rowValue (nativeProfilePhysicalMean α z.1 z.2) (nativeProfilePhysicalColor α κ
        T z.2) r)
      (ν.prod (tupleTimeMeasure H kind)) := by
  let : IsFiniteMeasure (tupleTimeMeasure H kind) := Call44.tuple_time_finite H kind
  obtain ⟨hC, M, hM⟩ := physical_row_clock_compact (H := H) α κ T r
  have hi := nativeProfile_four_bridge_actual_joint_integrable (τ := tupleTimeMeasure H kind)
    G h16 hα hκ hT R hRi hH a b c (fun (i : Fin 4) t ↦ t i)
    (fun i ↦ measurable_pi_apply i) ((nativeProfileRowMeans r).map Prod.fst)
    (nativeProfilePhysicalRowClock α κ T r) hC.measurable M hM
  simpa only [nativeProfile_physical_row_occurrence, mul_left_comm] using hi

private theorem four_witness_row_clock_integrable {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (kind : Fin 4 → VertexKind) (r : Row (Fin 4 × Bool)) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    Integrable (fun y ↦ ∫ t, W y * rowValue (nativeProfilePhysicalMean α y t)
      (nativeProfilePhysicalColor α κ T t) r ∂tupleTimeMeasure H kind) ν := by
  let : IsFiniteMeasure (tupleTimeMeasure H kind) := Call44.tuple_time_finite H kind
  exact (nativeProfile_four_bridge_actual_row_joint_integrable G h16 hα hκ hT R hRi hH a b c
    kind r).integral_prod_left


private theorem native_sumRows_mul (c : ℝ) {A : Type} (F : A → ℝ) (l : List A) :
    c * sumRows F l = sumRows (fun a ↦ c * F a) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    change c * (F a + sumRows F l) = c * F a + sumRows (fun a ↦ c * F a) l
    rw [mul_add, ih]

private theorem native_sumRows_drop_vanishing {A : Type} (p : A → Bool) (F : A → ℝ) (l : List A)
    (h : ∀ a ∈ l, p a = false → F a = 0) :
    sumRows F l = sumRows F (l.filter p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    by_cases ha : p a
    · simp only [sumRows, List.map_cons, List.sum_cons, List.filter_cons_of_pos ha] at ht ⊢
      rw [ht]
    · have h0 := h a List.mem_cons_self (Bool.eq_false_of_not_eq_true ha)
      simp only [sumRows, List.map_cons, List.sum_cons, List.filter_cons_of_neg ha, h0,
        zero_add] at ht ⊢
      exact ht

/-- Measured row filtering inside one original action word drops every
trace/endpoint or underoccupied row at its literal native measure, and
retains exactly the visible K4 weight in the all-force case. -/
theorem nativeProfile_four_probe_clock_word_reduction {ι Ω Ω' Ω'' : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hRi : R.InitialNoiseIndependent) (hSi : S.InitialNoiseIndependent)
    (R₀ : GibbsQuarticPath P'' (harmonicGraphMatrix G α κ) 0 0 T) (h₀i : R₀.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (hInterior : ∀ i, 0 < (a i : ℝ) ∧ (c i : ℝ) < H)
    (kind : Fin 4 → VertexKind) (hk : ∀ i, kind i ∈ Call44.linearKinds) :
    let ν := homogeneousObservedLaw (H := H) R₀
    let W := nativeProfileFourBridgeProbe α a b c
    let μR y := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    let μS y := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
    let τ := tupleTimeMeasure H kind
    let A y := (∫ t, hierarchyTupleIntegrand (pairStiffness .rook α κ) T (μR y) kind t ∂τ) -
      (∫ t, hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T (μS y) kind t ∂τ)
    let xs := tupleLegs kind
    let visible := (coloredRows xs.length xs).filter (fun r ↦ @decide
      (literalK4 (r.map nativeProfileCenterAtom) ∧ (4 ≤ (nativeProfileRowOccupied r).card ∧
        kind = fun _ ↦ .force))
      (Classical.propDecidable _))
    Integrable (fun y ↦ W y * A y) ν ∧
      (∫ y, W y * A y ∂ν) =
        (∏ i, hierarchyVertexWeight T (kind i)) * 192 *
        ∫ y, (∫ t, W y * sumRows (rowValue (nativeProfilePhysicalMean α y t)
          (nativeProfilePhysicalColor α κ T t)) visible ∂τ) ∂ν := by
  classical
  let ν := homogeneousObservedLaw (H := H) R₀
  let W := nativeProfileFourBridgeProbe α a b c
  let μR y := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let μS y := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
  let τ := tupleTimeMeasure H kind
  let : IsFiniteMeasure τ := Call44.tuple_time_finite H kind
  let A y := (∫ t, hierarchyTupleIntegrand (pairStiffness .rook α κ) T (μR y) kind t ∂τ) -
    (∫ t, hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T (μS y) kind t ∂τ)
  let w := (∏ i, hierarchyVertexWeight T (kind i)) * 192
  let xs := tupleLegs kind
  let all := (coloredRows xs.length xs).filter (fun r ↦
    @decide (literalK4 (r.map nativeProfileCenterAtom)) (Classical.propDecidable _))
  let admitted (r : Row (Fin 4 × Bool)) :=
    @decide (4 ≤ (nativeProfileRowOccupied r).card ∧ kind = fun _ ↦ .force)
      (Classical.propDecidable _)
  let visible := all.filter admitted
  let Z (r : Row (Fin 4 × Bool)) (y : Call34.BrightPath H) (t : Fin 4 → Horizon (H : ℝ)) :=
    W y * rowValue (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t) r
  let B (r : Row (Fin 4 × Bool)) (y : Call34.BrightPath H) := ∫ t, Z r y t ∂τ
  let V (r : Row (Fin 4 × Bool)) := ∫ y, B r y ∂ν
  have hPos (g : PairGraph) : (pairStiffness g α κ).PosDef := by
    rw [StaticEq30.pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (StaticEq30.pairSimpleGraph g) hα hκ
  have hBi (r : Row (Fin 4 × Bool)) : Integrable (B r) ν :=
    four_witness_row_clock_integrable G h16 hα hκ hT R₀ h₀i hH a b c kind r
  have hZi (r : Row (Fin 4 × Bool)) (y : Call34.BrightPath H) : Integrable (Z r y) τ := by
    exact (continuous_const.mul (native_row_value_continuous _ _
      (native_row_mean_continuous α y) (native_row_color_continuous α κ T)
        r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hTsum (l : List (Row (Fin 4 × Bool))) (y : Call34.BrightPath H) :
      (∫ t, sumRows (fun r ↦ Z r y t) l ∂τ) = sumRows (fun r ↦ B r y) l :=
    (native_visible_sum_integral τ l (fun r t ↦ Z r y t) (fun r _ ↦ hZi r y)).2
  have hObs (l : List (Row (Fin 4 × Bool))) :
      Integrable (fun y ↦ sumRows (fun r ↦ B r y) l) ν ∧
        (∫ y, sumRows (fun r ↦ B r y) l ∂ν) = sumRows V l :=
    native_visible_sum_integral ν l B (fun r _ ↦ hBi r)
  have hPoint (y : Call34.BrightPath H) : W y * A y = w * sumRows (fun r ↦ B r y) all := by
    unfold A
    rw [← integral_sub (actual_native_tuple_time_integrable .rook (hPos _) hα hκ hT R hRi hH y kind)
      (actual_native_tuple_time_integrable .shrikhande (hPos _) hα hκ hT S hSi hH y kind), ←
        integral_const_mul]
    have hContent : (fun t ↦ W y * (hierarchyTupleIntegrand (pairStiffness .rook α κ) T (μR
      y) kind t -
        hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T (μS y) kind t)) =
        (fun t ↦ w * sumRows (fun r ↦ Z r y t) all) := by
      funext t
      have he := nativeProfile_actual_four_tuple_K4 (hPos .rook) (hPos .shrikhande) hα hκ hT
        R S hRi hSi hH y kind t
      change hierarchyTupleIntegrand (pairStiffness .rook α κ) T (μR y) kind t -
        hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T (μS y) kind t =
        w * sumRows (rowValue (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor
          α κ T t)) all at he
      rw [he, mul_left_comm (W y) w, native_sumRows_mul]
    rw [hContent, integral_const_mul, hTsum]
  have hDrop : sumRows V all = sumRows V visible := by
    apply native_sumRows_drop_vanishing
    intro r hr hn
    have hh := List.mem_filter.mp hr
    have hNo : kind ≠ (fun _ ↦ .force) ∨ (nativeProfileRowOccupied r).card < 4 := by
      by_cases hF : kind = (fun _ ↦ .force)
      · right
        apply Nat.lt_of_not_ge
        intro hM
        have ht : admitted r = true := @decide_eq_true _ (Classical.propDecidable _) ⟨hM, hF⟩
        rw [ht] at hn
        contradiction
      · exact Or.inl hF
    exact nativeProfile_four_bridge_actual_selected_row_zero G h16 hα hκ hT R₀ h₀i hH a b c
      hab hbc hsep hInterior kind r hk hh.1 (of_decide_eq_true hh.2) hNo
  have hFilt : visible = (coloredRows xs.length xs).filter (fun r ↦ @decide
      (literalK4 (r.map nativeProfileCenterAtom) ∧ (4 ≤ (nativeProfileRowOccupied r).card ∧
        kind = fun _ ↦ .force))
      (Classical.propDecidable _)) := by
    unfold visible all
    rw [List.filter_filter]
    congr 1
    funext r
    simp [admitted, Bool.and_comm]
  change Integrable (fun y ↦ W y * A y) ν ∧
    (∫ y, W y * A y ∂ν) =
      w * ∫ y, (∫ t, W y * sumRows (rowValue (nativeProfilePhysicalMean α y t)
        (nativeProfilePhysicalColor α κ T t)) _ ∂τ) ∂ν
  rw [← hFilt]
  constructor
  · exact ((hObs all).1.const_mul w).congr (Eventually.of_forall (fun y ↦ (hPoint y).symm))
  · have hEnd (y : Call34.BrightPath H) :
        (∫ t, W y * sumRows (rowValue (nativeProfilePhysicalMean α y t)
          (nativeProfilePhysicalColor α κ T t)) visible ∂τ) = sumRows (fun r ↦ B r y) visible := by
        simp_rw [native_sumRows_mul]
        exact hTsum visible y
    simp_rw [hPoint, hEnd]
    rw [integral_const_mul, (hObs all).2, hDrop, (hObs visible).2]

end C173.Call47
