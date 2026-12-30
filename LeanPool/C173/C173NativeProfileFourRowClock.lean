/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourProbeFubini
public import LeanPool.C173.C173NativeProfileFourObservedEndpoint
public import LeanPool.C173.C173NativeProfileActualTupleTagged
public import LeanPool.C173.C173NativeProfileTaggedK4Capacity
public import LeanPool.C173.C173Call44NativeFubiniCandidate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Endpoint deletion inside the actual four-vertex tuple clock -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal
namespace C173.Call47

open Pathwise RootDensity Hierarchy Call35 Call40 C173.SpringBridge

/-- A native endpoint Dirac factor fixes the corresponding coordinate of the
actual product clock almost everywhere, without normalizing bulk clocks. -/
theorem nativeProfile_tuple_clock_endpoint_ae {n : ℕ} (H : ℝ≥0)
    (kind : Fin n → VertexKind) (i : Fin n) (e : Horizon (H : ℝ))
    (he : vertexTimeMeasure H (kind i) = Measure.dirac e) :
    ∀ᵐ t ∂tupleTimeMeasure H kind, t i = e := by
  let (j : Fin n) : IsFiniteMeasure (vertexTimeMeasure H (kind j)) :=
    Call44.vertex_time_finite H (kind j)
  rw [ae_iff]
  change Measure.pi (fun j ↦ vertexTimeMeasure H (kind j))
    (Function.eval i ⁻¹' {x | x ≠ e}) = 0
  apply Measure.pi_eval_preimage_null
  rw [he, Measure.dirac_apply]
  simp

/-- Actual time-only coefficient of the original transformed row. This
retains one coefficient α/16 or 1/16 for every original mean occurrence. -/
def nativeProfilePhysicalRowClock {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (r : Row (Fin n × Bool)) (t : Fin n → Horizon H) : ℝ :=
  C173.Call29.occurrenceProduct (fun l : Fin n × Bool ↦ α ^ (if l.2 then 1 else 0 : ℕ)/16)
    (nativeProfileRowMeans r) * nativeProfileRowPairWeight (nativeProfilePhysicalColor α κ T t) r

private theorem physical_row_occurrence_split {L B : Type} (f : L → B)
    (c : L → ℝ) (q : B → ℝ) (w : List L) :
    C173.Call29.occurrenceProduct (fun l ↦ c l * q (f l)) w =
      C173.Call29.occurrenceProduct c w * C173.Call29.occurrenceProduct q (w.map f) := by
  induction w with
  | nil => simp [C173.Call29.occurrenceProduct]
  | cons a w ih =>
    simp only [List.map_cons, C173.Call29.occurrenceProduct, ih]
    ring

/-- Pointwise original row factorization with its mean center multiplicities
unchanged. Only the path-independent physical scalar is taken outside. -/
theorem nativeProfile_physical_row_occurrence {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (r : Row (Fin n × Bool)) (t : Fin n → Horizon H) (y : Call34.BrightPath H) :
    rowValue (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t) r =
    nativeProfilePhysicalRowClock α κ T r t *
      C173.Call29.occurrenceProduct (fun i ↦ y (t i)) ((nativeProfileRowMeans r).map Prod.fst) := by
  rw [nativeProfile_tagged_mean_pair_factor]
  have he (l : Fin n × Bool) : nativeProfilePhysicalMean α y t l =
      (α ^ (if l.2 then 1 else 0 : ℕ)/16) * y (t l.1) := by
    unfold nativeProfilePhysicalMean
    ring
  rw [funext he, physical_row_occurrence_split (Prod.fst : Fin n × Bool → Fin n)
    (fun l ↦ α ^ (if l.2 then 1 else 0 : ℕ)/16) (fun i ↦ y (t i)) (nativeProfileRowMeans r)]
  unfold nativeProfilePhysicalRowClock
  ring

private theorem physical_time_color_continuous {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (k : Color) (l q : Fin n × Bool) :
    Continuous (fun t : Fin n → Horizon H ↦ nativeProfilePhysicalColor α κ T t k l q) := by
  cases k <;> unfold nativeProfilePhysicalColor Call38.temporal <;> dsimp only <;> fun_prop

private theorem physical_row_clock_continuous {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (r : Row (Fin n × Bool)) :
    Continuous (nativeProfilePhysicalRowClock (H := H) α κ T r) := by
  unfold nativeProfilePhysicalRowClock
  apply continuous_const.mul
  induction r with
  | nil => exact continuous_const
  | cons a r ih =>
    cases a with
    | mean _ => exact ih
    | pair k l q => exact (physical_time_color_continuous α κ T k l q).mul ih

private theorem physical_row_clock_bounded {n : ℕ} (H : ℝ≥0) (α κ T : ℝ)
    (r : Row (Fin n × Bool)) : ∃ M : ℝ,
      ∀ t : Fin n → Horizon (H : ℝ), ‖nativeProfilePhysicalRowClock α κ T r t‖ ≤ M := by
  let f (t : Fin n → Horizon (H : ℝ)) := ‖nativeProfilePhysicalRowClock α κ T r t‖
  have hf : Continuous f := (physical_row_clock_continuous α κ T r).norm
  obtain ⟨M, hM⟩ := ((isCompact_univ : IsCompact (univ : Set (Fin n → Horizon (H :
    ℝ)))).image hf).bddAbove
  exact ⟨M, fun t ↦ hM ⟨t, mem_univ t, rfl⟩⟩

/-- Exact measured Fubini for one original flagged row, including all
endpoint, trace, and force clocks. -/
theorem nativeProfile_four_bridge_actual_row_Fubini {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (kind : Fin 4 → VertexKind) (r : Row (Fin 4 × Bool)) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    let F t y := W y * rowValue (nativeProfilePhysicalMean α y t)
      (nativeProfilePhysicalColor α κ T t) r
    (∫ y, (∫ t, F t y ∂tupleTimeMeasure H kind) ∂ν) =
      ∫ t, (∫ y, F t y ∂ν) ∂tupleTimeMeasure H kind := by
  let : IsFiniteMeasure (tupleTimeMeasure H kind) := Call44.tuple_time_finite H kind
  obtain ⟨M, hM⟩ := physical_row_clock_bounded H α κ T r
  have hh := nativeProfile_four_bridge_actual_joint_Fubini (τ := tupleTimeMeasure H kind)
    G h16 hα hκ hT R hRi hH a b c (fun (i : Fin 4) t ↦ t i)
    (fun i ↦ measurable_pi_apply i) ((nativeProfileRowMeans r).map Prod.fst)
    (nativeProfilePhysicalRowClock α κ T r) (physical_row_clock_continuous α κ T r).measurable M hM
  simpa only [nativeProfile_physical_row_occurrence, mul_left_comm] using hh

/-- An endpoint in any one of the four actual action factors makes its
row pairing vanish. The endpoint coordinate is fixed almost everywhere
under the exact product clock, not discarded by a Lebesgue convention. -/
theorem nativeProfile_four_bridge_actual_row_endpoint_zero {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (hInterior : ∀ i, 0 < (a i : ℝ) ∧ (c i : ℝ) < H)
    (kind : Fin 4 → VertexKind) (r : Row (Fin 4 × Bool)) (i : Fin 4)
    (hi : kind i = .endpointZero ∨ kind i = .endpointHorizon) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, (∫ t, W y * rowValue (nativeProfilePhysicalMean α y t)
      (nativeProfilePhysicalColor α κ T t) r ∂tupleTimeMeasure H kind) ∂ν) = 0 := by
  dsimp only
  rw [nativeProfile_four_bridge_actual_row_Fubini G h16 hα hκ hT R hRi hH a b c kind r]
  have he : ∀ᵐ t ∂tupleTimeMeasure H kind, (t i : ℝ) = 0 ∨ (t i : ℝ) = H := by
    rcases hi with hz | hh
    · filter_upwards [nativeProfile_tuple_clock_endpoint_ae H kind i
        ⟨0, ⟨le_rfl, H.coe_nonneg⟩⟩ (by rw [hz]; rfl)] with t ht
      exact Or.inl (congrArg Subtype.val ht)
    · filter_upwards [nativeProfile_tuple_clock_endpoint_ae H kind i
        ⟨H, ⟨H.coe_nonneg, le_rfl⟩⟩ (by rw [hh]; rfl)] with t ht
      exact Or.inr (congrArg Subtype.val ht)
  calc
    _ = ∫ _t : Fin 4 → Horizon (H : ℝ), (0 : ℝ) ∂tupleTimeMeasure H kind := by
      apply integral_congr_ae
      filter_upwards [he] with t ht
      simp only [nativeProfile_physical_row_occurrence]
      simp_rw [mul_left_comm _ (nativeProfilePhysicalRowClock α κ T r t)]
      rw [integral_const_mul]
      have hzero := nativeProfile_four_bridge_observed_annihilates_endpoint G h16 hα hκ hT R hRi hH
        a b c hab hbc hsep t ((nativeProfileRowMeans r).map Prod.fst) hInterior (by simp) ⟨i, ht⟩
      dsimp only at hzero
      rw [hzero, mul_zero]
    _ = 0 := integral_zero _ _


/-- Distinct physical clock slots that actually occur as means in a row. -/
def nativeProfileRowOccupied (r : Row (Fin 4 × Bool)) : Finset (Fin 4) :=
  ((nativeProfileRowMeans r).map Prod.fst).toFinset

/-- Fewer than four occupied mean slots kill the actual row pairing,
even when original mean occurrences repeat in the available slots. -/
theorem nativeProfile_four_bridge_actual_row_low_slot_zero {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (kind : Fin 4 → VertexKind) (r : Row (Fin 4 × Bool))
    (hr : (nativeProfileRowOccupied r).card < 4) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, (∫ t, W y * rowValue (nativeProfilePhysicalMean α y t)
      (nativeProfilePhysicalColor α κ T t) r ∂tupleTimeMeasure H kind) ∂ν) = 0 := by
  classical
  dsimp only
  rw [nativeProfile_four_bridge_actual_row_Fubini G h16 hα hκ hT R hRi hH a b c kind r]
  calc
    _ = ∫ _t : Fin 4 → Horizon (H : ℝ), (0 : ℝ) ∂tupleTimeMeasure H kind := by
      apply integral_congr_ae
      filter_upwards with t
      let U := nativeProfileRowOccupied r
      let D := {i : Fin 4 // i ∈ U}
      let K (i : Fin 4) (j : D) := brightBridgeCovariance α T (a i) (b i) (c i) (t j.val)
      have hD : Fintype.card D < 4 := by simpa only [D, Fintype.card_coe, U] using hr
      have hK (i j : Fin 4) (l : D) (hij : i ≠ j) : K i l * K j l = 0 := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact bright_bridge_covariance_disjoint α T (hab _) (hbc _) (hsep i j h) (hab _) (hbc _) _
        · rw [mul_comm]
          exact bright_bridge_covariance_disjoint α T (hab _) (hbc _) (hsep j i h) (hab _) (hbc _) _
      obtain ⟨i, hi⟩ := nativeProfile_disjoint_probes_absent_slot K hD hK
      have hh : ∃ i, ∀ j ∈ (nativeProfileRowMeans r).map Prod.fst,
          brightBridgeCovariance α T (a i) (b i) (c i) (t j) = 0 := by
        refine ⟨i, fun j hj ↦ ?_⟩
        exact hi (⟨j, List.mem_toFinset.mpr hj⟩ : D)
      have hzero := nativeProfile_four_bridge_observed_annihilates_of_absent G h16 hα hκ hT R hRi hH
        a b c hab hbc hsep t ((nativeProfileRowMeans r).map Prod.fst) hh
      simp only [nativeProfile_physical_row_occurrence]
      simp_rw [mul_left_comm _ (nativeProfilePhysicalRowClock α κ T r t)]
      rw [integral_const_mul]
      dsimp only at hzero
      rw [hzero, mul_zero]
    _ = 0 := integral_zero _ _

/-- If a literal K4-selected tagged row has four distinct occupied
mean slots, it uses all sixteen legs. Combined with the endpoint
deletion theorem this leaves four actual bulk force clocks. -/
theorem nativeProfile_four_occupied_K4_uses_sixteen
    (r : Row (Fin 4 × Bool)) (kind : Fin 4 → VertexKind)
    (hk : ∀ i, kind i ∈ Call44.linearKinds)
    (hr : r ∈ coloredRows (tupleLegs kind).length (tupleLegs kind))
    (hK : Call41.literalK4 (r.map nativeProfileCenterAtom))
    (hFull : 4 ≤ (nativeProfileRowOccupied r).card) :
    (tupleLegs kind).length = 16 := by
  have hM : 4 ≤ (nativeProfileRowMeans r).length := hFull.trans
    (by simpa only [nativeProfileRowOccupied, List.length_map] using
      List.toFinset_card_le ((nativeProfileRowMeans r).map Prod.fst))
  obtain ⟨hm, hp, -⟩ := nativeProfile_tagged_K4_probe_capacity r (tupleLegs kind) hr hK
    (nativeProfile_four_linear_tuple_capacity kind hk) hM
  have hUse := (coloredRows_preserve_occurrences hr).length_eq
  have hLen (r : Row (Fin 4 × Bool)) :
      (usedLabels r).length = (nativeProfileRowMeans r).length + 2 * nativeProfileRowPairs r := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      cases a <;>
        simp only [usedLabels, nativeProfileRowMeans, nativeProfileRowPairs, List.countP_cons,
        List.filterMap_cons, List.length_cons, Bool.false_eq_true, reduceIte] at ih ⊢ <;> omega
  rw [← hUse, hLen, hm, hp]


/-- The surviving bulk tuple is all-force, not a trace or endpoint
tuple. This test uses the literal list of original action kinds. -/
theorem nativeProfile_four_full_nonendpoint_uses_force
    (kind : Fin 4 → VertexKind) (hk : ∀ i, kind i ∈ Call44.linearKinds)
    (h16 : (tupleLegs kind).length = 16)
    (hEnd : ∀ i, kind i ≠ .endpointZero ∧ kind i ≠ .endpointHorizon) :
    kind = fun _ ↦ .force := by
  have hB (i : Fin 4) : (kind i).legTypes.length ≤ 4 := by
    have h := hk i
    cases he : kind i <;> simp [he, Call44.linearKinds, VertexKind.legTypes] at h ⊢
  have hF : List.finRange 4 = [0, 1, 2, 3] := by decide
  unfold tupleLegs at h16
  rw [hF] at h16
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map,
    List.length_nil] at h16
  have hFin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hEq (i : Fin 4) : (kind i).legTypes.length = 4 := by
    have h0 := hB 0
    have h1 := hB 1
    have h2 := hB 2
    have h3 := hB 3
    rcases hFin i with e | e | e | e <;> subst i <;> omega
  funext i
  have h := hk i
  have hLen := hEq i
  have hEnds := hEnd i
  cases he : kind i <;> simp [he, Call44.linearKinds, VertexKind.legTypes] at h hLen hEnds ⊢

/-- The exact measured native selected row is zero unless there is one
mean in each clock and all four original clocks are force vertices. -/
theorem nativeProfile_four_bridge_actual_selected_row_zero {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (hInterior : ∀ i, 0 < (a i : ℝ) ∧ (c i : ℝ) < H)
    (kind : Fin 4 → VertexKind) (r : Row (Fin 4 × Bool))
    (hk : ∀ i, kind i ∈ Call44.linearKinds)
    (hr : r ∈ coloredRows (tupleLegs kind).length (tupleLegs kind))
    (hK : Call41.literalK4 (r.map nativeProfileCenterAtom))
    (hNot : kind ≠ (fun _ ↦ .force) ∨ (nativeProfileRowOccupied r).card < 4) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, (∫ t, W y * rowValue (nativeProfilePhysicalMean α y t)
      (nativeProfilePhysicalColor α κ T t) r ∂tupleTimeMeasure H kind) ∂ν) = 0 := by
  by_cases hLow : (nativeProfileRowOccupied r).card < 4
  · exact nativeProfile_four_bridge_actual_row_low_slot_zero G h16 hα hκ hT R hRi hH a b c
      hab hbc hsep kind r hLow
  by_cases hEnd : ∃ i, kind i = .endpointZero ∨ kind i = .endpointHorizon
  · obtain ⟨i, hi⟩ := hEnd
    exact nativeProfile_four_bridge_actual_row_endpoint_zero G h16 hα hκ hT R hRi hH a b c
      hab hbc hsep hInterior kind r i hi
  exfalso
  have hFull := nativeProfile_four_occupied_K4_uses_sixteen r kind hk hr hK (Nat.le_of_not_lt hLow)
  have hNe (i : Fin 4) : kind i ≠ .endpointZero ∧ kind i ≠ .endpointHorizon :=
    ⟨fun h ↦ hEnd ⟨i, Or.inl h⟩, fun h ↦ hEnd ⟨i, Or.inr h⟩⟩
  exact (hNot.resolve_right hLow) (nativeProfile_four_full_nonendpoint_uses_force kind hk hFull hNe)

end C173.Call47
