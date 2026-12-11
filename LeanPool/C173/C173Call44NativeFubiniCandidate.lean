/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call44NativeUniformCandidate
public import LeanPool.C173.C173Call44ActionWords
public import LeanPool.C173.C173PhysicalActionVariables
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Exact native horizon, endpoint and bulk summands for C173 action powers -/
@[expose] public section
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace C173.Call44
open C173.Call40 C173.Pathwise
variable {ι : Type} [Fintype ι]

private theorem bulk_time_finite (H : ℝ≥0) :
    IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Horizon (H : ℝ) → ℝ)) := by
  refine ⟨?_⟩
  have hh : (Subtype.val : Horizon (H : ℝ) → ℝ) '' Set.univ = Icc 0 (H : ℝ) := by
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact t.2
    · intro hx
      exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
  calc
    _ ≤ (volume : Measure ℝ) ((Subtype.val : Horizon (H : ℝ) → ℝ) '' Set.univ) :=
      Measure.comap_apply_le _ _ nullMeasurableSet_univ
    _ = (volume : Measure ℝ) (Icc 0 (H : ℝ)) := congrArg (volume : Measure ℝ) hh
    _ < ∞ := isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ))

/-- Both endpoint choices have unit Dirac mass; the original bulk horizon
is finite with its ordinary, unnormalized Lebesgue time measure. -/
theorem vertex_time_finite (H : ℝ≥0) (k : VertexKind) : IsFiniteMeasure (vertexTimeMeasure H
  k) := by
  cases k
  · change IsFiniteMeasure (Measure.dirac (⟨0, ⟨le_rfl, H.coe_nonneg⟩⟩ : Horizon (H : ℝ)))
    infer_instance
  · change IsFiniteMeasure (Measure.dirac (⟨H, ⟨H.coe_nonneg, le_rfl⟩⟩ : Horizon (H : ℝ)))
    infer_instance
  · exact bulk_time_finite H
  · exact bulk_time_finite H
  · exact bulk_time_finite H

/-- A finite product of the literal endpoint and bulk clocks is finite. -/
theorem tuple_time_finite {c : ℕ} (H : ℝ≥0) (k : Fin c → VertexKind) :
    IsFiniteMeasure (tupleTimeMeasure H k) := by
  let (j : Fin c) : IsFiniteMeasure (vertexTimeMeasure H (k j)) := vertex_time_finite H (k j)
  unfold tupleTimeMeasure
  infer_instance

omit [Fintype ι] in
/-- Ordinary Lebesgue integration in a closed subtype bulk slot is the
printed interval integral of the constant extension. No normalization. -/
theorem closed_bulk_interval (H : ℝ≥0) (x : StatePath ι H) (f : (ι → ℝ) → ℝ) :
    (∫ t : Horizon (H : ℝ), f (x t) ∂(volume : Measure ℝ).comap Subtype.val) =
      ∫ t in 0..(H : ℝ), f (extendPath H.coe_nonneg x t) := by
  rw [intervalIntegral.integral_of_le H.coe_nonneg, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  rw [extendPath, projIcc_of_mem H.coe_nonneg t.2]

/-- Physical value at one vertex before putting in its signed scalar weight
and the designated endpoint/bulk measure. -/
def vertexValue (K : Matrix ι ι ℝ) (k : VertexKind) (i : ι) (z : ι → ℝ) : ℝ :=
  match k with
  | .endpointZero | .endpointHorizon => (z i) ^ 4
  | .force => (z i) ^ 3 * (K *ᵥ z) i
  | .trace => (z i) ^ 2
  | .sextic => (z i) ^ 6

/-- A single slot after summing its unrestricted original site and
integrating the one clock appropriate to its physical type. -/
def vertexContribution {H : ℝ≥0} (K : Matrix ι ι ℝ) (T : ℝ)
    (x : StatePath ι H) (k : VertexKind) : ℝ :=
  vertexWeight T k * ∑ i, ∫ t, vertexValue K k i (x t) ∂vertexTimeMeasure H k

private theorem occurrence_append {L : Type} (f : L → ℝ) (l m : List L) :
    Call29.occurrenceProduct f (l ++ m) =
      Call29.occurrenceProduct f l * Call29.occurrenceProduct f m := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons a as ih => simp [Call29.occurrenceProduct, ih, mul_assoc]

private theorem legRow_eval [DecidableEq ι] (K : Matrix ι ι ℝ) (i : ι) (z : ι → ℝ) (a : Bool) :
    Call27.linearMode (legRow K i a) z = if a then (K *ᵥ z) i else z i := by
  cases a
  · change (∑ j, (if i = j then (1 : ℝ) else 0) * z j) = z i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  · rfl

private theorem one_vertex_occurrences [DecidableEq ι] (K : Matrix ι ι ℝ) (k : VertexKind) (i : ι)
    (z : ι → ℝ) :
    Call29.occurrenceProduct (fun a ↦ Call27.linearMode (legRow K i a) z)
      k.legTypes = vertexValue K k i z := by
  cases k <;>
    simp [VertexKind.legTypes, Call29.occurrenceProduct, vertexValue, legRow_eval] <;> ring

/-- Seating of the entire ordered occurrence list, including separate
repeated legs, as the product of the original vertex monomials. -/
theorem action_tuple_eq_vertex_prod [DecidableEq ι] {H : ℝ} {c : ℕ} (K : Matrix ι ι ℝ)
    (k : Fin c → VertexKind) (site : Fin c → ι) (x : StatePath ι H)
    (t : Fin c → Horizon H) :
    actionTupleProduct K k site x t =
      ∏ j, vertexValue K (k j) (site j) (x (t j)) := by
  rw [Fin.prod_univ_def]
  change Call29.occurrenceProduct
    (fun p : Fin c × Bool ↦ Call27.linearMode (legRow K (site p.1) p.2) (x (t p.1)))
    ((List.finRange c).flatMap fun j ↦ (k j).legTypes.map (fun a ↦ (j, a))) = _
  have hMap (j : Fin c) (flags : List Bool) :
      Call29.occurrenceProduct
        (fun p : Fin c × Bool ↦ Call27.linearMode (legRow K (site p.1) p.2) (x (t p.1)))
        (flags.map (fun a ↦ (j, a))) =
      Call29.occurrenceProduct (fun a ↦ Call27.linearMode (legRow K (site j) a) (x (t j)))
        flags := by
    induction flags with
    | nil => rfl
    | cons b flags ih => simp [Call29.occurrenceProduct, ih]
  generalize List.finRange c = l
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons, occurrence_append, List.map_cons, List.prod_cons, ih, hMap,
      one_vertex_occurrences]

/-- The product of the weighted, separately summed slots is precisely the
sum over all unrestricted original site maps of physical tuple integrals. -/
theorem vertex_products_eq_site_integrals [DecidableEq ι] {H : ℝ≥0} {c : ℕ} (K : Matrix ι ι ℝ)
    (T : ℝ) (k : Fin c → VertexKind) (x : StatePath ι H) :
    (∏ j, vertexContribution K T x (k j)) =
      (∏ j, vertexWeight T (k j)) *
        ∑ site : Fin c → ι, ∫ t, actionTupleProduct K k site x t ∂tupleTimeMeasure H k := by
  classical
  let (j : Fin c) : IsFiniteMeasure (vertexTimeMeasure H (k j)) := vertex_time_finite H (k j)
  simp only [vertexContribution, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro site _
  simp_rw [action_tuple_eq_vertex_prod]
  exact (tuple_integral_factorization H k _).symm

/-- Both physical endpoints and the signed force/trace bulk contributions
are exactly the four slots of the linear action. -/
theorem physical_linear_action_vertices {H : ℝ≥0} (K : Matrix ι ι ℝ)
    {T : ℝ} (hT : 0 < T) (x : StatePath ι H) :
    physicalActionA K T H (extendPath H.coe_nonneg x) =
      (linearKinds.map (vertexContribution K T x)).sum := by
  let z := extendPath H.coe_nonneg x
  have h0 (i : ι) :
      (∫ t, vertexValue K .endpointZero i (x t) ∂vertexTimeMeasure H .endpointZero)
        = (z 0 i) ^ 4 := by
    simp [z, vertexTimeMeasure, vertexValue, extendPath]
  have hH (i : ι) :
      (∫ t, vertexValue K .endpointHorizon i (x t) ∂vertexTimeMeasure H .endpointHorizon)
        = (z H i) ^ 4 := by
    simp [z, vertexTimeMeasure, vertexValue, extendPath]
  have hK (i : ι) :
      (∫ t, vertexValue K .force i (x t) ∂vertexTimeMeasure H .force)
        = ∫ t in 0..(H : ℝ), (z t i) ^ 3 * quarticForce K 0 0 (z t) i := by
    simpa [vertexTimeMeasure, vertexValue, mulVec, dotProduct, quarticForce, z]
      using closed_bulk_interval H x (fun v ↦ (v i) ^ 3 * (K *ᵥ v) i)
  have h2 (i : ι) :
      (∫ t, vertexValue K .trace i (x t) ∂vertexTimeMeasure H .trace)
        = ∫ t in 0..(H : ℝ), (z t i) ^ 2 :=
    closed_bulk_interval H x _
  change physicalActionA K T H z = _
  simp only [linearKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    vertexContribution, vertexWeight, h0, hH, hK, h2, physicalActionA,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hT.ne']
  ring

/-- The original quadratic action is the single bulk sextic slot. -/
theorem physical_quadratic_action_vertex {H : ℝ≥0} (K : Matrix ι ι ℝ)
    (T : ℝ) (x : StatePath ι H) :
    physicalActionB T H (extendPath H.coe_nonneg x) = vertexContribution K T x .sextic := by
  have h6 (i : ι) :
      (∫ t, vertexValue K .sextic i (x t) ∂vertexTimeMeasure H .sextic)
        = ∫ t in 0..(H : ℝ), (extendPath H.coe_nonneg x t i) ^ 6 :=
    closed_bulk_interval H x _
  simp only [physicalActionB, vertexContribution, vertexWeight, h6, div_eq_mul_inv]
  ring

private theorem wordValue_eq_prod {A : Type} (f : A → ℝ) (l : List A) :
    wordValue f l = ∏ j : Fin l.length, f (l.get j) := by
  induction l with
  | nil => simp [wordValue]
  | cons a l ih =>
    change wordValue f (a :: l) = ∏ j : Fin (l.length + 1), f ((a :: l).get j)
    rw [Fin.prod_univ_succ]
    simpa only [wordValue, List.get_cons_zero, List.get_cons_succ'] using
      congrArg (fun v ↦ f a * v) ih

/-- Literal mixed action A^r B^s before probability integration, with all site
maps, physical times, signed weights, endpoints and repeated slots retained. -/
theorem physical_mixed_action_tuple_expansion [DecidableEq ι] {H : ℝ≥0} (K : Matrix ι ι ℝ)
    {T : ℝ} (hT : 0 < T) (x : StatePath ι H) (r s : ℕ) :
    (physicalActionA K T H (extendPath H.coe_nonneg x)) ^ r *
        (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s =
      ((words (List.replicate r linearKinds ++ List.replicate s quadraticKinds)).map
        (fun w ↦ (∏ j : Fin w.length, vertexWeight T (w.get j)) *
          ∑ site : Fin w.length → ι,
            ∫ t, actionTupleProduct K w.get site x t ∂tupleTimeMeasure H w.get)).sum := by
  rw [physical_linear_action_vertices K hT x, physical_quadratic_action_vertex K T x,
    ← mixed_action_words (vertexContribution K T x) r s]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  rw [wordValue_eq_prod]
  exact vertex_products_eq_site_integrals K T w.get x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual fixed-observation action tuple satisfies the verified Fubini
interface with its original product of endpoint Diracs and bulk clocks.
There is no conditional-moment premise left in this theorem's statement. -/
theorem native_action_tuple_fubini [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {c : ℕ} (k : Fin c → VertexKind) (site : Fin c → ι) :
    let ν := tupleTimeMeasure H k
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    (∫ x, (∫ t, actionTupleProduct K k site x t ∂ν) ∂μ) =
      ∫ t, (let X := nativePathLegs (fun p : Fin c × Bool ↦ legRow K (site p.1) p.2)
                   (fun p ↦ t p.1)
             let m := fun p ↦ ∫ x, X x p ∂μ
             let S : Matrix (Fin c × Bool) (Fin c × Bool) ℝ :=
               fun p q ↦ cov[fun x ↦ X x p, fun x ↦ X x q; μ]
             Call17.wickFuel m S (tupleLegs k).length (tupleLegs k)) ∂ν := by
  dsimp only
  let ν := tupleTimeMeasure H k
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let : IsFiniteMeasure ν := tuple_time_finite H k
  let : IsProbabilityMeasure μ := by
    let Q := P.map (path.stateSegment H)
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
    change IsProbabilityMeasure (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘
      path.stateSegment H)) y)
    rw [native_shifted_kernel_eq_map K path hH y]
    change IsProbabilityMeasure (Q.map (shiftedPhysicalPath y))
    exact (Measure.isProbabilityMeasure_map_iff
      (C173.Call44.continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance
  obtain ⟨B, hB⟩ := native_tuple_abs_moments_uniform K hK hT path hind hH y k site 1 one_ne_zero
  have hSec (t : Fin c → Horizon (H : ℝ)) : Integrable (fun x ↦ actionTupleProduct K k site
    x t) μ := by
    have hCT : Continuous (fun x : StatePath ι H ↦ actionTupleProduct K k site x t) :=
      (continuous_action_tuple K k site).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : StatePath ι H ↦ t)))
    exact (integrable_norm_iff hCT.aestronglyMeasurable).mp
      (by simpa only [pow_one] using (hB t).1)
  exact native_conditional_action_tuple_fubini K hK hT path hind hH y k site ν μ rfl
    (continuous_action_tuple K k site).aestronglyMeasurable hSec B
    (fun t ↦ by simpa only [pow_one] using (hB t).2)

end C173.Call44
