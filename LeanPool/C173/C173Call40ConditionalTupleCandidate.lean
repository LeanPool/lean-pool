/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call40Tuple
public import LeanPool.C173.C173NativeConditionalWick
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Native ordered physical action tuples and conditional Fubini

This candidate has not been replayed on the warm native seat. The local cache
does not include the native conditional Wick object or product integration.
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173.Call40
open C173.Pathwise

noncomputable section

/-- One vertex's physical integration measure, on the closed native horizon.
Lebesgue measure pulled back by the subtype inclusion is the bulk measure;
each endpoint has unit Dirac mass. -/
def vertexTimeMeasure (H : ℝ≥0) : VertexKind → Measure (Horizon (H : ℝ))
  | .endpointZero => Measure.dirac ⟨0, ⟨le_rfl, H.coe_nonneg⟩⟩
  | .endpointHorizon => Measure.dirac ⟨H, ⟨H.coe_nonneg, le_rfl⟩⟩
  | _ => (volume : Measure ℝ).comap Subtype.val

/-- Exact constant multiplier in the literal linear or quadratic action. -/
def vertexWeight (T : ℝ) : VertexKind → ℝ
  | .endpointZero | .endpointHorizon => (8*T)⁻¹
  | .force => (2*T)⁻¹
  | .trace => -(3/2)
  | .sextic => (4*T)⁻¹

/-- Product of the designated vertex time measures, with one time *per vertex*.
A Dirac slot therefore inserts an endpoint without an extra time factor. -/
def tupleTimeMeasure {c : ℕ} (H : ℝ≥0) (k : Fin c → VertexKind) :
    Measure (Fin c → Horizon (H : ℝ)) :=
  Measure.pi fun i ↦ vertexTimeMeasure H (k i)

/-- The product of the separate one-clock factors equals the tuple integral,
even when some of the measures are endpoint Diracs. -/
theorem tuple_integral_factorization {c : ℕ} (H : ℝ≥0) (k : Fin c → VertexKind)
    [∀ i : Fin c, SigmaFinite (vertexTimeMeasure H (k i))]
    (f : Fin c → Horizon (H : ℝ) → ℝ) :
    (∫ t, (∏ i, f i (t i)) ∂tupleTimeMeasure H k) =
      ∏ i, ∫ t, f i t ∂vertexTimeMeasure H (k i) :=
  integral_fintype_prod_eq_prod f

/-- A uniform L¹ section bound under the fixed conditional kernel suffices
for joint integrability, since the time product measure is finite. -/
theorem integrable_prod_of_uniform_sections
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {μ : Measure S} [SFinite μ] {ν : Measure A} [IsFiniteMeasure ν]
    (F : S × A → ℝ) (hF : AEStronglyMeasurable F (μ.prod ν)) (B : ℝ)
    (hSec : ∀ t, Integrable (fun x ↦ F (x, t)) μ)
    (hB : ∀ t, (∫ x, ‖F (x, t)‖ ∂μ) ≤ B) :
    Integrable F (μ.prod ν) := by
  apply (integrable_prod_iff' hF).2
  refine ⟨Filter.Eventually.of_forall hSec, ?_⟩
  apply (integrable_const B).mono' hF.norm.prod_swap.integral_prod_right'
  filter_upwards with t
  change ‖∫ x, ‖F (x,t)‖ ∂μ‖ ≤ B
  rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg (F (x,t)))]
  exact hB t

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {P : Measure Ω}

/-- The spatial coefficient row of a physical leg: identity for X, K for KX.
The index of the row is the original spatial center, not an extra site. -/
def legRow (K : Matrix ι ι ℝ) (i : ι) (a : Bool) : ι → ℝ :=
  fun j ↦ if a then K i j else if i = j then 1 else 0

/-- Actual occurrence product for the chosen types, site map and time tuple. -/
def actionTupleProduct {H : ℝ} {c : ℕ} (K : Matrix ι ι ℝ) (k : Fin c → VertexKind)
    (site : Fin c → ι) (x : StatePath ι H) (t : Fin c → Horizon H) : ℝ :=
  Call29.occurrenceProduct
    (nativePathLegs (fun p : Fin c × Bool ↦ legRow K (site p.1) p.2) (fun p ↦ t p.1) x)
    (tupleLegs k)

/-- Exact conditional Fubini readback to the native occurrence Wick polynomial.
The two explicit unresolved inputs are joint measurability and the uniform
conditional L¹ estimate. They refer to the original harmonic kernel and are
not deduced merely from unconditional moments of the total action. -/
theorem native_conditional_action_tuple_fubini [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {c : ℕ} (k : Fin c → VertexKind) (site : Fin c → ι)
    (ν : Measure (Fin c → Horizon (H : ℝ))) [IsFiniteMeasure ν]
    (μ : Measure (StatePath ι H)) [SFinite μ]
    (hμ : μ = Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y)
    (hMeas : AEStronglyMeasurable (Function.uncurry (actionTupleProduct K k site)) (μ.prod ν))
    (hSec : ∀ t, Integrable (fun x ↦ actionTupleProduct K k site x t) μ)
    (B : ℝ) (hB : ∀ t, (∫ x, ‖actionTupleProduct K k site x t‖ ∂μ) ≤ B) :
    (∫ x, (∫ t, actionTupleProduct K k site x t ∂ν) ∂μ) =
      ∫ t, (let X := nativePathLegs (fun p : Fin c × Bool ↦ legRow K (site p.1) p.2)
                   (fun p ↦ t p.1)
             let m := fun p ↦ ∫ x, X x p ∂μ
             let S : Matrix (Fin c × Bool) (Fin c × Bool) ℝ :=
               fun p q ↦ cov[fun x ↦ X x p, fun x ↦ X x q; μ]
             Call17.wickFuel m S (tupleLegs k).length (tupleLegs k)) ∂ν := by
  have hInt := integrable_prod_of_uniform_sections
    (Function.uncurry (actionTupleProduct K k site)) hMeas B hSec hB
  rw [integral_integral_swap hInt]
  apply integral_congr_ae
  filter_upwards with t
  rw [hμ]
  exact native_harmonic_conditional_occurrence K hK hT path hind hH y
    (fun p : Fin c × Bool ↦ legRow K (site p.1) p.2) (fun p ↦ t p.1) (tupleLegs k)

end
end C173.Call40
