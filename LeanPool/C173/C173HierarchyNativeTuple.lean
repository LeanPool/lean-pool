/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HierarchyWickJoin
public import LeanPool.C173.C173NativeConditionalWick

/-! Seat the finite cancellation on literal conditional Wick integrals
for ordered physical action vertices. The only Gaussian input not already
consumed by the native recurrence is the exact common interpolation
readback for the actual leg means and covariances (C173 Eq. 24). -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace C173.Hierarchy

open Call04 Call40 Pathwise

/-- One spatial center for either ordinary X or transformed KX at a
physical action vertex; the flag selects the literal spatial row. -/
def hierarchyLegRow {U : Type} [DecidableEq U] {c : ℕ}
    (K : Matrix U U ℝ) (site : Fin c → U) (a : Fin c × Bool) (j : U) : ℝ :=
  if a.2 then K (site a.1) j else if site a.1 = j then 1 else 0

/-- Evaluations of transformed or ordinary legs at the same single
physical clock for each vertex, with the flags retained. -/
def hierarchyLegs {U : Type} [Fintype U] [DecidableEq U] {c : ℕ} {H : ℝ}
    (K : Matrix U U ℝ) (site : Fin c → U) (t : Fin c → Horizon H)
    (x : StatePath U H) : (Fin c × Bool) → ℝ :=
  nativePathLegs (hierarchyLegRow K site) (fun a ↦ t a.1) x

/-- Fixed weights of the two endpoints, bulk transformed quartic, bulk
trace and bulk sextic; no diagram multiplicity is absorbed here. -/
def hierarchyVertexWeight (T : ℝ) : VertexKind → ℝ
  | .endpointZero | .endpointHorizon => (8*T)⁻¹
  | .force => (2*T)⁻¹
  | .trace => -(3/2)
  | .sextic => (4*T)⁻¹

/-- Actual physical action-tuple integrand at fixed clocks, conditional
on the observed scalar path, and summed over the original site maps. -/
def hierarchyTupleIntegrand {U : Type} [Fintype U] [DecidableEq U] {c : ℕ} {H : ℝ}
    (K : Matrix U U ℝ) (T : ℝ) (μ : Measure (StatePath U H))
    (kind : Fin c → VertexKind) (t : Fin c → Horizon H) : ℝ :=
  (∏ a, hierarchyVertexWeight T (kind a)) *
    ∑ site : Fin c → U, ∫ x, Call29.occurrenceProduct (hierarchyLegs K site t x) (tupleLegs kind) ∂μ

/-- Exact finite covariance/mean input, with a common polynomial prescribed
on both spectra. This is a statement about the actual supplied conditional
kernel and not an assumed moment or cancellation. -/
def HierarchyLegReadback {U : Type} [Fintype U] [DecidableEq U] {c : ℕ} {H : ℝ}
    (G : SimpleGraph U) [DecidableRel G.Adj]
    (K : Matrix U U ℝ) (μ : Measure (StatePath U H)) (t : Fin c → Horizon H)
    (m : Fin c × Bool → ℝ)
    (terms : (Fin c × Bool) → (Fin c × Bool) → List CovBasis)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ) : Prop :=
  ∀ site : Fin c → U,
    (∀ a, (∫ x, hierarchyLegs K site t x a ∂μ) = m a) ∧
    ∀ a b, cov[fun x ↦ hierarchyLegs K site t x a, fun x ↦ hierarchyLegs K site t x b; μ] =
      polynomialCov G site terms w a b

variable {Ω Ω' U V : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private theorem physical_occurrence_eq_polynomial_wick
    (G : SimpleGraph U) [DecidableRel G.Adj] {K : Matrix U U ℝ} (hK : K.PosDef)
    {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {c : ℕ} (t : Fin c → Horizon (H : ℝ)) (site : Fin c → U)
    (m : Fin c × Bool → ℝ)
    (terms : (Fin c × Bool) → (Fin c × Bool) → List CovBasis)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ)
    (xs : List (Fin c × Bool))
    (hRead : HierarchyLegReadback G K
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y) t m terms w) :
    (∫ x, Call29.occurrenceProduct (hierarchyLegs K site t x) xs
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y) =
        Call17.wickFuel m (polynomialCov G site terms w) xs.length xs := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let X := hierarchyLegs K site t
  have hW : (∫ x, Call29.occurrenceProduct (X x) xs ∂μ) =
      Call17.wickFuel (fun j ↦ ∫ x, X x j ∂μ)
        (fun i j ↦ cov[fun x ↦ X x i, fun x ↦ X x j; μ]) xs.length xs :=
    native_harmonic_conditional_occurrence K hK hT path hind hH y
      (hierarchyLegRow K site) (fun a ↦ t a.1) xs
  have hM : (fun j ↦ ∫ x, X x j ∂μ) = m := funext (hRead site).1
  have hC : (fun i j ↦ cov[fun x ↦ X x i, fun x ↦ X x j; μ]) =
      polynomialCov G site terms w := funext fun i ↦ funext ((hRead site).2 i)
  rw [hM,hC] at hW
  exact hW

/-- Literal fixed-clock conditional action tuple cancels in the frozen
hierarchy. The reference is the actual shifted-dark kernel on each graph;
no row weights, hom counts or quotient numberings are supplied separately. -/
theorem native_hierarchy_tuple_cancel {r s w0 : ℕ} (hw : 2 ≤ w0) (ho : r + 2 * s ≤ w0 + 1)
    (G : SimpleGraph U) (G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (ha : Agree G.Adj G'.Adj w0)
    {K : Matrix U U ℝ} {K' : Matrix V V ℝ} (hK : K.PosDef) (hK' : K'.PosDef)
    {T : ℝ} (hT : 0 < T)
    (R : GibbsQuarticPath P K 0 0 T) (S : GibbsQuarticPath P' K' 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) (kind : Fin (r + s) → VertexKind)
    (t : Fin (r + s) → Horizon (H : ℝ)) (m : Fin (r + s) × Bool → ℝ)
    (terms : (Fin (r + s) × Bool) → (Fin (r + s) × Bool) → List CovBasis)
    (w : (Fin (r + s) × Bool) → (Fin (r + s) × Bool) → CovBasis → ℝ)
    (hR : HierarchyLegReadback G K
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) t m terms w)
    (hS : HierarchyLegReadback G' K'
      (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) t m terms w) :
    hierarchyTupleIntegrand K T
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) kind t =
    hierarchyTupleIntegrand K' T
      (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) kind t := by
  unfold hierarchyTupleIntegrand
  congr 1
  simp_rw [physical_occurrence_eq_polynomial_wick G hK hT R hiR hH y t _ m terms w _ hR,
    physical_occurrence_eq_polynomial_wick G' hK' hT S hiS hH y t _ m terms w _ hS]
  exact literal_polynomial_wick_cancel G G' ha hw (by omega) m terms w (tupleLegs kind)

end C173.Hierarchy
