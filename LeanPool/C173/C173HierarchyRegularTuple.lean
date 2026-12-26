/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyCommonEq24

/-! Theorem 4 fixed-clock physical cancellation, with the exact common
modal covariance and the literal transformed action weights now internal. -/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory ProbabilityTheory Set Polynomial
open scoped NNReal BigOperators

namespace C173.Hierarchy
open Pathwise Call04 Call40
open RootDensity (harmonicGraphMatrix)

variable {U V Ω Ω' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private def transformedOrder {c : ℕ} (l : Fin c × Bool) : ℕ :=
  if l.2 then 1 else 0

private theorem hierarchyLegs_eq_eq24 {c : ℕ} {H : ℝ} (K : Matrix U U ℝ)
    (site : Fin c → U) (t : Fin c → Horizon H) :
    hierarchyLegs K site t = eq24Legs K transformedOrder (fun l ↦ site l.1) (fun l ↦ t l.1) := by
  have h : hierarchyLegRow K site = fun (l : Fin c × Bool) ↦ (K ^ (transformedOrder l))
    (site l.1) := by
    funext l j
    rcases l with ⟨i, b⟩
    cases b <;> simp [hierarchyLegRow, Call40.legRow, transformedOrder, Matrix.one_apply]
  change nativePathLegs (hierarchyLegRow K site) (fun l ↦ t l.1) =
    nativePathLegs (fun l ↦ (K ^ (transformedOrder l)) (site l.1)) (fun l ↦ t l.1)
  rw [h]

variable [Nonempty U] [Nonempty V]

/-- Pointwise in the physical action clocks, the entire native conditional
tuple integrands cancel. The only graph-comparison premise is the frozen
bounded-treewidth homomorphism assumption on a same-size regular pair
of the same degree. There is no supplied covariance or Wick premise. -/
theorem native_regular_hierarchy_tuple_cancel {r s w0 : ℕ}
    (hw : 2 ≤ w0) (ho : r + 2 * s ≤ w0 + 1)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w0)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    (kind : Fin (r + s) → VertexKind) (t : Fin (r + s) → Horizon (H : ℝ)) :
    hierarchyTupleIntegrand (harmonicGraphMatrix G α κ) T
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) kind t =
    hierarchyTupleIntegrand (harmonicGraphMatrix G' α κ) T
      (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) kind t := by
  let c := r + s
  let a : Fin c × Bool → ℕ := transformedOrder
  let K := harmonicGraphMatrix G α κ
  let K' := harmonicGraphMatrix G' α κ
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let μ' := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
  let m (l : Fin c × Bool) := α ^ (a l) * (y (t l.1)/(Fintype.card U : ℝ))
  let p (l q : Fin c × Bool) :=
    eq24CommonPolynomial G G' α κ T d (a l) (a q) (t l.1).val (t q.1).val
  let j (l q : Fin c × Bool) := eq24BrightCorrection α T (Fintype.card U) (a l) (a q) (t
    l.1).val (t q.1).val
  let u0 : U := Classical.choice ‹Nonempty U›
  let v0 : V := Classical.choice ‹Nonempty V›
  have hR' (site : Fin c → U) :=
    (native_eq24_common_polynomial_moments G G' hd hd' hSize hα hκ hT R S hiR hiS hH y
      a (fun l ↦ site l.1) (fun _ ↦ v0) (fun l ↦ t l.1)).1
  have hS' (site : Fin c → V) :=
    (native_eq24_common_polynomial_moments G G' hd hd' hSize hα hκ hT R S hiR hiS hH y
      a (fun _ ↦ u0) (fun l ↦ site l.1) (fun l ↦ t l.1)).2
  have hR : HierarchyLegReadback G K μ t m (interpolationTerms p) (interpolationWeight p j) := by
    apply hierarchyLegReadback_of_aeval
    · intro site l
      rw [hierarchyLegs_eq_eq24]
      exact (hR' site).1 l
    · intro site l q
      rw [hierarchyLegs_eq_eq24]
      exact (hR' site).2 l q
  have hS : HierarchyLegReadback G' K' μ' t m (interpolationTerms p) (interpolationWeight p j) := by
    apply hierarchyLegReadback_of_aeval
    · intro site l
      rw [hierarchyLegs_eq_eq24]
      exact (hS' site).1 l
    · intro site l q
      rw [hierarchyLegs_eq_eq24]
      exact (hS' site).2 l q
  exact native_hierarchy_tuple_cancel hw ho G G' ha
    (RootDensity.harmonicGraphMatrix_posDef G hα hκ) (RootDensity.harmonicGraphMatrix_posDef
      G' hα hκ)
    hT R S hiR hiS hH y kind t m (interpolationTerms p) (interpolationWeight p j) hR hS

end C173.Hierarchy
