/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.K4SeedEmbedding
public import LeanPool.WeightedClockIdentifiability.K4NormalizedSeed
public import LeanPool.WeightedClockIdentifiability.Connected43GuardExpressions

/-! DRE10 generic43 on each actual connected supported incidence topology.
The isolated prime seed, its ambient forest realization, all branch pole guards
and all prescribed nonflatness witnesses are derived before polynomial clearing.
No desired witness, chart or transfer equality is a final theorem premise. -/

@[expose] public section

namespace CXS6106n.GenericConnected43
open Matrix CXS61.PhysicalResponse CXS61.PartialStationarity
open PartialLocalFactors K4BranchCompleteness SparseDeterminants CellFactorization
open ControlledReadingPolynomials RationalCertificateClearing
open Connected43GuardExpressions Partial43Observations
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Controlled boundary models with invertible systems and the seed root occupation. -/
def BoundaryControlSpec (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : E → ℝ) : Prop :=
  ∀ b : Fin 6 → ℝ, (∀ k, 0 < b k) →
    IsUnit (killed (rateGenerator src dst
      (fun e => K4SeedEmbedding.liftMultiplier cell b e * f e)
      (fun e => K4SeedEmbedding.liftMultiplier cell b e * r e))) ∧
    IsUnit (normalized (rateGenerator src dst
      (fun e => K4SeedEmbedding.liftMultiplier cell b e * f e)
      (fun e => K4SeedEmbedding.liftMultiplier cell b e * r e))) ∧
    law (rateGenerator src dst
      (fun e => K4SeedEmbedding.liftMultiplier cell b e * f e)
      (fun e => K4SeedEmbedding.liftMultiplier cell b e * r e)) 0 =
    law (rateGenerator K4ObservationBridge.src K4ObservationBridge.dst
      (fun k => b k * K4FullInverse.normalizedForward k)
      (fun k => b k * K4FullInverse.normalizedReverse k)) 0

lemma boundary_readingExpression_spec (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (f r : E → ℝ) (hcontrol : BoundaryControlSpec src dst cell f r)
    (b : Fin 6 → ℝ) (hb : ∀ k, 0 < b k) :
    (readingExpression src dst (K4SeedEmbedding.liftMultiplier cell b)).ValidAt
      (Connected43GuardExpressions.rateAssignment f r) ∧
    (readingExpression src dst (K4SeedEmbedding.liftMultiplier cell b)).evaluate
      (Connected43GuardExpressions.rateAssignment f r) =
    (readingExpression K4ObservationBridge.src K4ObservationBridge.dst b).evaluate
      (Connected43GuardExpressions.rateAssignment K4FullInverse.normalizedForward
        K4FullInverse.normalizedReverse) := by
  have h := hcontrol b hb
  have ha := readingExpression_spec_of_normalized_unit src dst f r
    (K4SeedEmbedding.liftMultiplier cell b) h.2.1
  have hs := K4NormalizedSeed.positive_control_expression_spec b hb
  exact ⟨ha.1,ha.2.trans (h.2.2.trans hs.2.symm)⟩

/-- Actual ambient nonflat expressions are safe and nonzero on the constructed
seed whenever its already-derived control specification is supplied here. -/
lemma boundary_nonflat_witness (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (hc : Function.Injective cell) (f r : E → ℝ)
    (hcontrol : BoundaryControlSpec src dst cell f r)
    (g : ControlledReadingPolynomials.NonflatGuardIndex) :
    (cellGuardExpression src dst cell g).ValidAt (Connected43GuardExpressions.rateAssignment f r) ∧
    (cellGuardExpression src dst cell g).evaluate (Connected43GuardExpressions.rateAssignment
      f r) ≠ 0 := by
  have hn := (K4NormalizedSeed.normalized_guard_spec g).2
  cases g with
  | inl i =>
    have h1 := boundary_readingExpression_spec src dst cell f r hcontrol
      (fun k => 1 + singletonIncrement i 1 k)
      (PhysicalCellObservations.singleton_barrier_positive i 1 (by norm_num))
    have h2 := boundary_readingExpression_spec src dst cell f r hcontrol
      (fun k => 1 + singletonIncrement i 2 k)
      (PhysicalCellObservations.singleton_barrier_positive i 2 (by norm_num))
    rw [K4SeedEmbedding.liftMultiplier_singleton] at h1 h2
    refine ⟨⟨h1.1,h2.1⟩,?_⟩
    have he : (cellGuardExpression src dst cell (Sum.inl i)).evaluate
      (Connected43GuardExpressions.rateAssignment f r) =
        (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst id (Sum.inl
          i)).evaluate
          (Connected43GuardExpressions.rateAssignment K4FullInverse.normalizedForward
            K4FullInverse.normalizedReverse) := by
      simp only [cellGuardExpression, singletonDifferenceExpression,
        CanonicalGuardExpressions.evaluate_sub, Function.id_def]
      exact congrArg₂ (fun a b : ℝ => a - b) h1.2 h2.2
    exact he.symm ▸ hn
  | inr p =>
    have hij : p.val.1 ≠ p.val.2 := ne_of_lt p.property
    have h1 := boundary_readingExpression_spec src dst cell f r hcontrol
      (fun k => 1 + pairIncrement p.val.1 p.val.2 1 k)
      (PhysicalCellObservations.pair_barrier_positive p.val.1 p.val.2 1 (by norm_num))
    have h2 := boundary_readingExpression_spec src dst cell f r hcontrol
      (fun k => 1 + pairIncrement p.val.1 p.val.2 2 k)
      (PhysicalCellObservations.pair_barrier_positive p.val.1 p.val.2 2 (by norm_num))
    rw [K4SeedEmbedding.liftMultiplier_pair cell hc _ _ hij] at h1 h2
    refine ⟨⟨h1.1,h2.1⟩,?_⟩
    have he : (cellGuardExpression src dst cell (Sum.inr p)).evaluate
      (Connected43GuardExpressions.rateAssignment f r) =
        (cellGuardExpression K4ObservationBridge.src K4ObservationBridge.dst id (Sum.inr
          p)).evaluate
          (Connected43GuardExpressions.rateAssignment K4FullInverse.normalizedForward
            K4FullInverse.normalizedReverse) := by
      simp only [cellGuardExpression, pairDifferenceExpression,
        CanonicalGuardExpressions.evaluate_sub, Function.id_def]
      exact congrArg₂ (fun a b : ℝ => a - b) h1.2 h2.2
    exact he.symm ▸ hn

/-- One actual nonnegative supported boundary assignment witnesses all 145
actual branch/pole/nonflat expressions on every connected ambient topology. -/
theorem connected_topology_expression_witness (src dst : E → Fin (n + 1))
    (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (hconn : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (hc : Function.Injective cell) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) :
    ∃ x : E × Bool → ℝ, (∀ p, 0 ≤ x p) ∧
      ∀ g : Connected43GuardExpressions.GuardIndex,
        (expressions src dst cell g).ValidAt x ∧ (expressions src dst cell g).evaluate x ≠ 0 := by
  obtain ⟨f,r,hnonneg,hselected,hS,hM,hA,hB,hcontrol⟩ :=
    K4SeedEmbedding.connected_topology_seed src dst hconn cell hc w hw hs hd
  refine ⟨Connected43GuardExpressions.rateAssignment f r,?_,?_⟩
  · intro p
    cases p with
    | mk e b => cases b
                · exact (hnonneg e).1
                · exact (hnonneg e).2
  · intro g
    cases g with
    | inl g => exact selectedB_seedB_guard_witness src dst cell f r hS hB g
    | inr g => exact boundary_nonflat_witness src dst cell hc f r hcontrol g

/-- Nonzero actual cleared product and nonempty open positive locus, dense
relative to the positive orthant; all source-specific witnesses are derived. -/
theorem connected_generic_locus (src dst : E → Fin (n + 1))
    (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (hconn : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (hc : Function.Injective cell) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k)) :
    (∏ g : Connected43GuardExpressions.GuardIndex, factors src dst cell g) ≠ 0 ∧
    IsOpen (goodSet src dst cell) ∧ (goodSet src dst cell).Nonempty ∧
      {x : E × Bool → ℝ | ∀ p, 0 < x p} ⊆ closure (goodSet src dst cell) := by
  obtain ⟨x,hx,hg⟩ := connected_topology_expression_witness src dst cell w hconn hc hw hs hd
  have hwitness : ∀ g : Connected43GuardExpressions.GuardIndex,
      ∃ z : E × Bool → ℝ,
        (expressions src dst cell g).ValidAt z ∧ (expressions src dst cell g).evaluate z ≠ 0 :=
    fun g => ⟨x,hg g⟩
  have hopen := nonempty_open_of_expression_witnesses src dst cell hwitness
  exact ⟨finite_product_nonzero_of_expression_witnesses src dst cell hwitness,
    hopen.1,hopen.2,positive_orthant_subset_closure_of_expression_witnesses src dst cell hwitness⟩

/-- Every reference on the explicit generic43 locus identifies six original
normalized rates and original triangle affinity against every compatible
positive connected competitor, with independent exterior dimensions/types. -/
theorem generic43_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E')
    (hx : Connected43GuardExpressions.rateAssignment m.f m.r ∈ goodSet m.src m.dst m.cell)
    (hobs : PhysicalCell.Matches43 m m') :
    m'.NormalizedRates = m.NormalizedRates ∧
      m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity :=
  goodSet_actual43_identifies_original_affinity m m' hx hobs

end
end CXS6106n.GenericConnected43
