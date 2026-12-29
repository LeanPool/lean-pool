/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.GenericConnected43
public import LeanPool.WeightedClockIdentifiability.PartialWeighted43Observations
public import Mathlib.Algebra.MvPolynomial.Monad

/-! DRE10 §6, fixed positive weights. Source-state division substitutes the
actual unweighted generic43 cleared factors into original rate coordinates.
The connected-topology witness is constructed by lifting the already-derived
unweighted boundary witness. No weighted witness or chart is a final premise.
Weights are fixed, strictly positive, and may differ between competitors. -/

@[expose] public section

namespace CXS6106n.GenericWeightedConnected43

open Connected43GuardExpressions Partial43Observations PartialLocalFactors CellFactorization
open RationalCertificateClearing
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- A forward edge leaves `src`; its reverse leaves `dst`. -/
def coordinateWeight (src dst : E → Fin (n + 1)) (W : Fin (n + 1) → ℝ) :
    E × Bool → ℝ
  | (e,false) => W (src e)
  | (e,true) => W (dst e)

/-- The assignment of effective rate coordinates to the polynomial variables. -/
def effectiveAssignment (src dst : E → Fin (n + 1)) (W : Fin (n + 1) → ℝ)
    (x : E × Bool → ℝ) : E × Bool → ℝ :=
  fun p => x p / coordinateWeight src dst W p

/-- The assignment obtained by lifting the prescribed rate coordinates. -/
def liftAssignment (src dst : E → Fin (n + 1)) (W : Fin (n + 1) → ℝ)
    (x : E × Bool → ℝ) : E × Bool → ℝ :=
  fun p => coordinateWeight src dst W p * x p

omit [Fintype E] [DecidableEq E] in
theorem coordinateWeight_positive (src dst : E → Fin (n + 1))
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) (p : E × Bool) :
    0 < coordinateWeight src dst W p := by
  rcases p with ⟨e,b⟩
  cases b <;> exact hW _

omit [Fintype E] [DecidableEq E] in
theorem effective_liftAssignment (src dst : E → Fin (n + 1))
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) (x : E × Bool → ℝ) :
    effectiveAssignment src dst W (liftAssignment src dst W x) = x := by
  ext p
  exact mul_div_cancel_left₀ (x p) (ne_of_gt (coordinateWeight_positive src dst W hW p))

/-- Polynomial substitution by fixed source-state inverse weights. -/
def dividePolynomial (src dst : E → Fin (n + 1)) (W : Fin (n + 1) → ℝ)
    (P : MvPolynomial (E × Bool) ℝ) : MvPolynomial (E × Bool) ℝ :=
  MvPolynomial.aeval
    (fun p => MvPolynomial.C ((coordinateWeight src dst W p)⁻¹) * MvPolynomial.X p) P

omit [Fintype E] [DecidableEq E] in
theorem eval_dividePolynomial (src dst : E → Fin (n + 1))
    (W : Fin (n + 1) → ℝ) (P : MvPolynomial (E × Bool) ℝ) (x : E × Bool → ℝ) :
    MvPolynomial.eval x (dividePolynomial src dst W P) =
      MvPolynomial.eval (effectiveAssignment src dst W x) P := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) x
    (MvPolynomial.aeval (fun p => MvPolynomial.C ((coordinateWeight src dst W p)⁻¹) *
      MvPolynomial.X p) P) =
    MvPolynomial.eval₂Hom (RingHom.id ℝ) (effectiveAssignment src dst W x) P
  rw [MvPolynomial.map_aeval, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C]
  have he : (fun p : E × Bool => MvPolynomial.eval₂Hom (RingHom.id ℝ) x
      (MvPolynomial.C ((coordinateWeight src dst W p)⁻¹) * MvPolynomial.X p)) =
      effectiveAssignment src dst W x := by
    ext p
    simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.id_apply, effectiveAssignment, div_eq_mul_inv]
    exact mul_comm _ _
  rw [he]

/-- Exactly the 145 actual generic43 cleared factors, in original rate
coordinates, retaining all pole, branch and nonflatness guards. -/
def weightedFactors (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (W : Fin (n + 1) → ℝ) : GuardIndex → MvPolynomial (E × Bool) ℝ :=
  fun g => dividePolynomial src dst W (factors src dst cell g)

/-- The parameter locus satisfying the nonvanishing guards for weighted readings. -/
def weightedGoodSet (src dst : E → Fin (n + 1)) (cell : Fin 6 → E)
    (W : Fin (n + 1) → ℝ) : Set (E × Bool → ℝ) :=
  PositiveGenericSet.positiveGoodSet (weightedFactors src dst cell W)

/-- The weighted locus is precisely the pullback of the actual unweighted
locus under source-state division, including positivity and every guard. -/
theorem weightedGoodSet_iff_effective_goodSet (src dst : E → Fin (n + 1))
    (cell : Fin 6 → E) (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i)
    (x : E × Bool → ℝ) :
    x ∈ weightedGoodSet src dst cell W ↔
      effectiveAssignment src dst W x ∈ goodSet src dst cell := by
  rw [goodSet_eq_polynomial_locus]
  change ((∀ p, 0 < x p) ∧ ∀ g, MvPolynomial.eval x
      (weightedFactors src dst cell W g) ≠ 0) ↔
    ((∀ p, 0 < effectiveAssignment src dst W x p) ∧ ∀ g,
      MvPolynomial.eval (effectiveAssignment src dst W x) (factors src dst cell g) ≠ 0)
  have hpos : (∀ p, 0 < x p) ↔ ∀ p, 0 < effectiveAssignment src dst W x p := by
    simp only [effectiveAssignment, div_pos_iff_of_pos_right
      (coordinateWeight_positive src dst W hW _)]
  simp only [weightedFactors, eval_dividePolynomial, hpos]

/-- Source-row multiplication lifts the derived nonnegative boundary seed.
This constructs a simultaneous nonzero witness for all weighted factors. -/
theorem connected_topology_factor_witness (src dst : E → Fin (n + 1))
    (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (hconn : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (hc : Function.Injective cell) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k))
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    ∃ x : E × Bool → ℝ, (∀ p, 0 ≤ x p) ∧
      ∀ g : GuardIndex, MvPolynomial.eval x (weightedFactors src dst cell W g) ≠ 0 := by
  obtain ⟨x,hx,hg⟩ := GenericConnected43.connected_topology_expression_witness
    src dst cell w hconn hc hw hs hd
  refine ⟨liftAssignment src dst W x,?_,?_⟩
  · intro p
    exact mul_nonneg (coordinateWeight_positive src dst W hW p).le (hx p)
  · intro g
    rw [weightedFactors, eval_dividePolynomial, effective_liftAssignment src dst W hW]
    exact (RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mpr
      ⟨RationalExpression.validAt_safety _ _ (hg g).1,(hg g).2⟩

/-- For every fixed compatible connected topology and fixed positive weight
vector, the actual weighted generic43 product is nonzero and its positive locus
is nonempty, open, and dense relative to the positive orthant. -/
theorem connected_generic_locus (src dst : E → Fin (n + 1))
    (cell : Fin 6 → E) (w : Fin 3 → Fin n)
    (hconn : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (hc : Function.Injective cell) (hw : Function.Injective w)
    (hs : ∀ k, src (cell k) = vertexMap w (cellTail k))
    (hd : ∀ k, dst (cell k) = vertexMap w (cellHead k))
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    (∏ g : GuardIndex, weightedFactors src dst cell W g) ≠ 0 ∧
      IsOpen (weightedGoodSet src dst cell W) ∧
      (weightedGoodSet src dst cell W).Nonempty ∧
      {x : E × Bool → ℝ | ∀ p, 0 < x p} ⊆ closure (weightedGoodSet src dst cell W) := by
  classical
  obtain ⟨z,_,hz⟩ := connected_topology_factor_witness src dst cell w hconn hc hw hs hd W hW
  have hwitness : ∀ g : GuardIndex, ∃ y : E × Bool → ℝ,
      MvPolynomial.eval y (weightedFactors src dst cell W g) ≠ 0 := fun g => ⟨z,hz g⟩
  have hopen := PositiveGenericSet.nonempty_open_positive_locus
    (weightedFactors src dst cell W) hwitness
  refine ⟨?_,hopen.1,hopen.2,?_⟩
  · simpa using PositiveGenericSet.finite_product_nonzero Finset.univ
      (weightedFactors src dst cell W) (fun g _ => hwitness g)
  · intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hg⟩ := PositiveGenericSet.simultaneous_nonvanishing_in_box Finset.univ
      (weightedFactors src dst cell W) (fun g _ => hwitness g)
      (fun p => Set.Ioo (x p) (x p + ε))
      (fun p => Set.Ioo_infinite (by linarith))
    refine ⟨y,⟨fun p => lt_trans (hx p) (hy p).1,fun g => hg g (by simp)⟩,?_⟩
    apply (dist_pi_lt_iff hε).mpr
    intro p
    rw [Real.dist_eq,abs_of_nonpos (by linarith [(hy p).1])]
    linarith [(hy p).2]

theorem effective_rateAssignment (m : PhysicalCell n E)
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    effectiveAssignment m.src m.dst W (rateAssignment m.f m.r) =
      rateAssignment (PartialWeighted43Observations.effective m W hW).f
        (PartialWeighted43Observations.effective m W hW).r := by
  ext p
  rcases p with ⟨e,b⟩
  cases b <;> rfl

/-- Each generic weighted reference identifies the ORIGINAL six normalized
rates and triangle affinity against every positive connected compatible
competitor. Dimension, edge type, positive weights and gain are independent. -/
theorem generic43_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E')
    (W : Fin (n + 1) → ℝ) (W' : Fin (n' + 1) → ℝ)
    (hW : ∀ i, 0 < W i) (hW' : ∀ i, 0 < W' i)
    (hx : rateAssignment m.f m.r ∈ weightedGoodSet m.src m.dst m.cell W)
    (hobs : PartialWeighted43Observations.Matches43 m m' W W') :
    m'.NormalizedRates = m.NormalizedRates ∧
      m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity := by
  have he := (weightedGoodSet_iff_effective_goodSet m.src m.dst m.cell W hW _).mp hx
  rw [effective_rateAssignment m W hW] at he
  have hj := GenericConnected43.generic43_identifies_original_affinity
    (PartialWeighted43Observations.effective m W hW)
    (PartialWeighted43Observations.effective m' W' hW') he
    (PartialWeighted43Observations.matches43_effective m m' W W' hW hW' hobs)
  rw [PartialWeighted43Observations.effective_normalizedRates,
    PartialWeighted43Observations.effective_normalizedRates,
    (PartialWeighted43Observations.effective_cycle m' W' hW').1,
    (PartialWeighted43Observations.effective_cycle m W hW).1,
    (PartialWeighted43Observations.effective_cycle m' W' hW').2,
    (PartialWeighted43Observations.effective_cycle m W hW).2] at hj
  exact hj

end
end CXS6106n.GenericWeightedConnected43
