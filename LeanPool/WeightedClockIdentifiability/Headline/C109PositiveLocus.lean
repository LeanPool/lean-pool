/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109GenericChart

/-! A separate witness for each finite guard suffices for the dense
algebraic-open reference locus on a fixed topology. -/

@[expose] public section

open C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109PhysicalUniqueness C109GenericChart
open CXS6106n.PhysicalTransferExpressions CXS6106n.PositiveGenericSet
open CXS6106n.RationalCertificateClearing

namespace C109PositiveLocus

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {src dst : E → Fin (N + 1)}

/-- One polynomial cutting out the simultaneous good set for this topology. -/
def polynomial (p : Layout (n := n) src dst) : Polynomial (E × Bool) := by
  classical
  let _ := Fintype.ofFinite (Index n)
  exact ∏ i : Index n, factor p i

/-- The positive algebraic-open locus in the physical rate variables. -/
def goodSet (p : Layout (n := n) src dst) : Set (E × Bool → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ MvPolynomial.eval x (polynomial p) ≠ 0}

theorem goodSet_eq (p : Layout (n := n) src dst) :
    goodSet p = positiveGoodSet (factor p) := by
  classical
  let _ := Fintype.ofFinite (Index n)
  ext x
  change ((∀ j, 0 < x j) ∧ MvPolynomial.eval x (polynomial p) ≠ 0) ↔
    ((∀ j, 0 < x j) ∧ ∀ i, MvPolynomial.eval x (factor p i) ≠ 0)
  unfold polynomial
  rw [map_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Point witnesses for each factor prove nonempty openness and density
relative to the positive orthant. Witnesses need not occur at the same point. -/
theorem nonempty_open_dense (p : Layout (n := n) src dst)
    (hw : ∀ i, ∃ x : E × Bool → ℝ, MvPolynomial.eval x (factor p i) ≠ 0) :
    IsOpen (goodSet p) ∧ (goodSet p).Nonempty ∧
      {x | ∀ j, 0 < x j} ⊆ closure (goodSet p) := by
  classical
  let _ := Fintype.ofFinite (Index n)
  rw [goodSet_eq]
  refine ⟨positiveGoodSet_isOpen _, positiveGoodSet_nonempty _ hw, ?_⟩
  intro x hx
  have h0 : ∀ j, 0 < x j := hx
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y, hbox, hg⟩ := simultaneous_nonvanishing_in_box Finset.univ (factor p)
    (fun i _ ↦ hw i) (fun i ↦ Set.Ioo (x i) (x i + ε))
    (fun i ↦ Set.Ioo_infinite (by linarith))
  refine ⟨y, ⟨fun i ↦ (h0 i).trans (hbox i).1, fun i ↦ hg i (by simp)⟩, ?_⟩
  apply (dist_pi_lt_iff he).mpr
  intro i
  rw [Real.dist_eq, abs_of_nonpos (by linarith [(hbox i).1])]
  linarith [(hbox i).2]

/-- The full physical conclusion holds on the indicated algebraic-open chart. -/
theorem identify_on_locus {N' : ℕ} {E' : Type*} [Fintype E']
    (x : Model n N E) (y : Model n N' E')
    (hg : rateAssignment x.f x.r ∈ goodSet x.layout) (hobs : Agreement x y) :
    (∀ d, (∀ i, 0 < 1 + d i) → observe x d = observe y d) ∧
      Real.log (affinityRatio x) = Real.log (affinityRatio y) := by
  rw [goodSet_eq] at hg
  exact identification_on_polynomial_chart x y hg.2 hobs

end

end C109PositiveLocus

end
