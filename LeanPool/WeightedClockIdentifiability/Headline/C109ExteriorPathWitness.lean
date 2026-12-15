/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109ExteriorEmbedding
public import LeanPool.WeightedClockIdentifiability.Headline.C109BranchPolynomial

/-! Carry the all-length pure path branch witnesses to every prescribed
exterior via the actual transient-forest boundary of Appendix B.5. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109BranchGuards C109BranchPolynomial C109RationalGuards
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.SharedRankOneCycles
open CXS6106n.PhysicalTransferExpressions CXS6106n.RationalCertificateClearing
open CXS6106n.CellObservationUniqueness

namespace C109ExteriorPathWitness

variable {n N : ℕ} {E : Type*} [Fintype E] {src dst : E → Fin (N + 1)}

/-- An ambient cofactor entry is valid and has the same value as the isolated
entry if both physical transfers and their determinant nonvanishing carry over. -/
theorem entry_of_transfer_brackets (p : Layout (n := n) src dst) (F R : E → ℝ)
    (x : Model n (n + 3) (Control n))
    (hA : (physicalA src dst F R).submatrix p.edge p.edge = A x)
    (hB : (physicalB src dst F R).submatrix p.edge p.edge = B x)
    (hdetA : (normalized (rateGenerator src dst F R)).det ≠ 0)
    (hdetB : (killed (rateGenerator src dst F R)).det ≠ 0)
    (i k : Control n) (hj : j x i ≠ 0) (hh : h x k ≠ 0) :
    (entry p i k).ValidAt (rateAssignment F R) ∧
      (entry p i k).evaluate (rateAssignment F R) = Z x i k := by
  have hae := expressionA_evaluate src dst F R (p.edge i) (p.edge k)
  have hbe := expressionB_evaluate src dst F R (p.edge i) (p.edge k)
  have hA' := congrFun (congrFun hA i) k
  have hB' := congrFun (congrFun hB i) k
  rw [Matrix.submatrix_apply] at hA' hB'
  have hdiff : A x i k - B x i k = C109PhysicalReadout.j x i * h x k := by
    rw [physical_pair x]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, add_sub_cancel_left]
  have hdiv : C109PhysicalReadout.j x i * h x k ≠ 0 := mul_ne_zero hj hh
  have hb := CXS6106n.Connected43GuardExpressions.expressionB_valid_of_killed_det src dst F R
    hdetB (p.edge i) (p.edge k)
  constructor
  · constructor
    · exact hb
    constructor
    · constructor
      · change True ∧ True ∧ CXS6106n.PhysicalTransferPolynomials.evaluation F R
          (CXS6106n.PhysicalTransferPolynomials.denominatorA src dst) ≠ 0
        rw [CXS6106n.PhysicalTransferPolynomials.eval_denominatorA]
        exact ⟨trivial,trivial,hdetA⟩
      · exact hb
    · change (expressionA src dst (p.edge i) (p.edge k)).evaluate (rateAssignment F R) +
        -(expressionB src dst (p.edge i) (p.edge k)).evaluate (rateAssignment F R) ≠ 0
      rwa [hae,hbe,hA',hB',← sub_eq_add_neg,hdiff]
  · change (expressionB src dst (p.edge i) (p.edge k)).evaluate (rateAssignment F R) *
      ((expressionA src dst (p.edge i) (p.edge k)).evaluate (rateAssignment F R) +
        -(expressionB src dst (p.edge i) (p.edge k)).evaluate (rateAssignment F R))⁻¹ = _
    rw [hae,hbe,hA',hB',← sub_eq_add_neg,hdiff]
    rfl

private theorem path_only (q : WrongBranch n) (hA : ¬ AnchorFlip q.val)
    (hM : ¬ ∃ i, MixedFlipAt q.val i) :
    C109EnergyBranches.PathOnly q.val ∧
      ∃ i j : Path n, q.val.flip (path i) (path j) = true := by
  have hp : C109EnergyBranches.PathOnly q.val := by
    intro i e
    apply Bool.eq_false_of_not_eq_true
    intro h
    rcases e with e | e
    · exact hA ⟨i,e,h⟩
    · apply hM
      exact ⟨e,i,(q.val.symm (.inl i) (.inr e)).symm.trans h⟩
  refine ⟨hp, ?_⟩
  obtain ⟨i,j,h⟩ := q.property
  rcases i with i | i
  · exact (Bool.noConfusion ((hp i j).symm.trans h))
  rcases j with j | j
  · have hh := q.val.symm (.inr i) (.inl j)
    exact (Bool.noConfusion ((hp j (.inr i)).symm.trans (hh.symm.trans h)))
  · exact ⟨i,j,h⟩

/-- Each pure path branch has a nonzero polynomial witness on any fixed
connected exterior topology. Its rates can be taken at the forest boundary. -/
theorem witness (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst)
    (q : WrongBranch n) (hA : ¬ AnchorFlip q.val) (hM : ¬ ∃ i, MixedFlipAt q.val i) :
    ∃ x : E × Bool → ℝ, MvPolynomial.eval x (factor p q) ≠ 0 := by
  classical
  let x := C109EnergyModel.seed n
  obtain ⟨F,R,_,hAF,hBF,hunits⟩ :=
    C109ExteriorEmbedding.layout_boundary src dst hc p x.f x.r x.hf x.hr
  have hOne : C109ExteriorEmbedding.liftMultiplier p.edge (fun _ : Control n ↦ 1) =
      (fun _ ↦ 1) := by
    funext e
    simp [C109ExteriorEmbedding.liftMultiplier]
  have hu := hunits (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  simp only [hOne,one_mul] at hu
  have hdA := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu.2.1)
  have hdB := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu.1)
  obtain ⟨hj,hh⟩ := signal_factors_nonzero _ _ (C109EnergyModel.seed_signal n)
  have he (i k : Control n) := entry_of_transfer_brackets p F R x hAF hBF hdA hdB i k (hj i) (hh k)
  have hE (i k : Control n) :
      (branchEntry p q.val i k).ValidAt (rateAssignment F R) ∧
        (branchEntry p q.val i k).evaluate (rateAssignment F R) = oriented (Z x) q.val i k := by
    change (if q.val.flip i k then entry p k i else entry p i k).ValidAt (rateAssignment F R) ∧
      (if q.val.flip i k then entry p k i else entry p i k).evaluate (rateAssignment F R) =
        if q.val.flip i k then Z x k i else Z x i k
    split_ifs
    · exact he k i
    · exact he i k
  have hmat : (fun i k ↦ (branchEntry p q.val i k).evaluate (rateAssignment F R)) =
      oriented (Z x) q.val := funext fun i ↦ funext fun k ↦ (hE i k).2
  refine ⟨rateAssignment F R, ?_⟩
  unfold factor
  rw [ite_eq_right hA,dite_eq_right hM]
  apply (C109GramPolynomial.gram_eval_ne_zero_iff _ _ (fun i k ↦ (hE i k).1)).mpr
  rw [hmat,C109EnergyModel.seed_Z n]
  exact C109EnergyBranches.isolated_path_branch_gram n q.val (path_only q hA hM).1
    (path_only q hA hM).2

end C109ExteriorPathWitness

end
