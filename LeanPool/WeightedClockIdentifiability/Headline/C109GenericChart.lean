/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109BranchPolynomial

/-! The finite product of the pair-branch and response-gap polynomials
suffices for physical identification. The nonzero witnesses are case-specific. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109PhysicalUniqueness C109GuardedReadout
open CXS61.SharedRankOneCycles
open CXS6106n.RationalCertificateClearing CXS6106n.PhysicalTransferExpressions
open CXS6106n.MatrixObservations CXS6106n.ObservationSeparation CXS6106n.SparseDeterminants

namespace C109GenericChart

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] {src dst : E → Fin (N + 1)}

/-- Indices of two-amplitude gaps for singleton controls and pairs of distinct controls. -/
abbrev Gap (n : ℕ) := Control n ⊕ {ij : Control n × Control n // ij.1 ≠ ij.2}
/-- Indices of all guard factors, including response gaps and incorrect pair orientations. -/
abbrev Index (n : ℕ) := Gap n ⊕ C109BranchPolynomial.WrongBranch n

variable [DecidableEq E]

/-- The singleton and pair gap expressions use the exact full-network readings. -/
def gap (p : Layout (n := n) src dst) : Gap n → RationalExpression (E × Bool)
  | .inl i => CXS6106n.ControlledReadingPolynomials.singletonDifferenceExpression src dst (p.edge i)
  | .inr ij => CXS6106n.ControlledReadingPolynomials.pairDifferenceExpression src dst
      (p.edge ij.val.1) (p.edge ij.val.2)

/-- Cleared gap factor or wrong-orientation guard polynomial for the chosen index. -/
def factor (p : Layout (n := n) src dst) : Index n → Polynomial (E × Bool)
  | .inl g => (gap p g).clearedFactor
  | .inr q => C109BranchPolynomial.factor p q

omit [Fintype E] in
theorem lift_single (s : Control n ↪ E) (i : Control n) (d : ℝ) :
    lift s (singletonIncrement i d) = singletonIncrement (s i) d := by
  funext e
  by_cases he : e ∈ Set.range s
  · obtain ⟨j,rfl⟩ := he
    simp [lift_apply,singletonIncrement,s.injective.eq_iff]
  · have hi : e ≠ s i := fun h ↦ he ⟨i,h.symm⟩
    simp [lift_off s _ he,singletonIncrement,hi]

omit [Fintype E] in
theorem lift_pair (s : Control n ↪ E) (i j : Control n) (d : ℝ) :
    lift s (pairIncrement i j d) = pairIncrement (s i) (s j) d := by
  funext e
  by_cases he : e ∈ Set.range s
  · obtain ⟨k,rfl⟩ := he
    simp [lift_apply,pairIncrement,s.injective.eq_iff]
  · have hi : e ≠ s i := fun h ↦ he ⟨i,h.symm⟩
    have hj : e ≠ s j := fun h ↦ he ⟨j,h.symm⟩
    simp [lift_off s _ he,pairIncrement,hi,hj]

private theorem nonflat_of_factors (x : Model n N E)
    (hf : ∀ g, MvPolynomial.eval (rateAssignment x.f x.r) ((gap x.layout g).clearedFactor) ≠ 0) :
    NonflatTable (· ≠ ·) (table (A x) (B x)) := by
  have hx (d : ℝ) (h : d = 1 ∨ d = 2) :
      (∀ i k : Control n, 0 < 1 + singletonIncrement i d k) ∧
      (∀ i j k : Control n, 0 < 1 + pairIncrement i j d k) := by
    rcases h with rfl | rfl <;> constructor <;> intros <;>
      simp only [singletonIncrement, pairIncrement] <;> split_ifs <;> norm_num
  have hx1 := hx 1 (Or.inl rfl)
  have hx2 := hx 2 (Or.inr rfl)
  have hbase : observe x 0 ≠ 0 := by
    have hl : lift x.layout.edge (0 : Control n → ℝ) = 0 := by
      funext e
      by_cases he : e ∈ Set.range x.layout.edge
      · obtain ⟨j,rfl⟩ := he
        exact lift_apply x.layout.edge 0 j
      · exact lift_off x.layout.edge 0 he
    unfold observe
    rw [hl, CXS6106n.ConnectedEdgeResponse.baseline_reading]
    exact ne_of_gt (mul_pos x.hg
      (CXS6106n.ConnectedEdgeResponse.physical_prerequisites _ _ _ _ x.hf x.hr x.connected).2.2.2)
  constructor
  · intro i h
    have hg := ((RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mp (hf (.inl i))).2
    have hs := (CXS6106n.Connected43GuardExpressions.singletonDifference_spec_connected
      x.src x.dst x.f x.r x.hf x.hr x.connected (x.layout.edge i) x.gain).2
    have hd : observe x (singletonIncrement i 1) = observe x (singletonIncrement i 2) := by
      change response (A x) (B x) (singletonIncrement i 1) =
        response (A x) (B x) (singletonIncrement i 2) at h
      rw [← observe_response x _ (hx1.1 i), ← observe_response x _ (hx2.1 i)] at h
      exact (div_left_inj₀ hbase).mp h
    unfold observe at hd
    rw [lift_single,lift_single] at hd
    rw [hd,sub_self] at hs
    exact (mul_ne_zero (ne_of_gt x.hg) hg) hs.symm
  · intro i k hik h
    have hg := ((RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mp
      (hf (.inr ⟨(i,k),hik⟩))).2
    have hs := (CXS6106n.Connected43GuardExpressions.pairDifference_spec_connected
      x.src x.dst x.f x.r x.hf x.hr x.connected (x.layout.edge i) (x.layout.edge k) x.gain).2
    have hd : observe x (pairIncrement i k 1) = observe x (pairIncrement i k 2) := by
      change response (A x) (B x) (pairIncrement i k 1) =
        response (A x) (B x) (pairIncrement i k 2) at h
      rw [← observe_response x _ (hx1.2 i k), ← observe_response x _ (hx2.2 i k)] at h
      exact (div_left_inj₀ hbase).mp h
    unfold observe at hd
    rw [lift_pair,lift_pair] at hd
    rw [hd,sub_self] at hs
    exact (mul_ne_zero (ne_of_gt x.hg) hg) hs.symm

variable {N' : ℕ} {E' : Type*} [Fintype E']

/-- The exact all-length physical result from nonvanishing of the
specified finite guard family on the reference instance. -/
theorem identification_on_polynomial_chart (x : Model n N E) (y : Model n N' E')
    (hf : ∀ g, MvPolynomial.eval (rateAssignment x.f x.r) (factor x.layout g) ≠ 0)
    (hobs : Agreement x y) :
    (∀ d, (∀ i, 0 < 1 + d i) → observe x d = observe y d) ∧
      Real.log (affinityRatio x) = Real.log (affinityRatio y) := by
  have hn := nonflat_of_factors x (fun g ↦ hf (.inl g))
  have hv := determinant_table_valid (· ≠ ·) (fun _ _ hne ↦ hne) (A x) (B x) (denominators x)
  have hg := signal_ne_of_nonflat _ _ _ _ _ (physical_pair x) hv hn
  exact guarded_identification x y hobs hn
    (C109BranchPolynomial.factor_chart x hg (fun q ↦ hf (.inr q)))

end

end C109GenericChart

end
