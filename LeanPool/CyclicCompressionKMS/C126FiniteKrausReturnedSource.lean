/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ContinuousCovariantStinespring
public import LeanPool.CyclicCompressionKMS.C126ActualRecurrentPhysicalAssembly

/-!
# C126 DRE1: an actual returned source from finite covariant Kraus data

The given Kraus channel acts on C×S and outputs C×T. Its fixed canonical
sqrt-Choi dilation has output (C×T)×E, E=(C×T)×(C×S). Only the output
associator is applied to obtain V : C×S → C×(T×E).

Completeness supplies V-isometry. The ORIGINAL channel's catalyst return
supplies exact return of V, by proved finite partial-trace identities. The
retained T marginal is also the original channel's marginal. Ordinary
continuous representations and genuine ALL-input covariance supply the
actual all-g intertwiner with the explicit ordinary continuous environment.

No common Lie generators, logarithm coverage, or residual invariance is
asserted by this constructor.
-/

@[expose] public section

noncomputable section
namespace C126FiniteKrausReturnedSource

open C126TypedCyclicPhysicalRealization C126HaarOrbitDataDraft
open C126FiniteCovariantStinespring C126ContinuousCovariantStinespring
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {G C S T E I : Type} [Group G] [TopologicalSpace G]
  [Fintype C] [Fintype S] [Fintype T] [Fintype E] [Fintype I]
  [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E]

/-- Literal finite output association; no channel or state is changed. -/
def associateOutput (D : Rect ((C × T) × E) (C × S)) :
    Rect (C × (T × E)) (C × S) :=
  fun x i => D ((x.1, x.2.1), x.2.2) i

omit [Fintype S] [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E] in
/-- Reassociation preserves the full Gram matrix. -/
theorem associateOutput_gram (D : Rect ((C × T) × E) (C × S)) :
    (associateOutput D)ᴴ * associateOutput D = Dᴴ * D := by
  ext i j
  simp only [associateOutput, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

omit [Fintype S] [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E] in
/-- Product action and literal output association agree entry by entry. -/
theorem associateOutput_tensor_mul (UC : Rect C C) (UT : Rect T T)
    (UE : Rect E E) (D : Rect ((C × T) × E) (C × S)) :
    (UC ⊗ₖ (UT ⊗ₖ UE)) * associateOutput D =
      associateOutput (((UC ⊗ₖ UT) ⊗ₖ UE) * D) := by
  ext x i
  rcases x with ⟨c,t,e⟩
  simp only [associateOutput, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, mul_assoc]

omit [Fintype T] [Fintype E] [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E] in
/-- The actual joint state has merely had its output coordinates associated. -/
theorem associateOutput_joint_entry (D : Rect ((C × T) × E) (C × S))
    (rho : Rect S S) (x : Rect C C) (c d : C) (t u : T) (e f : E) :
    C126ResidualSourceCovariance.jointOutput rho (associateOutput D) x
        (c,(t,e)) (d,(u,f)) =
      (D * (x ⊗ₖ rho) * Dᴴ) ((c,t),e) ((d,u),f) := by
  rfl

omit [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E] in
/-- Tracing T×E after reassociation equals first tracing E, then T. -/
theorem associateOutput_catalyst (D : Rect ((C × T) × E) (C × S))
    (rho : Rect S S) (x : Rect C C) :
    C126ResidualSourceCovariance.catalystOutput rho (associateOutput D) x =
      C126ResidualSourceCovariance.traceRight
        (C126FiniteCovariantStinespring.traceRight (D * (x ⊗ₖ rho) * Dᴴ)) := by
  ext c d
  simp only [C126ResidualSourceCovariance.catalystOutput,
    C126ResidualSourceCovariance.traceRight,
    C126FiniteCovariantStinespring.traceRight, Matrix.of_apply,
    Fintype.sum_prod_type, associateOutput_joint_entry]

omit [Fintype T] [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E] in
/-- The retained physical target marginal is unchanged, with the two finite
traces commuted explicitly. -/
theorem associateOutput_retained_target (D : Rect ((C × T) × E) (C × S))
    (rho : Rect S S) (x : Rect C C) :
    C126ResidualSourceCovariance.traceRight
        (C126ResidualSourceCovariance.targetOutput rho (associateOutput D) x) =
      C126ResidualSourceCovariance.traceLeft
        (C126FiniteCovariantStinespring.traceRight (D * (x ⊗ₖ rho) * Dᴴ)) := by
  ext t u
  simp only [C126ResidualSourceCovariance.targetOutput,
    C126ResidualSourceCovariance.traceRight, C126ResidualSourceCovariance.traceLeft,
    C126FiniteCovariantStinespring.traceRight, Matrix.of_apply,
    associateOutput_joint_entry]
  exact Finset.sum_comm

/-- The SAME canonical sqrt-Choi dilation with output factors associated. -/
def physicalDilation (K : I → Rect (C × T) (C × S)) :
    Rect (C × (T × ((C × T) × (C × S)))) (C × S) :=
  associateOutput (canonicalDilation K)

theorem physicalDilation_entry (K : I → Rect (C × T) (C × S))
    (c : C) (t : T) (e : (C × T) × (C × S)) (i : C × S) :
    physicalDilation K (c,(t,e)) i = canonicalDilation K ((c,t),e) i := rfl

theorem physicalDilation_isometry (K : I → Rect (C × T) (C × S))
    (hK : Complete K) :
    (physicalDilation K)ᴴ * physicalDilation K = 1 := by
  rw [physicalDilation, associateOutput_gram, canonicalDilation_isometry K hK]

/-- The actual catalyst map equals the ORIGINAL channel's catalyst marginal
for every complex catalyst input and every complex source matrix. -/
theorem physicalDilation_catalyst (K : I → Rect (C × T) (C × S))
    (rho : Rect S S) (x : Rect C C) :
    C126ResidualSourceCovariance.catalystOutput rho (physicalDilation K) x =
      C126ResidualSourceCovariance.traceRight (applyKraus K (x ⊗ₖ rho)) := by
  rw [physicalDilation, associateOutput_catalyst, canonicalDilation_realizes]

/-- Its actual retained T output equals the ORIGINAL channel's physical T
marginal on every product matrix, not a postulated desired target state. -/
theorem physicalDilation_retained_target (K : I → Rect (C × T) (C × S))
    (rho : Rect S S) (x : Rect C C) :
    C126ResidualSourceCovariance.traceRight
        (C126ResidualSourceCovariance.targetOutput rho (physicalDilation K) x) =
      C126ResidualSourceCovariance.traceLeft (applyKraus K (x ⊗ₖ rho)) := by
  rw [physicalDilation, associateOutput_retained_target, canonicalDilation_realizes]

/-- Physical returned-source data from the original complete channel and its
actual exact-return premise. No dilation-return premise occurs. -/
def returnedSource (K : I → Rect (C × T) (C × S)) (hK : Complete K)
    (rho : Rect S S) (hrho_psd : rho.PosSemidef) (hrho_trace : Matrix.trace rho = 1)
    (tau : Rect C C) (htau_psd : tau.PosSemidef) (htau_trace : Matrix.trace tau = 1)
    (hreturn : C126ResidualSourceCovariance.traceRight
      (applyKraus K (tau ⊗ₖ rho)) = tau) :
    C126ActualRecurrentPhysicalAssembly.ReturnedSource
      (C := C) (A := S) (B := T × ((C × T) × (C × S))) where
  eta := rho
  source_psd := hrho_psd
  source_trace_one := hrho_trace
  V := physicalDilation K
  dilation_isometry := physicalDilation_isometry K hK
  tau0 := tau
  returned_psd := htau_psd
  returned_trace_one := htau_trace
  exact_return := (physicalDilation_catalyst K rho tau).trans hreturn

/-- Tensor product of the given ordinary continuous unitary representations. -/
def tensorRep (U : Rep G C) (V : Rep G S) : Rep G (C × S) where
  matrix g := U.matrix g ⊗ₖ V.matrix g
  one := by rw [U.one, V.one, Matrix.one_kronecker_one]
  mul g k := by rw [U.mul, V.mul, Matrix.mul_kronecker_mul]
  unitary g := by
    have hl : (U.matrix g ⊗ₖ V.matrix g)ᴴ * (U.matrix g ⊗ₖ V.matrix g) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (U.unitary g).1, (V.unitary g).1, Matrix.one_kronecker_one]
    exact ⟨hl, mul_eq_one_comm.mp hl⟩
  continuous := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    change Continuous (fun g => U.matrix g x.1 y.1 * V.matrix g x.2 y.2)
    exact ((continuous_apply y.1).comp ((continuous_apply x.1).comp U.continuous)).mul
      ((continuous_apply y.2).comp ((continuous_apply x.2).comp V.continuous))

/-- Explicit ordinary continuous environment: conjugate(C×T) tensor (C×S). -/
def physicalEnvironment (UC : Rep G C) (US : Rep G S) (UT : Rep G T) :
    Rep G ((C × T) × (C × S)) :=
  environmentRep (tensorRep UC US) (tensorRep UC UT)

theorem physicalEnvironment_matrix (UC : Rep G C) (US : Rep G S) (UT : Rep G T)
    (g : G) :
    (physicalEnvironment UC US UT).matrix g =
      (UC.matrix g ⊗ₖ UT.matrix g).map star ⊗ₖ
        (UC.matrix g ⊗ₖ US.matrix g) := rfl

/-- The reindexed fixed dilation has the actual all-g physical intertwiner. -/
theorem physicalDilation_intertwines (K : I → Rect (C × T) (C × S))
    (UC : Rep G C) (US : Rep G S) (UT : Rep G T)
    (hcov : ∀ g (X : Rect (C × S) (C × S)),
      applyKraus K ((UC.matrix g ⊗ₖ US.matrix g) * X *
          (UC.matrix g ⊗ₖ US.matrix g)ᴴ) =
        (UC.matrix g ⊗ₖ UT.matrix g) * applyKraus K X *
          (UC.matrix g ⊗ₖ UT.matrix g)ᴴ) (g : G) :
    (UC.matrix g ⊗ₖ (UT.matrix g ⊗ₖ (physicalEnvironment UC US UT).matrix g)) *
        physicalDilation K =
      physicalDilation K * (UC.matrix g ⊗ₖ US.matrix g) := by
  rw [physicalDilation, associateOutput_tensor_mul]
  have h := canonicalDilation_group_intertwines K
    (tensorRep UC US) (tensorRep UC UT) hcov g
  change ((UC.matrix g ⊗ₖ UT.matrix g) ⊗ₖ
      (physicalEnvironment UC US UT).matrix g) * canonicalDilation K =
    canonicalDilation K * (UC.matrix g ⊗ₖ US.matrix g) at h
  rw [h]
  rfl

/-- Joined finite operational constructor. All original physical data remain
literal, and every new dilation, marginal, and group interface is derived. -/
theorem finite_continuous_catalytic_constructor
    (K : I → Rect (C × T) (C × S)) (hK : Complete K)
    (rho : Rect S S) (hrho_psd : rho.PosSemidef) (hrho_trace : Matrix.trace rho = 1)
    (tau : Rect C C) (htau_psd : tau.PosSemidef) (htau_trace : Matrix.trace tau = 1)
    (hreturn : C126ResidualSourceCovariance.traceRight
      (applyKraus K (tau ⊗ₖ rho)) = tau)
    (UC : Rep G C) (US : Rep G S) (UT : Rep G T)
    (hcov : ∀ g (X : Rect (C × S) (C × S)),
      applyKraus K ((UC.matrix g ⊗ₖ US.matrix g) * X *
          (UC.matrix g ⊗ₖ US.matrix g)ᴴ) =
        (UC.matrix g ⊗ₖ UT.matrix g) * applyKraus K X *
          (UC.matrix g ⊗ₖ UT.matrix g)ᴴ) :
    ∃ d : C126ActualRecurrentPhysicalAssembly.ReturnedSource
        (C := C) (A := S) (B := T × ((C × T) × (C × S))),
      d.eta = rho ∧ d.tau0 = tau ∧ d.V = physicalDilation K ∧
      C126ResidualSourceCovariance.traceRight
          (C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0) =
        C126ResidualSourceCovariance.traceLeft (applyKraus K (tau ⊗ₖ rho)) ∧
      ∀ g, (UC.matrix g ⊗ₖ
          (UT.matrix g ⊗ₖ (physicalEnvironment UC US UT).matrix g)) * d.V =
        d.V * (UC.matrix g ⊗ₖ US.matrix g) := by
  refine ⟨returnedSource K hK rho hrho_psd hrho_trace tau htau_psd htau_trace hreturn,
    rfl, rfl, rfl, physicalDilation_retained_target K rho tau, ?_⟩
  exact physicalDilation_intertwines K UC US UT hcov

end C126FiniteKrausReturnedSource
