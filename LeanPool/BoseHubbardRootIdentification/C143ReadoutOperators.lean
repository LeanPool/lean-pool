/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143HilbertLadderEstimates
public import LeanPool.BoseHubbardRootIdentification.C143ActualFiniteFockCutoffDraft
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Module

/-!
# The literal bounded root readout on occupation Hilbert space

The cutoff acts on the incoming root occupation in (a_B=aR_B).
It puts no restriction on the other modes and is independent of the
dynamical total-number cutoff.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

noncomputable section

namespace AbPhLean.C143Readout

open C143UncappedLadderCore C143OccupationHilbert
open C143ActualFiniteFock C143ActualFiniteFockCutoff

universe u
variable {V : Type u}

/-- The printed annihilator with its incoming root cutoff, on finite support. -/
def aBcore (B : ℕ) : Core V →ₗ[ℂ] Core V :=
  (annihilationLinear none).comp (diagLinear (fun n => if n none ≤ B then 1 else 0))

/-- In the coefficient at (n), the cutoff is tested at (n+e_r). -/
theorem aBcore_apply (B : ℕ) (ψ : Core V) (n : Occupation V) :
    aBcore B ψ n = if n none + 1 ≤ B then
      (Real.sqrt (n none + 1 : ℝ) : ℂ) * ψ (n + Finsupp.single none 1) else 0 := by
  change annihilation none (diag (fun m => if m none ≤ B then 1 else 0) ψ) n = _
  rw [annihilation_apply, diag_apply]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  by_cases h : n none + 1 ≤ B <;> simp [h]

/-- A square-norm bound controlled by the incoming occupations that survive. -/
theorem aBcore_sqNorm_bound (B C : ℕ) (ψ : Core V)
    (hC : ∀ n ∈ ψ.support, n none ≤ B → n none ≤ C) :
    sqNorm (aBcore B ψ) ≤ (C : ℝ) * sqNorm ψ := by
  change sqNorm (annihilation none (diag (fun n => if n none ≤ B then 1 else 0) ψ)) ≤ _
  rw [sqNorm_annihilation, qform_diag]
  simp only [sqNorm, qform, Finsupp.sum, Finset.mul_sum, one_mul]
  apply Finset.sum_le_sum
  intro n hn
  by_cases h : n none ≤ B
  · simpa [h] using mul_le_mul_of_nonneg_right
      (show (n none : ℝ) ≤ (C : ℝ) by exact_mod_cast hC n hn h)
      (Complex.normSq_nonneg (ψ n))
  · simp [h, mul_nonneg (Nat.cast_nonneg C) (Complex.normSq_nonneg (ψ n))]

/-- The same bound in the occupation Hilbert norm. -/
theorem aBcore_embed_norm_bound (B C : ℕ) (ψ : Core V)
    (hC : ∀ n ∈ ψ.support, n none ≤ B → n none ≤ C) :
    ‖embedCore (aBcore B ψ)‖ ≤ Real.sqrt C * ‖embedCore ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg C), norm_embedCore_sq, norm_embedCore_sq]
  exact aBcore_sqNorm_bound B C ψ hC

/-- The bounded extension on the literal, completed occupation Hilbert space. -/
def aB (B : ℕ) : Hilbert V →L[ℂ] Hilbert V :=
  (embedCore.comp (aBcore B)).extendOfNorm embedCore

theorem aB_embedCore (B : ℕ) (ψ : Core V) :
    aB B (embedCore ψ) = embedCore (aBcore B ψ) :=
  LinearMap.extendOfNorm_eq denseRange_embedCore
    ⟨Real.sqrt B, fun ψ => aBcore_embed_norm_bound B B ψ (fun _ _ h => h)⟩ ψ

theorem aB_norm (B : ℕ) : ‖aB (V := V) B‖ ≤ Real.sqrt B :=
  (aB B).opNorm_le_bound (Real.sqrt_nonneg _) fun x =>
    LinearMap.norm_extendOfNorm_apply_le denseRange_embedCore (Real.sqrt B)
      (fun ψ => aBcore_embed_norm_bound B B ψ (fun _ _ h => h)) x

/-- The incoming-cutoff coefficient identity holds on the whole Hilbert space. -/
theorem aB_apply (B : ℕ) (ψ : Hilbert V) (n : Occupation V) :
    aB B ψ n = if n none + 1 ≤ B then
      (Real.sqrt (n none + 1 : ℝ) : ℂ) * ψ (n + Finsupp.single none 1) else 0 := by
  refine denseRange_embedCore.induction ?_ ?_ ψ
  · rintro _ ⟨φ, rfl⟩
    simpa only [aB_embedCore, embedCore_apply] using aBcore_apply B φ n
  · by_cases h : n none + 1 ≤ B
    · simp only [ite_eq_left h]
      exact isClosed_eq
        ((lp.lipschitzWith_one_eval 2 n).continuous.comp (aB B).continuous)
        ((lp.lipschitzWith_one_eval 2 _).continuous.const_mul _)
    · simp only [ite_eq_right h]
      exact isClosed_eq
        ((lp.lipschitzWith_one_eval 2 n).continuous.comp (aB B).continuous)
        continuous_const

/-- Both bounded quadratures use the same printed scale. -/
def scale (B : ℕ) : ℂ := ((2 : ℂ) * (Real.sqrt (B : ℝ) : ℂ))⁻¹

theorem norm_scale (B : ℕ) : ‖scale B‖ = (2 * Real.sqrt (B : ℝ))⁻¹ := by
  simp [scale]

/-- The phase-zero quadrature in (B12). -/
def qB (B : ℕ) : Hilbert V →L[ℂ] Hilbert V := scale B • (aB B + (aB B).adjoint)

/-- The phase-shifted quadrature in (B12), with the printed sign. -/
def pB (B : ℕ) : Hilbert V →L[ℂ] Hilbert V :=
  (Complex.I * scale B) • ((aB B).adjoint - aB B)

theorem norm_phase_scale (B : ℕ) : ‖Complex.I * scale B‖ = ‖scale B‖ := by
  rw [norm_mul, Complex.norm_I, one_mul]

/-- Both full readouts are contractions for the printed (Bge 1). -/
theorem quadrature_norm_le (B : ℕ) (hB : 0 < B) :
    ‖qB (V := V) B‖ ≤ 1 ∧ ‖pB (V := V) B‖ ≤ 1 := by
  have hpos : 0 < 2 * Real.sqrt (B : ℝ) := by positivity
  have hscale : ‖scale B‖ * (Real.sqrt (B : ℝ) + Real.sqrt (B : ℝ)) = 1 := by
    rw [norm_scale, ← two_mul, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hann := aB_norm (V := V) B
  have hadj : ‖(aB (V := V) B).adjoint‖ ≤ Real.sqrt (B : ℝ) := by
    exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _).le.trans hann
  constructor
  · rw [qB, norm_smul, ← hscale]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hann hadj)) (norm_nonneg _)
  · rw [pB, norm_smul, norm_phase_scale, ← hscale]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hadj hann)) (norm_nonneg _)

/-- The two quadrature means recover the printed truncated lowering operator. -/
theorem aB_eq_quadratures (B : ℕ) (hB : 0 < B) :
    (Real.sqrt (B : ℝ) : ℂ) • (qB (V := V) B + Complex.I • pB B) = aB B := by
  have hn : (Real.sqrt (B : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  have hc : (Real.sqrt (B : ℝ) : ℂ) * scale B = 2⁻¹ := by
    unfold scale
    field_simp
  rw [qB, pB, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    smul_add, smul_smul, smul_smul, mul_neg, hc]
  module

variable [Fintype V]

/-- A total-number matrix coefficient from the literal occupation Hilbert space. -/
def matrixOf (Q : ℕ) (A : Hilbert V →L[ℂ] Hilbert V) : Mat V Q :=
  fun m n => A (embedCore (Finsupp.single (occ n) 1)) (occ m)

/-- In each dynamical cap, the lowering readout is exactly the accepted matrix. -/
theorem matrixOf_aB (Q B : ℕ) :
    matrixOf Q (aB (V := V) B) = readoutAnn Q B := by
  classical
  ext m n
  unfold matrixOf
  rw [aB_embedCore, embedCore_apply, aBcore_apply]
  let k := occ m + Finsupp.single none 1
  change (if occ m none + 1 ≤ B then (Real.sqrt (occ m none + 1 : ℝ) : ℂ) *
    (Finsupp.single (occ n) 1 : Core V) k else 0) = _
  by_cases hn : occ n = k
  · have hs : (Finsupp.single (occ n) 1 : Core V) k = 1 := by
      rw [← hn, Finsupp.single_eq_same]
    have hp : occ n none = occ m none + 1 := by
      simpa [k, Finsupp.add_apply] using congrArg (fun m : Occupation V => m none) hn
    rw [hs, mul_one, readoutAnn, annMatrix, ite_eq_left hn, hp, Nat.cast_add, Nat.cast_one]
  · have hn' : occ n ≠ occ m + Finsupp.single none 1 := hn
    simp [readoutAnn, annMatrix, hn', Ne.symm hn]

/-- In the unchanged occupation basis, Hilbert adjoints give exactly
the conjugate transpose of the compressed matrix. -/
theorem matrixOf_adjoint (Q : ℕ) (A : Hilbert V →L[ℂ] Hilbert V) :
    matrixOf Q A.adjoint = (matrixOf Q A)ᴴ := by
  classical
  have hbase (n : Occupation V) (y : Hilbert V) :
      ⟪embedCore (Finsupp.single n 1), y⟫_ℂ = y n := by
    rw [lp.inner_eq_tsum, tsum_eq_single n]
    · simp
    · intro m hm
      rw [embedCore_apply, Finsupp.single_eq_of_ne hm, inner_zero_left]
  ext m n
  change (A.adjoint (embedCore (Finsupp.single (occ n) 1))) (occ m) =
    conj ((A (embedCore (Finsupp.single (occ m) 1))) (occ n))
  rw [← hbase (occ m), ← hbase (occ n), ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

/-- The two literal Hilbert readouts compress to the accepted paired matrices. -/
theorem matrixOf_quadratures (Q B : ℕ) :
    matrixOf Q (qB (V := V) B) = qMatrix Q B ∧
      matrixOf Q (pB (V := V) B) = pMatrix Q B := by
  constructor
  · calc
      _ = scale B • (matrixOf Q (aB B) + matrixOf Q (aB B).adjoint) := rfl
      _ = _ := by rw [matrixOf_adjoint, matrixOf_aB]; rfl
  · calc
      _ = (Complex.I * scale B) • (matrixOf Q (aB B).adjoint - matrixOf Q (aB B)) := rfl
      _ = _ := by rw [matrixOf_adjoint, matrixOf_aB]; rfl


end AbPhLean.C143Readout
