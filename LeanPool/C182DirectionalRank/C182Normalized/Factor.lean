/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.Marked
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Factor -/

@[expose] public section
noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace CStarAlgebra
namespace C182TriadOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "EndH" => H →L[ℂ] H

/-- Orthogonal tag projections in one common momentum Hilbert space. -/
structure MarkedBlocks where
  /-- Projection onto the Hilbert subspace carrying each tag. -/
  P : ι → EndH
  selfAdjoint : ∀ i, IsSelfAdjoint (P i)
  mul_eq : ∀ i j, P i * P j = if i = j then P i else 0
  sum_eq_one : (∑ i, P i) = 1

/-- Identity minus the joint covariance operator. -/
def jointDeficiency (K : EndH) : EndH := 1-K

namespace MarkedBlocks

variable (p : MarkedBlocks (ι := ι) (H := H))

/-- Sum of the compressions to individual tag subspaces, discarding off-diagonal blocks. -/
def tagDiagonal (K : EndH) : EndH := ∑ i, p.P i * K * p.P i

theorem tagDiagonal_mono : Monotone p.tagDiagonal := by
  intro A B hab
  unfold tagDiagonal
  apply Finset.sum_le_sum
  intro i _
  exact (p.selfAdjoint i).conjugate_le_conjugate hab

theorem tagDiagonal_one : p.tagDiagonal 1 = 1 := by
  unfold tagDiagonal
  simpa only [mul_one,p.mul_eq,eq_self,ite_true] using p.sum_eq_one

theorem tagDiagonal_algebraMap (q : ℝ) :
    p.tagDiagonal (algebraMap ℝ EndH q) = algebraMap ℝ EndH q := by
  unfold tagDiagonal
  calc
    _ = ∑ i, (algebraMap ℝ EndH q) * p.P i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← (Algebra.commutes q (p.P i)),mul_assoc,p.mul_eq,ite_eq_left rfl]
    _ = _ := by rw [← Finset.mul_sum,p.sum_eq_one,mul_one]

theorem tagDiagonal_sub (A B : EndH) :
    p.tagDiagonal (A-B) = p.tagDiagonal A-p.tagDiagonal B := by
  unfold tagDiagonal
  simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem tagDiagonal_left (i : ι) (K : EndH) :
    p.P i * p.tagDiagonal K = p.P i * K * p.P i := by
  simp only [tagDiagonal,Finset.mul_sum,← mul_assoc,p.mul_eq]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => ?_)]
  · simp
  · simp [Ne.symm h]

theorem tagDiagonal_right (i : ι) (K : EndH) :
    p.tagDiagonal K * p.P i = p.P i * K * p.P i := by
  simp only [tagDiagonal,Finset.sum_mul,mul_assoc,p.mul_eq]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => ?_)]
  · simp
  · simp [h]

theorem tagDiagonal_commute (i : ι) (K : EndH) : Commute (p.tagDiagonal K) (p.P i) :=
  (p.tagDiagonal_right i K).trans (p.tagDiagonal_left i K).symm

theorem tagDiagonal_block (i j : ι) (K : EndH) :
    p.P i * p.tagDiagonal K * p.P j = if i=j then p.P i * K * p.P i else 0 := by
  rw [p.tagDiagonal_left,mul_assoc,p.mul_eq]
  by_cases h : i=j <;> simp [h,mul_assoc]

/-- The tag-diagonal part of the joint deficiency operator. -/
def blockDeficiency (K : EndH) : EndH := p.tagDiagonal (jointDeficiency K)
/-- Inverse square root of the tag-diagonal deficiency via functional calculus. -/
def blockInverseRoot (K : EndH) : EndH := p.blockDeficiency K ^ (-(1/2) : ℝ)
/-- Joint deficiency conjugated by the inverse square root of its tag-diagonal part. -/
def normalizedGram (K : EndH) : EndH :=
  p.blockInverseRoot K * jointDeficiency K * p.blockInverseRoot K

theorem blockDeficiency_eq (K : EndH) : p.blockDeficiency K = 1-p.tagDiagonal K := by
  rw [blockDeficiency,jointDeficiency,p.tagDiagonal_sub,p.tagDiagonal_one]

theorem _root_.C182TriadOp.jointDeficiency_strict (K : EndH) (hK : 0 ≤ K) (hk : ‖K‖ < 1) :
    IsStrictlyPositive (jointDeficiency K) := by
  apply (isUnit_one_sub_of_norm_lt_one hk).isStrictlyPositive
  exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg K hK).mp hk.le)

theorem blockDeficiency_strict (K : EndH) (hK : 0 ≤ K) (hk : ‖K‖ < 1) :
    IsStrictlyPositive (p.blockDeficiency K) := by
  have hbound : K ≤ algebraMap ℝ EndH ‖K‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self K (IsSelfAdjoint.of_nonneg hK)
  have hdiag := p.tagDiagonal_mono hbound
  rw [p.tagDiagonal_algebraMap] at hdiag
  have hnon : 0 ≤ p.tagDiagonal K := by
    exact (show p.tagDiagonal 0 = 0 by simp [tagDiagonal]) ▸ p.tagDiagonal_mono hK
  rw [blockDeficiency_eq]
  apply (isUnit_one_sub_of_norm_lt_one
    (((CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg K) hnon).mpr hdiag).trans_lt
        hk)).isStrictlyPositive
  exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hnon).mp
    (((CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg K) hnon).mpr hdiag).trans hk.le))

theorem blockInverseRoot_commute (K : EndH) (i : ι) :
    Commute (p.blockInverseRoot K) (p.P i) := by
  unfold blockInverseRoot
  rw [CFC.rpow_def]
  exact (p.tagDiagonal_commute i (jointDeficiency K)).cfc_nnreal _

theorem root_mul_inverseRoot (K : EndH) (hD : IsStrictlyPositive (p.blockDeficiency K)) :
    CFC.sqrt (p.blockDeficiency K) * p.blockInverseRoot K = 1 := by
  rw [CFC.sqrt_eq_rpow,blockInverseRoot, ← CFC.rpow_add hD.isUnit,
    show (1/2:ℝ) + -(1/2) = 0 by ring,CFC.rpow_zero (p.blockDeficiency K) hD.nonneg]

theorem inverseRoot_mul_root (K : EndH) (hD : IsStrictlyPositive (p.blockDeficiency K)) :
    p.blockInverseRoot K * CFC.sqrt (p.blockDeficiency K) = 1 := by
  rw [CFC.sqrt_eq_rpow,blockInverseRoot, ← CFC.rpow_add hD.isUnit,
    show -(1/2:ℝ) + 1/2 = 0 by ring,CFC.rpow_zero (p.blockDeficiency K) hD.nonneg]

theorem inverseRoot_mul_diag_mul_inverseRoot (K : EndH)
    (hD : IsStrictlyPositive (p.blockDeficiency K)) :
    p.blockInverseRoot K * p.blockDeficiency K * p.blockInverseRoot K = 1 := by
  calc
    _ = (p.blockInverseRoot K * CFC.sqrt (p.blockDeficiency K)) *
      (CFC.sqrt (p.blockDeficiency K) * p.blockInverseRoot K) := by
      nth_rw 1 [← CFC.sqrt_mul_sqrt_self (p.blockDeficiency K) (ha := hD.nonneg)]
      noncomm_ring
    _ = _ := by rw [p.inverseRoot_mul_root K hD,p.root_mul_inverseRoot K hD,mul_one]

/-- Positive square root of the block-diagonal deficiency. -/
def blockRoot (K : EndH) : EndH := CFC.sqrt (p.blockDeficiency K)

theorem deficiency_factorization (K : EndH) (hD : IsStrictlyPositive (p.blockDeficiency K)) :
    p.blockRoot K * p.normalizedGram K * p.blockRoot K =
      jointDeficiency K := by
  unfold normalizedGram blockRoot
  calc
    _ = (CFC.sqrt (p.blockDeficiency K) * p.blockInverseRoot K) *
      jointDeficiency K * (p.blockInverseRoot K * CFC.sqrt (p.blockDeficiency K)) := by noncomm_ring
    _ = _ := by rw [p.root_mul_inverseRoot K hD,p.inverseRoot_mul_root K hD,mul_one,one_mul]

theorem normalizedGram_strict (K : EndH) (hK : 0 ≤ K) (hn : ‖K‖ < 1) :
    IsStrictlyPositive (p.normalizedGram K) := by
  have hD := p.blockDeficiency_strict K hK hn
  have u : IsUnit (p.blockInverseRoot K) :=
    isUnit_iff_exists.mpr ⟨CFC.sqrt (p.blockDeficiency K),
      p.inverseRoot_mul_root K hD,p.root_mul_inverseRoot K hD⟩
  exact IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint _ _ u
    (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg) (jointDeficiency_strict K hK hn)

theorem normalizedGram_minus_one (K : EndH) (hD : IsStrictlyPositive (p.blockDeficiency K)) :
    p.normalizedGram K - 1 =
      p.blockInverseRoot K * (p.tagDiagonal K-K) * p.blockInverseRoot K := by
  nth_rw 1 [← p.inverseRoot_mul_diag_mul_inverseRoot K hD]
  rw [normalizedGram,p.blockDeficiency_eq,jointDeficiency]
  noncomm_ring

theorem normalizedGram_block (K : EndH) (hD : IsStrictlyPositive (p.blockDeficiency K))
    (i j : ι) :
    p.P i * (p.normalizedGram K-1) * p.P j =
      if i=j then 0 else -(p.blockInverseRoot K * (p.P i * K * p.P j) * p.blockInverseRoot K) := by
  rw [p.normalizedGram_minus_one K hD]
  calc
    _ = p.blockInverseRoot K *
      (p.P i * p.tagDiagonal K * p.P j - p.P i * K * p.P j) * p.blockInverseRoot K := by
      let L := p.blockInverseRoot K
      let T := p.tagDiagonal K - K
      calc
        _ = (p.P i * L) * T * (L * p.P j) := by unfold L T; noncomm_ring
        _ = (L * p.P i) * T * (p.P j * L) := by
          rw [(p.blockInverseRoot_commute K i).symm.eq,(p.blockInverseRoot_commute K j).eq]
        _ = _ := by unfold L T; noncomm_ring
    _ = _ := by
      rw [p.tagDiagonal_block]
      by_cases h:i=j
      · subst j; simp
      · simp [h]

end MarkedBlocks
end C182TriadOp
