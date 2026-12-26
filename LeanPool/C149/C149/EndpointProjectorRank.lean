/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ActualPlaneRankTransport
public import LeanPool.C149.C149.LocalProjectionUniqueness

/-! Rank saturation for commuting orthogonal projectors in C149/C003-B DRE43. -/

@[expose] public section


noncomputable section
open Matrix

namespace C149.EndpointProjectorRank
open C149.HelperPlaneWhitening C149.ActualPlaneRangeRank
open C149.DRE43LocalProjectionUniqueness

variable {k : Type*} [Fintype k]

omit [Fintype k] in
theorem eq_zero_of_rank_zero [Finite k] (A : Matrix k k ℂ) (h : A.rank = 0) : A = 0 := by
  classical
  let _ := Fintype.ofFinite k
  have hr : matRange A = ⊥ := Submodule.finrank_eq_zero.mp (by
    simpa only [← rank_eq_finrank_matRange A] using h)
  have hlin : A.toEuclideanLin = 0 := LinearMap.range_eq_bot.mp hr
  exact Matrix.toEuclideanLin.injective (by simpa using hlin)

theorem mul_idempotent (E Q : Matrix k k ℂ)
    (hE : E * E = E) (hQ : Q * Q = Q) (hc : E * Q = Q * E) :
    (E * Q) * (E * Q) = E * Q := by
  calc
    (E * Q) * (E * Q) = E * (Q * E) * Q := by simp only [Matrix.mul_assoc]
    _ = E * (E * Q) * Q := by rw [← hc]
    _ = (E * E) * (Q * Q) := by simp only [Matrix.mul_assoc]
    _ = E * Q := by rw [hE, hQ]

theorem mul_hermitian (E Q : Matrix k k ℂ)
    (hE : E.IsHermitian) (hQ : Q.IsHermitian) (hc : E * Q = Q * E) :
    (E * Q).IsHermitian := by
  change (E * Q)ᴴ = E * Q
  simpa only [Matrix.conjTranspose_mul, hE.eq, hQ.eq] using hc.symm

theorem eq_of_rank_eq (E Q : Matrix k k ℂ)
    (hEh : E.IsHermitian) (hQh : Q.IsHermitian)
    (hE : E * E = E) (hQ : Q * Q = Q) (hc : E * Q = Q * E)
    (hr : (E * Q).rank = E.rank) : E * Q = E := by
  classical
  have heq : matRange (E * Q) = matRange E :=
    Submodule.eq_of_le_of_finrank_eq (range_mul_le E Q) (by
      rw [← rank_eq_finrank_matRange (E * Q), ← rank_eq_finrank_matRange E]
      exact hr)
  exact orthogonal_projector_eq_of_range (E * Q) E
    (mul_hermitian E Q hEh hQh hc) hEh
    (mul_idempotent E Q hE hQ hc) hE heq

end C149.EndpointProjectorRank
