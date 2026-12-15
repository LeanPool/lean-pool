/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WignerRays
meta import LeanPoolLinters.Challenge

/-! # Wigner's theorem for finite-dimensional complex rays -/

challenge_pair

open Projectivization
open scoped LinearAlgebra.Projectivization

public theorem problem_wigner :
    ∀ {N : ℕ} {f : ℙ ℂ (EuclideanSpace ℂ (Fin N)) → ℙ ℂ (EuclideanSpace ℂ (Fin N))},
      TransProbPreserving f →
      (∃ e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
        ∀ p, f p = projMap e p) ∨
      (∃ e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
        ∀ p, f p = projMap e (conjProj p)) :=
  Projectivization.wigner

public theorem problem_wigner_unitaryGroup :
    ∀ {N : ℕ} {f : ℙ ℂ (EuclideanSpace ℂ (Fin N)) → ℙ ℂ (EuclideanSpace ℂ (Fin N))},
      TransProbPreserving f →
      (∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ p, f p = U • p) ∨
      (∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ p, f p = U • conjProj p) :=
  Projectivization.wigner_unitaryGroup
