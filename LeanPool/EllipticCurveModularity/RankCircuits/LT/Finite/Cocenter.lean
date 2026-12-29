/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Terraces
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Reed
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Natural
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Within

/-! # Cocenter identities at good primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

variable {M : Type*} [AddCommGroup M]

theorem reel (good : Good K p) (τ : Amp (GL2 (Ade K)) →+ M)
    (cyce : ∀ x, τ (v.eK * x) = τ (x * v.eK))
    (cycu : ∀ x, τ (v.U * x) = τ (x * v.U))
    (k n : ℕ) :
    τ (v.CI k n) = τ (v.CS k n) :=
  cocenter_reed τ _ _ _ _ _ _ _ _ _ _
    v.rootQ_ne_zero v.rootQ_sq v.Z_commute
    v.eK_mul_self v.eK_mul_eI v.eI_mul_eK v.eI_mul_self
    (v.eI_gate good) v.gate_sq_global v.weft_gate_global
    (v.eK_mul_point v.weft_mem) rfl rfl (v.iw_cosets good)
    cyce cycu k n

theorem cocenter (good : Good K p) (τ : Amp (GL2 (Ade K)) →ₗ[ℂ] ℂ)
    (σ : K →+* K) (stable : v.under σ = v)
    (cyc : ∀ A B, A.Local {v.place} → A * v.eI = A → v.eI * A = A →
      A.push (Ade.mapG σ) = A → τ (A * B) = τ (B * A))
    (k n : ℕ) :
    τ (v.CI k n) = τ (v.CS k n) :=
  v.reel good τ.toAddMonoidHom
    (fun x => cyc _ x v.eK_local v.eK_mul_eI v.eI_mul_eK (eK_auto σ stable))
    (fun x => cyc _ x v.U_local v.U_mul_eI v.eI_mul_U (U_auto σ stable)) k n

end Spot

end OAI.NumberTheory.RankCircuits.LT
