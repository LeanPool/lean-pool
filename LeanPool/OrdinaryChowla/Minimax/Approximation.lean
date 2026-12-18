/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost-preserving prime approximation

We use the full band Q for the exceptional fractions and the actual
support P for the block and the reciprocal probability law.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N m : ℕ} {P Q : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ ε δ D K : ℝ}

theorem mixture_smul (w : P → ℝ) (v : ∀ _ : P, Block N) (t : ℝ) :
    mixture w (fun p => t • v p) = t • mixture w v := by
  funext n
  simp only [mixture, Pi.smul_apply, Complex.real_smul, mul_cav]

theorem lower_cost (hK : 0 < K) (hv : LocalRows W P N K v) :
    LocalRows W P N 1 (fun p => K⁻¹ • v p) := by
  intro p b
  obtain ⟨x, hx, h⟩ := hv p b
  have hc := hx.scale K⁻¹
  rw [inv_mul_cancel₀ hK.ne'] at hc
  exact ⟨_, hc, fun i hi => by simp only [Pi.smul_apply, h i hi]⟩

/-- General scaling step for the unscaled conclusion of the comparison theorem. -/
theorem scale (hK : 0 < K) (hv : LocalRows W P N K v)
    (h : ∀ y : ∀ _ : P, Block N, LocalRows W P N 1 y →
      ∃ a ∈ W.hull, energy (front N a - mixture w y) ≤ η ^ 2) :
    ∃ c : Word, W.Scaled K c ∧ energy (front N c - mixture w v) ≤ (K * η) ^ 2 := by
  obtain ⟨a, ha, he⟩ := h _ (lower_cost hK hv)
  refine ⟨K • a, ⟨a, ha, rfl⟩, ?_⟩
  rw [mixture_smul] at he
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg K)
  rw [← energy_smul, smul_sub, smul_inv_smul₀ hK.ne', ← mul_pow] at hh
  exact hh

/-- Prime weight proportional to the reciprocal of the prime. -/
def reciprocal (P : Finset ℕ) (p : P) : ℝ := Band.weight P p.val

theorem reciprocal_sum (hprime : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    ∑ p, reciprocal P p = 1 :=
  (sum_coe_sort P (Band.weight P)).trans (Band.sum_weight hprime hP)

/-- Part D in the exact normalization required by a single raising step. -/
theorem approximation (hP : P.Nonempty) (hsub : P ⊆ Q)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hcap : ∀ p, (Q.card : ℝ) * reciprocal P p ≤ D) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hm : 4 ≤ (m : ℝ) * τ ^ 2) (hε : 0 ≤ ε)
    (hsmall : ε + 2 * D * δ < τ / 2) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N (reciprocal P) T η τ) (hlift : LiftPairing W Q N T m ε δ) :
    Approximation W P N η := by
  intro K hK v hv
  obtain ⟨p, hp⟩ := hP
  have hN := (hprime _ hp).pos.trans_le (hpN _ hp)
  exact scale (w := reciprocal P) hK hv (fun _ hy =>
    weighted hN ⟨p, hsub hp⟩ hsub (fun q hq => (hprime q hq).pos) hpN hr
      (fun p => Band.weight_nonneg _ _) (reciprocal_sum hprime ⟨p, hp⟩) hcap hD
      hτ hm hε hsmall hT hwit hlift hy)

/-- The tolerances used in the manuscript, with no implicit constants. -/
theorem calibrated (hP : P.Nonempty) (hsub : P ⊆ Q)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hcap : ∀ p, (Q.card : ℝ) * reciprocal P p ≤ D) (hD : 0 < D)
    (hτ : 0 < τ) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N (reciprocal P) T η τ)
    (hlift : LiftPairing W Q N T (sparseSize τ) (τ / 20) (τ / (40 * D))) :
    Approximation W P N η := by
  refine approximation hP hsub hprime hpN hr hcap hD.le hτ (sparseSize_lower hτ)
    (by positivity) ?_ hT hwit hlift
  rw [← mul_div_assoc]
  have he : 2 * D * τ / (40 * D) = τ / 20 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [he]
  linarith only [hτ]

end Chowla.Minimax
