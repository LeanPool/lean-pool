/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertPositivePartTrace
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Positive trace bounds for finite sums of orthogonal pairs. -/

@[expose] public section

open InnerProductSpace ContinuousLinearMap
open scoped ENNReal ComplexOrder

namespace C112.Hilbert

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι β : Type*} [Fintype β] {η : β → Type*}

/-- A finite sum of nonpositive reference blocks with orthogonal paired nuclear
perturbations has positive trace bounded by the sum of their paired masses. -/
theorem positiveTrace_of_finite_orthogonal_pairs
    (b : HilbertBasis ι ℂ H) {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (N R : β → H →L[ℂ] H) (hN : ∀ s, N s ≤ 0)
    (hdecomp : D = ∑ s, (N s + R s))
    (u v : ∀ s, η s → H) (huv : ∀ s i, ⟪u s i, v s i⟫ = 0)
    (hR : ∀ s, HasSum (fun i => rankOne ℂ (u s i) (v s i) +
      rankOne ℂ (v s i) (u s i)) (R s))
    (hmass : ∀ s, Summable (fun i => ‖u s i‖ * ‖v s i‖)) :
    positiveParticleTrace b D⁺ ≤ ENNReal.ofReal (∑ s, ∑' i, ‖u s i‖ * ‖v s i‖) := by
  let U (p : Σ s, η s) := u p.1 p.2
  let V (p : Σ s, η s) := v p.1 p.2
  let mass (p : Σ s, η s) := ‖U p‖ * ‖V p‖
  let term (p : Σ s, η s) := rankOne ℂ (U p) (V p) + rankOne ℂ (V p) (U p)
  have hm : Summable mass :=
    (summable_sigma_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      ⟨hmass, (hasSum_fintype _).summable⟩
  have hterm : Summable term := (hm.mul_left 2).of_norm_bounded fun p => by
    calc
      ‖term p‖ ≤ ‖rankOne ℂ (U p) (V p)‖ + ‖rankOne ℂ (V p) (U p)‖ := norm_add_le _ _
      _ = 2 * mass p := by rw [norm_rankOne, norm_rankOne, mul_comm ‖V p‖, ← two_mul]
  have hsum : HasSum term (∑ s, R s) :=
    HasSum.sigma_of_hasSum (hasSum_fintype _) hR hterm
  have hmassEq : (∑' p, mass p) = ∑ s, ∑' i, ‖u s i‖ * ‖v s i‖ := by
    rw [hm.tsum_sigma' hmass, tsum_fintype]
  rw [← hmassEq]
  exact positiveParticleTrace_positivePart_le_of_nonpos_add_orthogonal_pairs b hD
    (Finset.sum_nonpos (fun s _ => hN s)) (by simpa only [Finset.sum_add_distrib] using hdecomp)
    U V (fun p => huv p.1 p.2) hsum hm


end C112.Hilbert
