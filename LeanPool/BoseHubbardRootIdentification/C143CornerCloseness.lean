/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143MarkedCutoffTransfer
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Transfer from positive-time Taylor remainders at Boolean corners

If the scalar signal errors at the corners are little-o of the rectangle's
degree, the normalized difference error tends to zero.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped BigOperators Topology

noncomputable section
namespace C143MarkedCutoffTransfer

/-- Readout expectation is Lipschitz on a norm-bounded set of vectors, so
the common vector Taylor approximation controls scalar observation errors. -/
theorem expectation_sub_isLittleO {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (x y : ℝ → H) {R : ℝ}
    (hx : ∀ h, ‖x h‖ ≤ R) (hy : ∀ h, ‖y h‖ ≤ R) {m : ℕ}
    (hxy : (fun h => x h - y h) =o[𝓝[>] 0] fun h => h ^ m) :
    (fun h => inner ℂ (x h) (A (x h)) - inner ℂ (y h) (A (y h)))
      =o[𝓝[>] 0] fun h => h ^ m := by
  apply (isBigO_of_le' (c := 2 * ‖A‖ * R) _ ?_).trans_isLittleO hxy
  intro h
  have hs : inner ℂ (x h) (A (x h)) - inner ℂ (y h) (A (y h)) =
      inner ℂ (x h - y h) (A (x h)) + inner ℂ (y h) (A (x h - y h)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  have hleft : ‖inner ℂ (x h - y h) (A (x h))‖ ≤ ‖x h - y h‖ * (‖A‖ * R) :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm_of_le (hx h)) (norm_nonneg _))
  have hright : ‖inner ℂ (y h) (A (x h - y h))‖ ≤ R * (‖A‖ * ‖x h - y h‖) :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul (hy h) (A.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans (hy h)))
  rw [hs]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hleft hright
    _ = _ := by ring

theorem tendsto_rectangle_sub_of_corner_littleO {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (hFG : ∀ b, (fun h => F (corner h b) - G (corner h b)) =o[𝓝[>] 0]
      fun h => h ^ m) :
    Tendsto (fun h => rectangularDifference F h - rectangularDifference G h)
      (𝓝[>] 0) (𝓝 0) := by
  have hSum : (fun h => ∑ b : Fin m → Bool,
      cornerSign b * (F (corner h b) - G (corner h b)))
        =o[𝓝[>] 0] fun h => h ^ m := by
    apply IsLittleO.fun_sum
    intro b _
    exact (hFG b).const_mul_left (cornerSign b)
  simpa only [rectangularDifference, ← smul_sub, ← Finset.sum_sub_distrib, ← mul_sub] using
    hSum.tendsto_inv_smul_nhds_zero

end C143MarkedCutoffTransfer
