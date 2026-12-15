/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounded weak inversion on the kernel of a real Hilbert-space functional. -/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB

theorem graph_coercivity_of_mass_gap {c d t a mass graph : ℝ}
    (hd : 0 < d) (hmass : 0 ≤ mass) (hgap : d * mass ≤ a)
    (hbase : c * graph ≤ a + t * mass) :
    (c / (1 + |t| / d)) * graph ≤ a := by
  have hratio : 0 ≤ |t| / d := div_nonneg (abs_nonneg _) hd.le
  have hden : 0 < 1 + |t| / d := by linarith
  have hmass' : |t| * mass ≤ (|t| / d) * a := by
    calc
      _ = (|t| / d) * (d * mass) := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap hratio
  have htot : c * graph ≤ a * (1 + |t| / d) := calc
    _ ≤ a + t * mass := hbase
    _ ≤ a + |t| * mass := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (le_abs_self _) hmass)
    _ ≤ a + (|t| / d) * a := add_le_add (le_refl _) hmass'
    _ = _ := by ring
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hden).2 htot

/-- The restriction of a coercive form to a closed one-dimensional constraint
is invertible for bounded dual forcing. The output tests against the full
space using the matching rank-one dual correction. -/
theorem exists_antiDualInverse_on_ker {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : StrongDual ℝ X) (A : X →L[ℝ] X →L[ℝ] ℝ)
    (hco : ∃ c > (0 : ℝ), ∀ x, P x = 0 → c * ‖x‖ ^ 2 ≤ A x x)
    (base : X) (hPbase : P base = 1) (hAbase : ∀ x, A x base = 0) :
    ∃ K : StrongDual ℝ X →L[ℝ] X, ∀ f,
      P (K f) = 0 ∧ (∀ y, A (K f) y = f y - f base * P y) ∧
      ∀ x, P x = 0 → (∀ y, A x y = f y - f base * P y) → x = K f := by
  let Q : Submodule ℝ X := P.ker
  have hClosed : IsClosed (Q : Set X) := P.isClosed_ker
  let : CompleteSpace Q := hClosed.completeSpace_coe
  let B := A.bilinearComp Q.subtypeL Q.subtypeL
  obtain ⟨c, hc, hDiag⟩ := hco
  have hB : IsCoercive B := by
    refine ⟨c, hc, fun z ↦ ?_⟩
    change c * ‖z.val‖ * ‖z.val‖ ≤ A z.val z.val
    rw [mul_assoc, ← pow_two]
    exact hDiag z.val z.property
  let Riesz : StrongDual ℝ Q →L[ℝ] Q :=
    (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let restrict : StrongDual ℝ X →L[ℝ] StrongDual ℝ Q :=
    (ContinuousLinearMap.compL ℝ Q X ℝ).flip Q.subtypeL
  let e := hB.continuousLinearEquivOfBilin
  let S : StrongDual ℝ X →L[ℝ] Q := e.symm.toContinuousLinearMap.comp (Riesz.comp restrict)
  let K := Q.subtypeL.comp S
  have hK (f : StrongDual ℝ X) : P (K f) = 0 := (S f).property
  have hTest (f : StrongDual ℝ X) (q : Q) : A (K f) q.val = f q.val := by
    change B (S f) q = f q.val
    rw [← hB.continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm (Riesz (restrict f))), q⟫_ℝ = f q.val
    rw [e.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨K, fun f ↦ ⟨hK f, ?_, ?_⟩⟩
  · intro y
    let q : Q := ⟨y - P y • base, by
      change P (y - P y • base) = 0
      simp [hPbase]⟩
    have hLeft : A (K f) q.val = A (K f) y := by
      change A (K f) (y - P y • base) = A (K f) y
      simp [hAbase]
    have hRight : f q.val = f y - f base * P y := by
      change f (y - P y • base) = _
      simp [mul_comm]
    exact hLeft.symm.trans ((hTest f q).trans hRight)
  · intro x hx hEq
    let xQ : Q := ⟨x, hx⟩
    have heq : e xQ = e (S f) := by
      apply ext_inner_right (𝕜 := ℝ)
      intro y
      rw [hB.continuousLinearEquivOfBilin_apply xQ y,
        hB.continuousLinearEquivOfBilin_apply (S f) y]
      change A x y.val = A (K f) y.val
      rw [hTest]
      have hPy : P y.val = 0 := y.property
      simpa only [hPy, mul_zero, sub_zero] using hEq y.val
    exact congrArg Subtype.val (e.injective heq)

end C187.PassB

end
