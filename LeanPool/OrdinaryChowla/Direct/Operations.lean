/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Geometry
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NativeNilsequenceExpansion

/-! # Elementary operations preserving the native word budget -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct.NativeWord

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s : ℕ} {p : ℝ} {u : ℤ → ℂ}

theorem conj (hu : NativeWord s p u) : NativeWord s p (fun x => star (u x)) := by
  obtain ⟨d, D, T, hT, hb, rfl⟩ := hu
  exact ⟨d, D, T.conjugate, hT, hb, rfl⟩

/-- On the progression where the input is integral, the rational
affine substitution agrees with the original integer word. -/
theorem rationalAffine (hu : NativeWord s p u) (a b c : ℤ) (hc : c ≠ 0) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∀ x y : ℤ, c * y = a * x + b → v x = u y := by
  obtain ⟨d, D, T, hT, hb, rfl⟩ := hu
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C ((b : ℚ) / c) + MvPolynomial.C ((a : ℚ) / c) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 ((a : ℚ) / c)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  let g := F.polynomialOrbitSubstitute f hf T.orbit
  let A : D.Observable p := ⟨T, hT, hb⟩
  refine ⟨Geometry.word A g, Geometry.native_word A g, ?_⟩
  intro x y he
  refine congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => x) (fun _ => y) ?_)
  intro i
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have h : (c : ℚ) * y = (a : ℚ) * x + b := by exact_mod_cast he
  simp only [f, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_add, map_mul]
  change (b : ℚ) / c + (a : ℚ) / c * x = y
  field_simp
  linarith

theorem affine (hu : NativeWord s p u) (a b : ℤ) :
    NativeWord s p (fun x => u (a * x + b)) := by
  obtain ⟨v, hv, e⟩ := hu.rationalAffine a b 1 one_ne_zero
  have h : v = fun x => u (a * x + b) := funext fun x => e x _ (one_mul _)
  exact h ▸ hv

theorem phase (hu : NativeWord s p u) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun x => z * u x) := by
  obtain ⟨d, D, T, hT, hb, rfl⟩ := hu
  let S : D.model.Niltest (fun _ : Unit => 1) := {
    T with
    observable := fun x => z * T.observable x
    norm_le := fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (T.norm_le x)
    lipschitz := by
      let := D.model.metricSpace
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hz).trans (T.lipschitz.dist_le_mul x y) }
  exact ⟨d, D, S, hT, hb, rfl⟩

end Chowla.Direct.NativeWord
