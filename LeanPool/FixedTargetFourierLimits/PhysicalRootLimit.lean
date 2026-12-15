/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.NormalizedCompactness
public import Mathlib.Tactic

/-! Physical Root Limit for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Polynomial Filter
open scoped LaurentPolynomial Topology

namespace C153.PhysicalRootLimit
open C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH

private theorem physical_eval_root_zero {q R : ℕ} (m : Model q R)
    (z : ℂˣ) (u : ℂ)
    (hu : (m.tilted (z : ℂ)).charpoly.IsRoot u) :
    finiteEval (coeffVector m) z u = 0 := by
  let ev : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) z
  have hM : (laurentTilted m).map ev = m.tilted (z : ℂ) := by
    ext a b
    exact laurentTilted_eval m z a b
  have hp : Polynomial.eval₂ ev u ((laurentTilted m).charpoly) =
      (m.tilted (z : ℂ)).charpoly.eval u := by
    rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, hM]
  rw [← polyOfCoords_eval]
  rw [polyOfPhysicalCoords]
  exact hp.trans hu

private theorem finiteEval_smul {q R : ℕ} (a : Coord q R → ℂ)
    (c : ℝ) (z : ℂˣ) (u : ℂ) :
    finiteEval (c • a) z u = (c : ℂ) * finiteEval a z u := by
  simp only [finiteEval, Pi.smul_apply]
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

/-- Pass genuine characteristic roots through an already selected coefficient
subsequence. No compactness extraction or root choice occurs here. -/
theorem _root_.C153.CommonPhysicalZeros.given_subsequence_root_zero {q R : ℕ}
    (m : ℕ → Model q R) (a : Coord q R → ℂ) (φ : ℕ → ℕ)
    (hcoeff : Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
      coeffVector (m (φ j))) atTop (𝓝 a))
    (z : ℂˣ) (lam : ℕ → ℂ) (L : ℂ)
    (hroot : ∀ j, ((m (φ j)).tilted (z : ℂ)).charpoly.IsRoot (lam j))
    (hlam : Tendsto lam atTop (𝓝 L)) :
    Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) L
      (polyOfCoords a) = 0 := by
  rw [polyOfCoords_eval]
  apply continuous_joint_limit_zero
    (fun p : (Coord q R → ℂ) × ℂ => finiteEval p.1 z p.2)
    (continuous_finiteEval z)
    (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) • coeffVector (m (φ j)))
    lam a L hcoeff hlam
  intro j
  rw [finiteEval_smul, physical_eval_root_zero (m (φ j)) z (lam j) (hroot j)]
  simp

/-- A normalized physical characteristic-polynomial coefficient subsequence
has a nonzero formal Laurent limit; any convergent sequence of genuine
physical generator roots along it is a root of the limit polynomial. This
keeps boundedness/root convergence as a hypothesis rather than silently using
an unproved finite-generator sector inequality. -/
theorem physical_generator_root_limit {q R : ℕ}
    (m : ℕ → Model q R) (z : ℂˣ) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (‖coeffVector (m (φ n))‖⁻¹ : ℝ) •
          coeffVector (m (φ n))) atTop (𝓝 a) ∧
        ∀ (lam : ℕ → ℂ) (L : ℂ),
          (∀ n, ((m (φ n)).tilted (z : ℂ)).charpoly.IsRoot (lam n)) →
          Tendsto lam atTop (𝓝 L) →
          Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) L F = 0 := by
  obtain ⟨a, F, ha, hF, hFne, φ, hφ, hlim⟩ :=
    physical_nonzero_limit_polynomial m
  refine ⟨a, F, ha, hF, hFne, φ, hφ, hlim, ?_⟩
  intro lam L hroot hlam
  rw [hF]
  exact C153.CommonPhysicalZeros.given_subsequence_root_zero m a φ hlim z lam L hroot hlam

end C153.PhysicalRootLimit
