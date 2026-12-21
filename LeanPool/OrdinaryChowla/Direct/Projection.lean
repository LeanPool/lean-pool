/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Affine
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.RealAdaptedPolynomialGroup
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHQuotientLocalIsometry

/-! # Orbit homomorphism induced by a filtered Lie homomorphism -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

open Transport (Orbit progression)
open NilpotentLieBCHGroup (realificationMap)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

include hπ in
theorem project_layer (j : ℕ) (x : ℝ ⊗[ℚ] L) (hx : x ∈ F.realification.layer j) :
    realificationLieHom π x ∈ B.realification.layer j := by
  have h : (F.layer j).baseChange ℝ ≤
      ((B.layer j).baseChange ℝ).comap (realificationLieHom π).toLinearMap := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hπ j y hy)
  exact h hx

/-- Project every coefficient of the polynomial logarithm. -/
def projectOrbit : Orbit F.realification →* Orbit B.realification where
  toFun g :=
    NilpotentLieFiltration.polynomialOrbitOfLog
      (VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log)
      (F.realification.adapted_map B.realification _
        (project_layer F B π hπ) _ g.adapted)
  map_one' := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_zero (VectorPolynomial.map (σ := Unit)
      ((realificationLieHom π).toLinearMap.restrictScalars ℚ))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (NilpotentLieBCHGroup.mapOfSteps
      (hL := VectorPolynomial.lowerCentralSeries_eq_bot F.realification.lowerCentralSeries_eq_bot)
      (hM := VectorPolynomial.lowerCentralSeries_eq_bot B.realification.lowerCentralSeries_eq_bot)
      (VectorPolynomial.mapLie (σ := Unit) (realLieHomToRat (realificationLieHom π)))) g.val h.val

theorem projectOrbit_log (g : Orbit F.realification) :
    (projectOrbit F B π hπ g).log =
      VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log := rfl

theorem projectOrbit_eval (g : Orbit F.realification) (x : Unit → ℤ) :
    B.realification.polynomialOrbitEval (fun _ => 1) x (projectOrbit F B π hπ g) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := B.lowerCentralSeries_eq_bot)
        π (F.realification.polynomialOrbitEval (fun _ => 1) x g) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log

theorem projectOrbit_progression (p : ℕ) (b : Fin p) (g : Orbit F.realification) :
    projectOrbit F B π hπ (progression F.realification p b g) =
      progression B.realification p b (projectOrbit F B π hπ g) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hπ (progression F.realification p b g)).log =
    (progression B.realification p b (projectOrbit F B π hπ g)).log
  rw [projectOrbit_log, progression, F.realification.polynomialOrbitSubstitute_log,
    progression, B.realification.polynomialOrbitSubstitute_log, projectOrbit_log]
  exact VectorPolynomial.map_substitute _ _ _

end Chowla.Direct
