/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Clawristotle.CoulombConcreteTheorem42
public import LeanPool.Clawristotle.Theorem42
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_Theorem42.{u_1} :
    ∀ {X : Type u_1} [VML.FlatTorus3 X] (f : X → (Fin 3 → ℝ) → ℝ)
      (E B : X → Fin 3 → ℝ) (Ψ : ℝ → ℝ) (ν ρIon : ℝ),
      0 < ν →
        0 < ρIon →
          (∀ (r : ℝ), 0 < Ψ r) →
            (∀ (x : X) (v : Fin 3 → ℝ), 0 < f x v) →
              (∀ (x : X), ContDiff ℝ 3 (f x)) →
                (∀ (x : X),
                    @MeasureTheory.Integrable _ _ _ _
                      (MeasurableSpace.pi (X := fun (_a : Fin 3) ↦ ℝ)) (f x)
                      MeasureTheory.MeasureSpace.volume) →
                  (∀ (x : X),
                      VML.FlatTorus3.curlX B x = fun (i : Fin 3) ↦
                        @MeasureTheory.integral _ _ _ _
                          MeasureTheory.MeasureSpace.toMeasurableSpace
                          MeasureTheory.MeasureSpace.volume fun (v : Fin 3 → ℝ) ↦
                          v i * f x v) →
                    (∀ (x : X),
                        VML.FlatTorus3.divX E x =
                          (@MeasureTheory.integral _ _ _ _
                              MeasureTheory.MeasureSpace.toMeasurableSpace
                              MeasureTheory.MeasureSpace.volume fun (v : Fin 3 → ℝ) ↦
                              f x v) -
                            ρIon) →
                      (∀ (x : X), VML.FlatTorus3.divX B x = 0) →
                        (∀ (i : Fin 3),
                            VML.FlatTorus3.IsSpatiallySmooth 2 fun (y : X) ↦ B y i) →
                          (∀ (x : X) (v : Fin 3 → ℝ),
                              v ⬝ᵥ VML.FlatTorus3.gradX (fun (y : X) ↦ f y v) x +
                                  (E x + VML.cross v (B x)) ⬝ᵥ VML.vGrad (f x) v =
                                ν * VML.LandauOperator Ψ (f x) v) →
                            (∀ (v : Fin 3 → ℝ),
                                VML.FlatTorus3.IsSpatiallySmooth 2 fun (x : X) ↦ f x v) →
                              VML.VelocityDecayConditions Ψ f E B →
                                ∃ (T_eq : ℝ) (B₀ : Fin 3 → ℝ),
                                  0 < T_eq ∧
                                    (∀ (x : X) (v : Fin 3 → ℝ),
                                        f x v = VML.equilibriumMaxwellian ρIon T_eq v) ∧
                                      (∀ (x : X), E x = 0) ∧ ∀ (x : X), B x = B₀ :=
  _root_.VML.Theorem42

public theorem problem_CoulombConcreteTheorem42 :
    ∀ (f : Torus3 → (Fin 3 → ℝ) → ℝ) (E B : Torus3 → Fin 3 → ℝ) (ν ρIon : ℝ),
      0 < ν →
        0 < ρIon →
          (∀ (x : Torus3) (v : Fin 3 → ℝ), 0 < f x v) →
            (∀ (x : Torus3), ContDiff ℝ 3 (f x)) →
              (∀ (v : Fin 3 → ℝ), ContDiff ℝ 2 (periodicLift fun (x : Torus3) ↦ f x v)) →
                (∀ (i : Fin 3), ContDiff ℝ 2 (periodicLift fun (x : Torus3) ↦ B x i)) →
                  VML.UniformSchwartzDecay f →
                    (∃ (Cg : ℝ) (Kg : ℕ),
                        ∀ (x : Torus3) (v : Fin 3 → ℝ) (i : Fin 3),
                          |(fderiv ℝ (f x) v : (Fin 3 → ℝ) → ℝ)
                                (Pi.single (M := fun (_a : Fin 3) ↦ ℝ) i 1)| ≤
                            Cg * (1 + ‖v‖) ^ Kg * f x v) →
                      (∀ (x : Torus3) (v : Fin 3 → ℝ),
                          v ⬝ᵥ torusGradX (fun (y : Torus3) ↦ f y v) x +
                              (E x + VML.cross v (B x)) ⬝ᵥ VML.vGrad (f x) v =
                            ν * VML.LandauOperator VML.coulombKernel (f x) v) →
                        (∀ (x : Torus3),
                            torusCurlX B x = fun (i : Fin 3) ↦
                              @MeasureTheory.integral _ _ _ _
                                MeasureTheory.MeasureSpace.toMeasurableSpace
                                MeasureTheory.MeasureSpace.volume fun (v : Fin 3 → ℝ) ↦
                                v i * f x v) →
                          (∀ (x : Torus3),
                              torusDivX E x =
                                (@MeasureTheory.integral _ _ _ _
                                    MeasureTheory.MeasureSpace.toMeasurableSpace
                                    MeasureTheory.MeasureSpace.volume fun (v : Fin 3 → ℝ) ↦
                                    f x v) -
                                  ρIon) →
                            (∀ (x : Torus3), torusDivX B x = 0) →
                              ∃ (T_eq : ℝ) (B₀ : Fin 3 → ℝ),
                                0 < T_eq ∧
                                  (∀ (x : Torus3) (v : Fin 3 → ℝ),
                                      f x v = VML.equilibriumMaxwellian ρIon T_eq v) ∧
                                    (∀ (x : Torus3), E x = 0) ∧ ∀ (x : Torus3), B x = B₀ :=
  _root_.VML.CoulombConcreteTheorem42
