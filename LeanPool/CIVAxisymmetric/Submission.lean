/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CIVAxisymmetric.Statements.AxisymmetricTheorem
public import LeanPool.CIVAxisymmetric.Statements.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mainTheorem :
    ∀ (q : ℝ) (u : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
      (Du : CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3)
      (p : CKN.Foundation.Parabolic.ParabolicPoint → ℝ)
      (f : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3),
      CKN.IsSuitableWeakSolution (CKN.Foundation.Parabolic.vec3Ball 0 1) (Set.Ioo (-1) 0) q
          u Du p f →
        CIV.GlobalEnergyClass u Du p →
          ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
              (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ u z) CIV.unitCylinder →
            ContDiffOn ℝ (F := ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ p z) CIV.unitCylinder →
              ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                  (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ f z) CIV.unitCylinder →
                ∀ (h : ℝ),
                  0 < h ∧ h < 1 / 2 →
                    CIV.ForceC2Bounded f →
                      CIV.ForceSpatiallyAnalytic f →
                        ∀ (C : ℝ),
                          0 < C →
                            CIV.AnisotropicBounds C h (CIV.angularMean u) →
                              (∀ t ∈ Set.Ioo (-1) 0,
                                  ∃ ρ ∈ Set.Ioo 0 1,
                                    CIV.IsAxisymmetricOn u
                                      (CKN.spaceTimeSet
                                        (CKN.Foundation.Parabolic.vec3Ball 0 ρ) {t})) →
                                CIV.IsAxisymmetricOn u CIV.unitCylinder ∧
                                  CIV.BoundedNearOrigin u :=
  _root_.CIV.mainTheorem

public theorem problem_axisymmetricTheorem :
    ∀ (q : ℝ) (u : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
      (Du : CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3)
      (p : CKN.Foundation.Parabolic.ParabolicPoint → ℝ)
      (f : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3),
      CKN.IsSuitableWeakSolution (CKN.Foundation.Parabolic.vec3Ball 0 1) (Set.Ioo (-1) 0) q
          u Du p f →
        CIV.GlobalEnergyClass u Du p →
          ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
              (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ u z) CIV.unitCylinder →
            ContDiffOn ℝ (F := ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ p z) CIV.unitCylinder →
              ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                  (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ f z) CIV.unitCylinder →
                CIV.IsAxisymmetricOn u CIV.unitCylinder →
                  ∀ (h : ℝ),
                    0 < h ∧ h < 1 / 2 →
                      CIV.ForceC2Bounded f →
                        ∀ (C : ℝ),
                          0 < C → CIV.AnisotropicBounds C h u → CIV.BoundedNearOrigin u :=
  _root_.CIV.axisymmetricTheorem
