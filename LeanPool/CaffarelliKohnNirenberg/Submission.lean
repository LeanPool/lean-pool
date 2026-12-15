/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CaffarelliKohnNirenberg.Statements.TheoremA
public import LeanPool.CaffarelliKohnNirenberg.Statements.TheoremC
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_caffarelliKohnNirenberg :
    ∀ (q : ℝ),
      5 / 2 < q →
        ∀ (Ω : Set CKN.Foundation.Parabolic.Vec3) (I : Set ℝ)
          (u : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
          (Du :
            CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3)
          (p : CKN.Foundation.Parabolic.ParabolicPoint → ℝ)
          (f : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3),
          CKN.IsSuitableWeakSolution Ω I q u Du p f →
            (CKN.Foundation.Parabolic.parabolicHausdorffMeasure 1 :
                  Set CKN.Foundation.Parabolic.ParabolicPoint → ENNReal)
                (CKN.SingularSet Ω I u) =
              0 :=
  _root_.CKN.caffarelliKohnNirenberg

public theorem problem_epsilonRegularityL3 :
    ∀ (q : ℝ),
      5 / 2 < q →
        ∃ (ε₀ : ℝ) (γ₀ : ℝ) (C₄ : ℝ),
          0 < ε₀ ∧
            0 < γ₀ ∧
              γ₀ ≤ 2 / 3 ∧
                0 ≤ C₄ ∧
                  ∀ (Ω : Set CKN.Foundation.Parabolic.Vec3) (I : Set ℝ)
                    (u :
                      CKN.Foundation.Parabolic.ParabolicPoint →
                        CKN.Foundation.Parabolic.Vec3)
                    (Du :
                      CKN.Foundation.Parabolic.ParabolicPoint →
                        Fin 3 → CKN.Foundation.Parabolic.Vec3)
                    (p : CKN.Foundation.Parabolic.ParabolicPoint → ℝ)
                    (f :
                      CKN.Foundation.Parabolic.ParabolicPoint →
                        CKN.Foundation.Parabolic.Vec3),
                    CKN.IsSuitableWeakSolution Ω I q u Du p f →
                      closure (CKN.Foundation.Parabolic.parabolicCylinder 0 0 1) ⊆
                          CKN.spaceTimeSet Ω I →
                        ∫⁻ (z : CKN.Foundation.Parabolic.ParabolicPoint) in
                              CKN.Foundation.Parabolic.parabolicCylinder 0 0 1,
                              ENNReal.ofReal
                                      (CKN.Foundation.Parabolic.vec3EuclideanNorm (u z)) ^
                                    (3 : ℝ) +
                                  ENNReal.ofReal |p z| ^ (3 / 2 : ℝ) +
                                ENNReal.ofReal
                                    (CKN.Foundation.Parabolic.vec3EuclideanNorm (f z)) ^
                                  q ≤
                            ENNReal.ofReal ε₀ →
                          ∃ (w :
                            CKN.Foundation.Parabolic.ParabolicPoint →
                              CKN.Foundation.Parabolic.Vec3),
                            w =ᵐ[MeasureTheory.Measure.restrict
                                  MeasureTheory.MeasureSpace.volume
                                  (CKN.Foundation.Parabolic.parabolicCylinder 0 0 (1 / 2))]
                                u ∧
                              CKN.ParabolicHolderVecNormLE
                                  (closure
                                    (CKN.Foundation.Parabolic.parabolicCylinder 0 0
                                      (1 / 2)))
                                  w γ₀ C₄ ∧
                                ∀
                                  z ∈
                                    CKN.Foundation.Parabolic.vec3Ball 0 (1 / 2) ×ˢ
                                      Set.Ioo (-(1 / 4)) 0,
                                  CKN.IsRegularPoint Ω I u z :=
  _root_.CKN.epsilonRegularityL3
