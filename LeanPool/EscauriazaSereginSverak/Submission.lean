/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EscauriazaSereginSverak.Statements.EssSmooth
public import LeanPool.EscauriazaSereginSverak.Statements.LadyzhenskayaProdiSerrin
public import LeanPool.EscauriazaSereginSverak.Statements.SerrinCriterion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_essSmooth :
    ∀ (T : ℝ) (a : CKN.Foundation.Parabolic.Vec3 → CKN.Foundation.Parabolic.Vec3)
      (u : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
      (Du : CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3),
      CKN.IsLerayHopfSolution T a u Du →
        LT.lt (α := ENNReal)
            (@essSup _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
              (fun (t : ℝ) ↦
                ∫⁻ (x : CKN.Foundation.Parabolic.Vec3),
                  ENNReal.ofReal (CKN.Foundation.Parabolic.vec3EuclideanNorm (u (x, t))) ^ (3 : ℝ))
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Ioo 0 T)))
            ⊤ →
          MeasureTheory.MemLp (m0 := MeasureTheory.MeasureSpace.toMeasurableSpace) u
              (ENNReal.ofReal 5)
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))) ∧
            (∀ (v : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
                (Dv :
                  CKN.Foundation.Parabolic.ParabolicPoint →
                    Fin 3 → CKN.Foundation.Parabolic.Vec3),
                CKN.IsLerayHopfSolution T a v Dv →
                  v =ᵐ[MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                      (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))]
                    u) ∧
              ∃ (uSmooth :
                CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3),
                uSmooth =ᵐ[MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                      (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))]
                    u ∧
                  ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                    (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ uSmooth z)
                    (SProd.sprod (α := Set CKN.Foundation.Parabolic.Vec3) Set.univ (Set.Ioc 0 T)) :=
  _root_.ESS.essSmooth

public theorem problem_ladyzhenskayaProdiSerrin :
    ∀ (T : ℝ) (a : CKN.Foundation.Parabolic.Vec3 → CKN.Foundation.Parabolic.Vec3)
      (u : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
      (Du : CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3),
      CKN.IsLerayHopfSolution T a u Du →
        (∃ (s : ℝ),
              3 < s ∧
                ∫⁻ (t : ℝ) in Set.Ioo 0 T,
                    (∫⁻ (x : CKN.Foundation.Parabolic.Vec3),
                        ENNReal.ofReal (CKN.Foundation.Parabolic.vec3EuclideanNorm (u (x, t))) ^
                          s) ^
                      (2 * s / (s - 3) / s) <
                  ⊤) ∨
            ∫⁻ (t : ℝ) in Set.Ioo 0 T,
                HPow.hPow (α := ENNReal)
                  (@essSup _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                    (fun (x : CKN.Foundation.Parabolic.Vec3) ↦
                      ENNReal.ofReal (CKN.Foundation.Parabolic.vec3EuclideanNorm (u (x, t))))
                    MeasureTheory.MeasureSpace.volume)
                  (2 : ℝ) <
              ⊤ →
          (∀ (v : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
              (Dv :
                CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3),
              CKN.IsLerayHopfSolution T a v Dv →
                v =ᵐ[MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                    (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))]
                  u) ∧
            ∃ (uSmooth : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3),
              uSmooth =ᵐ[MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                    (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))]
                  u ∧
                ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                  (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ uSmooth z)
                  (SProd.sprod (α := Set CKN.Foundation.Parabolic.Vec3) Set.univ (Set.Ioc 0 T)) :=
  _root_.ESS.ladyzhenskayaProdiSerrin

public theorem problem_serrinCriterion :
    ∀ (T : ℝ) (a : CKN.Foundation.Parabolic.Vec3 → CKN.Foundation.Parabolic.Vec3)
      (u : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
      (Du : CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3),
      CKN.IsLerayHopfSolution T a u Du →
        LT.lt (α := ENNReal)
              (@essSup _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                (fun (t : ℝ) ↦
                  ∫⁻ (x : CKN.Foundation.Parabolic.Vec3),
                    ENNReal.ofReal (CKN.Foundation.Parabolic.vec3EuclideanNorm (u (x, t))) ^
                      (3 : ℝ))
                (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Ioo 0 T)))
              ⊤ ∨
            (∃ (s : ℝ),
                3 < s ∧
                  ∫⁻ (t : ℝ) in Set.Ioo 0 T,
                      (∫⁻ (x : CKN.Foundation.Parabolic.Vec3),
                          ENNReal.ofReal (CKN.Foundation.Parabolic.vec3EuclideanNorm (u (x, t))) ^
                            s) ^
                        (2 * s / (s - 3) / s) <
                    ⊤) ∨
              ∫⁻ (t : ℝ) in Set.Ioo 0 T,
                  HPow.hPow (α := ENNReal)
                    (@essSup _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                      (fun (x : CKN.Foundation.Parabolic.Vec3) ↦
                        ENNReal.ofReal (CKN.Foundation.Parabolic.vec3EuclideanNorm (u (x, t))))
                      MeasureTheory.MeasureSpace.volume)
                    (2 : ℝ) <
                ⊤ →
          (∀ (v : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3)
              (Dv :
                CKN.Foundation.Parabolic.ParabolicPoint → Fin 3 → CKN.Foundation.Parabolic.Vec3),
              CKN.IsLerayHopfSolution T a v Dv →
                v =ᵐ[MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                    (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))]
                  u) ∧
            ∃ (uSmooth : CKN.Foundation.Parabolic.ParabolicPoint → CKN.Foundation.Parabolic.Vec3),
              uSmooth =ᵐ[MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                    (CKN.spaceTimeSet Set.univ (Set.Ioo 0 T))]
                  u ∧
                ContDiffOn ℝ (F := CKN.Foundation.Parabolic.Vec3) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
                  (fun (z : CKN.Foundation.Parabolic.Vec3 × ℝ) ↦ uSmooth z)
                  (SProd.sprod (α := Set CKN.Foundation.Parabolic.Vec3) Set.univ (Set.Ioc 0 T)) :=
  _root_.ESS.serrinCriterion
