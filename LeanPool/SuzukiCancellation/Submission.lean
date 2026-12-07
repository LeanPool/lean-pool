/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SuzukiCancellation.Analysis.Normed.Algebra.ProductFormula.SuzukiGlobalError
public import LeanPool.SuzukiCancellation.Analysis.Normed.Algebra.ProductFormula.SuzukiSepticGlobalError
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_norm_suzukiProduct_pow_sub_septic_midpoint_le_of_skewAdjoint.{u_1} :
    ∀ {A : Type u_1} [NormedRing A] [NormedAlgebra ℚ A]
      [CompleteSpace A] [StarRing A] [CStarRing A]
      [@StarModule ℝ A _ _
          (@Algebra.toSMul _ _ Semifield.toCommSemiring Ring.toSemiring
            (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)))]
      (a b : A),
      Star.star a = -a →
        Star.star b = -b →
          ∀ (t : ℝ),
            0 ≤ t →
              ∀ (r : ℕ),
                1 ≤ r →
                  ‖NormedSpace.exp
                              (HSMul.hSMul (self :=
                                @instHSMul _ _
                                  (@Algebra.toSMul _ _ Semifield.toCommSemiring
                                    Ring.toSemiring
                                    (NormedAlgebra.toAlgebra (self :=
                                      normedAlgebraReal A))))
                                (-t) (a + b)) *
                            @FQFP.BCH.fiveStageStrangProduct _ _ _ _
                                (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)) _ _
                                a b FQFP.BCH.suzukiP (t / (↑r : ℝ)) ^
                              r -
                          1 -
                        @FQFP.BCH.suzukiSepticMidpointTerm _ _ (normedAlgebraReal A) a b
                          FQFP.BCH.suzukiP r (t / (↑r : ℝ))‖ ≤
                    @FQFP.BCH.suzukiSepticGlobalRemainder _ _
                      (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)) a b
                      FQFP.BCH.suzukiP (t / (↑r : ℝ)) r :=
  _root_.FQFP.BCH.norm_suzukiProduct_pow_sub_septic_midpoint_le_of_skewAdjoint

public theorem problem_isBigO_fiveStageStrangProduct_pow_sub_septic_midpoint.{u_1} :
    ∀ {A : Type u_1} [NormedRing A] [NormedAlgebra ℚ A]
      [CompleteSpace A] (a b : A) (p : ℝ),
      FQFP.BCH.IsSuzukiCubic p →
        (∀ (t : ℝ),
            ‖NormedSpace.exp
                  (HSMul.hSMul (self :=
                    @instHSMul _ _
                      (@Algebra.toSMul _ _ Semifield.toCommSemiring Ring.toSemiring
                        (NormedAlgebra.toAlgebra (self := normedAlgebraReal A))))
                    t a)‖ ≤
              1) →
          (∀ (t : ℝ),
              ‖NormedSpace.exp
                    (HSMul.hSMul (self :=
                      @instHSMul _ _
                        (@Algebra.toSMul _ _ Semifield.toCommSemiring Ring.toSemiring
                          (NormedAlgebra.toAlgebra (self := normedAlgebraReal A))))
                      t b)‖ ≤
                1) →
            (∀ (t : ℝ),
                ‖NormedSpace.exp
                      (HSMul.hSMul (self :=
                        @instHSMul _ _
                          (@Algebra.toSMul _ _ Semifield.toCommSemiring Ring.toSemiring
                            (NormedAlgebra.toAlgebra (self := normedAlgebraReal A))))
                        t (a + b))‖ ≤
                  1) →
              ∀ (t : ℝ),
                0 ≤ t →
                  Asymptotics.IsBigO.{0, u_1, 0} (E := A) (F := ℝ) Filter.atTop
                    (fun (r : ℕ) ↦
                      NormedSpace.exp
                              (HSMul.hSMul (self :=
                                @instHSMul _ _
                                  (@Algebra.toSMul _ _ Semifield.toCommSemiring
                                    Ring.toSemiring
                                    (NormedAlgebra.toAlgebra (self :=
                                      normedAlgebraReal A))))
                                (-t) (a + b)) *
                            @FQFP.BCH.fiveStageStrangProduct _ _ _ _
                                (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)) _ _
                                a b p (t / (↑r : ℝ)) ^
                              r -
                          1 -
                        @FQFP.BCH.suzukiSepticMidpointTerm _ _ (normedAlgebraReal A) a b p r
                          (t / (↑r : ℝ)))
                    fun (r : ℕ) ↦ HPow.hPow (α := ℝ) (↑r : ℝ)⁻¹ 8 :=
  _root_.FQFP.BCH.isBigO_fiveStageStrangProduct_pow_sub_septic_midpoint

public theorem problem_tendsto_nat_pow_four_mul_norm_suzukiProduct_pow_sub_exp_of_skewA.{u_1} :
    ∀ {A : Type u_1} [NormedRing A] [NormedAlgebra ℚ A]
      [CompleteSpace A] [StarRing A] [CStarRing A]
      [@StarModule ℝ A _ _
          (@Algebra.toSMul _ _ Semifield.toCommSemiring Ring.toSemiring
            (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)))]
      (a b : A),
      Star.star a = -a →
        Star.star b = -b →
          ∀ (t : ℝ),
            0 ≤ t →
              Filter.Tendsto
                (fun (r : ℕ) ↦
                  HPow.hPow (α := ℝ) (↑r : ℝ) 4 *
                    ‖@FQFP.BCH.fiveStageStrangProduct _ _ _ _
                            (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)) _ _ a b
                            FQFP.BCH.suzukiP (t / (↑r : ℝ)) ^
                          r -
                        NormedSpace.exp
                          (HSMul.hSMul (self :=
                            @instHSMul _ _
                              (@Algebra.toSMul _ _ Semifield.toCommSemiring Ring.toSemiring
                                (NormedAlgebra.toAlgebra (self := normedAlgebraReal A))))
                            t (a + b))‖)
                Filter.atTop
                (nhds
                  (t ^ 4 *
                    ‖@TrotterError.conjugationIntegral _ _ (normedAlgebraReal A) (a + b)
                        (@FQFP.BCH.suzukiQuinticTerm _ _ _ _
                          (NormedAlgebra.toAlgebra (self := normedAlgebraReal A)) a b
                          FQFP.BCH.suzukiP)
                        t‖)) :=
  _root_.FQFP.BCH.tendsto_nat_pow_four_mul_norm_suzukiProduct_pow_sub_exp_of_skewAdjoint
