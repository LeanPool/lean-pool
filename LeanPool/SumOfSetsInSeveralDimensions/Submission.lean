/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SumOfSetsInSeveralDimensions.ClosedForm
public import LeanPool.SumOfSetsInSeveralDimensions.FreimanDimensionSumsetBounds
public import LeanPool.SumOfSetsInSeveralDimensions.LowerBound
public import LeanPool.SumOfSetsInSeveralDimensions.MinCardAdd
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_card_add_sum_min_le_card_add_of_finrank_span_sub_eq :
    ∀ {D d : ℕ} {A B : Finset (Fin D → ℝ)},
      B.Nonempty →
        B.card ≤ A.card →
          Module.finrank ℝ
                ↥(Submodule.span ℝ
                    (HSub.hSub (self := @instHSub _ Set.sub)
                      (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) A B) : Set (Fin D → ℝ))
                      (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) A B) :
                        Set (Fin D → ℝ)))) =
              d →
            A.card + ∑ t ∈ Finset.Icc 1 (B.card - 1), Min.min d (A.card - t) ≤
              (HAdd.hAdd (self := @instHAdd _ Finset.add) A B).card :=
  _root_.SumOfSetsInSeveralDimensions.card_add_sum_min_le_card_add_of_finrank_span_sub_eq

public theorem problem_card_add_mul_card_le_card_add_add_of_le_finrank_span_sub :
    ∀ {D d : ℕ} {A B : Finset (Fin D → ℝ)},
      B.Nonempty →
        B.card ≤ A.card →
          d ≤
              Module.finrank ℝ
                ↥(Submodule.span ℝ
                    (HSub.hSub (self := @instHSub _ Set.sub)
                      (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) A B) : Set (Fin D → ℝ))
                      (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) A B) :
                        Set (Fin D → ℝ)))) →
            A.card + d * B.card ≤
              (HAdd.hAdd (self := @instHAdd _ Finset.add) A B).card + d * (d + 1) / 2 :=
  _root_.SumOfSetsInSeveralDimensions.card_add_mul_card_le_card_add_add_of_le_finrank_span_sub

public theorem problem_sInf_card_add_eq_add_sum_min :
    ∀ {d m n : ℕ},
      1 ≤ d →
        1 ≤ m →
          m ≤ n →
            d + 1 ≤ n →
              InfSet.sInf
                  {k : ℕ |
                    ∃ (A : Finset (Fin d → ℝ)) (B : Finset (Fin d → ℝ)),
                      A.card = m ∧
                        B.card = n ∧
                          Module.finrank ℝ
                                ↥(Submodule.span ℝ
                                    (HSub.hSub (self := @instHSub _ Set.sub)
                                      (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) A B) :
                                        Set (Fin d → ℝ))
                                      (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) A B) :
                                        Set (Fin d → ℝ)))) =
                              d ∧
                            (HAdd.hAdd (self := @instHAdd _ Finset.add) A B).card = k} =
                n + ∑ j ∈ Finset.Icc 1 (m - 1), Min.min d (n - j) :=
  _root_.SumOfSetsInSeveralDimensions.sInf_card_add_eq_add_sum_min

public theorem problem_freimanDim_le_two_mul_sub_one_of_card_add_le.{u_1} :
    ∀ {G : Type u_1} [DecidableEq G] [AddCancelCommMonoid G] {κ : ℝ}
      {X : Finset G},
      X.Nonempty →
        (↑(HAdd.hAdd (self := @instHAdd _ Finset.add) X X).card : ℝ) ≤ κ * (↑X.card : ℝ) →
          (↑(SumOfSetsInSeveralDimensions.freimanDim X) : ℝ) ≤ 2 * κ - 1 :=
  _root_.SumOfSetsInSeveralDimensions.freimanDim_le_two_mul_sub_one_of_card_add_le
