/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteBilinears

/-!
# sixteen-channel Clifford closure

The five covariant classes contain 1 + 1 + 4 + 4 + 6 channels. The six tensor
labels below are the unordered index pairs; the previously proved
antisymmetry supplies every reversed pair and makes the diagonal vanish.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- The sixteen scalar, pseudoscalar, vector, axial, and independent tensor
channels. -/
inductive CovariantObservableBilinearChannel where
  | scalar
  | pseudoscalar
  | vector (mu : Fin 4)
  | axial (mu : Fin 4)
  | tensor (pair : Fin 6)
  deriving DecidableEq, Fintype

/-- Maps each of the six tensor-channel labels to its independent antisymmetric index pair. -/
def covariantObservableTensorPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

/--
Returns the Clifford operator associated with a scalar, pseudoscalar, vector, axial,
or tensor channel.
-/
def covariantObservableBilinearOperator :
    CovariantObservableBilinearChannel → CubicalCell4 → CubicalCell4
  | .scalar => fun z => z
  | .pseudoscalar => covariantObservableGammaFive
  | .vector mu => covariantSpinorGamma mu
  | .axial mu => fun z => covariantSpinorGamma mu (covariantObservableGammaFive z)
  | .tensor pair =>
      covariantSpinorSigma (covariantObservableTensorPair pair).1
        (covariantObservableTensorPair pair).2

/-- Gamma operator with its spatial index lowered in the chosen signature. -/
def covariantObservableGammaLower (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  if mu = 0 then covariantSpinorGamma mu z
  else fun component => -covariantSpinorGamma mu z component

/-- Axial operator with an upper covariant index. -/
def covariantObservableAxialUpper (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  covariantSpinorGamma mu (covariantObservableGammaFive z)

/-- Axial operator with its covariant index lowered. -/
def covariantObservableAxialLower (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  covariantObservableGammaLower mu (covariantObservableGammaFive z)

/-- Antisymmetric sigma operator with both indices lowered. -/
def covariantObservableSigmaLower (mu nu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  if (mu = 0) = (nu = 0) then covariantSpinorSigma mu nu z
  else fun component => -covariantSpinorSigma mu nu z component

/-- Inverse of the number of complex channels in the derived spinor. -/
def covariantObservableSpinorChannelNormalization : ℂ :=
  ((Fintype.card (Fin 4) : ℕ) : ℂ)⁻¹

/-- Inverse of the two orderings of each off-diagonal antisymmetric pair. -/
def covariantObservableTensorPairNormalization : ℂ :=
  ((Fintype.card (Fin 2) : ℕ) : ℂ)⁻¹

theorem covariant_observable_spinor_channel_normalization_eq_quarter :
    covariantObservableSpinorChannelNormalization = (1 / 4 : ℂ) := by
  norm_num [covariantObservableSpinorChannelNormalization]

theorem covariant_observable_tensor_pair_normalization_eq_half :
    covariantObservableTensorPairNormalization = (1 / 2 : ℂ) := by
  norm_num [covariantObservableTensorPairNormalization]

theorem covariant_observable_bilinear_channel_count :
    Fintype.card CovariantObservableBilinearChannel = 16 := by
  decide

theorem covariant_observable_sigma_diagonal_zero (mu : Fin 4) (z : CubicalCell4) :
    covariantSpinorSigma mu mu z = 0 := by
  funext component
  simp [covariantSpinorSigma]

theorem covariant_observable_sigma_antisymmetric (mu nu : Fin 4) (z : CubicalCell4) :
    covariantSpinorSigma nu mu z = fun component => -covariantSpinorSigma mu nu z component := by
  funext component
  simp [covariantSpinorSigma]
  ring

/-- One component of the Fierz completeness identity. -/
def covariantObservableFierzEntry (a b c d : Fin 4) : Prop :=
    standardCell4Basis d a * standardCell4Basis b c =
      covariantObservableSpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          covariantSpinorOperatorEntry covariantObservableGammaFive a b *
            covariantSpinorOperatorEntry covariantObservableGammaFive c d +
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b *
              covariantSpinorOperatorEntry (covariantObservableGammaLower mu) c d) -
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b *
              covariantSpinorOperatorEntry (covariantObservableAxialLower mu) c d) +
          covariantObservableTensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
              covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d)

/-- Close one concrete component of the covariant Fierz completeness identity. -/
macro "covariantObservableFierzFinish" : tactic =>
  `(tactic|
    simp [covariantObservableFierzEntry, covariantObservableSpinorChannelNormalization,
      covariantObservableTensorPairNormalization, standardCell4Basis, covariantSpinorOperatorEntry,
      covariantObservableGammaFive,
      covariantObservableGammaLower, covariantObservableAxialUpper,
      covariantObservableAxialLower, covariantObservableSigmaLower,
      covariantSpinorSigma, covariantSpinorGamma, cubicalGammaTime, cubicalGammaSpace,
      cubicalAlpha, cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      Fin.sum_univ_four] <;>
    ring_nf <;> norm_num [Complex.I_sq])

private theorem covariant_observable_fierz_000 (d : Fin 4) :
    covariantObservableFierzEntry 0 0 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_001 (d : Fin 4) :
    covariantObservableFierzEntry 0 0 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_002 (d : Fin 4) :
    covariantObservableFierzEntry 0 0 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_003 (d : Fin 4) :
    covariantObservableFierzEntry 0 0 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_010 (d : Fin 4) :
    covariantObservableFierzEntry 0 1 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_011 (d : Fin 4) :
    covariantObservableFierzEntry 0 1 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_012 (d : Fin 4) :
    covariantObservableFierzEntry 0 1 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_013 (d : Fin 4) :
    covariantObservableFierzEntry 0 1 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_020 (d : Fin 4) :
    covariantObservableFierzEntry 0 2 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_021 (d : Fin 4) :
    covariantObservableFierzEntry 0 2 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_022 (d : Fin 4) :
    covariantObservableFierzEntry 0 2 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_023 (d : Fin 4) :
    covariantObservableFierzEntry 0 2 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_030 (d : Fin 4) :
    covariantObservableFierzEntry 0 3 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_031 (d : Fin 4) :
    covariantObservableFierzEntry 0 3 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_032 (d : Fin 4) :
    covariantObservableFierzEntry 0 3 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_033 (d : Fin 4) :
    covariantObservableFierzEntry 0 3 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_100 (d : Fin 4) :
    covariantObservableFierzEntry 1 0 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_101 (d : Fin 4) :
    covariantObservableFierzEntry 1 0 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_102 (d : Fin 4) :
    covariantObservableFierzEntry 1 0 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_103 (d : Fin 4) :
    covariantObservableFierzEntry 1 0 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_110 (d : Fin 4) :
    covariantObservableFierzEntry 1 1 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_111 (d : Fin 4) :
    covariantObservableFierzEntry 1 1 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_112 (d : Fin 4) :
    covariantObservableFierzEntry 1 1 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_113 (d : Fin 4) :
    covariantObservableFierzEntry 1 1 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_120 (d : Fin 4) :
    covariantObservableFierzEntry 1 2 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_121 (d : Fin 4) :
    covariantObservableFierzEntry 1 2 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_122 (d : Fin 4) :
    covariantObservableFierzEntry 1 2 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_123 (d : Fin 4) :
    covariantObservableFierzEntry 1 2 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_130 (d : Fin 4) :
    covariantObservableFierzEntry 1 3 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_131 (d : Fin 4) :
    covariantObservableFierzEntry 1 3 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_132 (d : Fin 4) :
    covariantObservableFierzEntry 1 3 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_133 (d : Fin 4) :
    covariantObservableFierzEntry 1 3 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_200 (d : Fin 4) :
    covariantObservableFierzEntry 2 0 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_201 (d : Fin 4) :
    covariantObservableFierzEntry 2 0 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_202 (d : Fin 4) :
    covariantObservableFierzEntry 2 0 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_203 (d : Fin 4) :
    covariantObservableFierzEntry 2 0 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_210 (d : Fin 4) :
    covariantObservableFierzEntry 2 1 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_211 (d : Fin 4) :
    covariantObservableFierzEntry 2 1 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_212 (d : Fin 4) :
    covariantObservableFierzEntry 2 1 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_213 (d : Fin 4) :
    covariantObservableFierzEntry 2 1 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_220 (d : Fin 4) :
    covariantObservableFierzEntry 2 2 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_221 (d : Fin 4) :
    covariantObservableFierzEntry 2 2 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_222 (d : Fin 4) :
    covariantObservableFierzEntry 2 2 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_223 (d : Fin 4) :
    covariantObservableFierzEntry 2 2 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_230 (d : Fin 4) :
    covariantObservableFierzEntry 2 3 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_231 (d : Fin 4) :
    covariantObservableFierzEntry 2 3 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_232 (d : Fin 4) :
    covariantObservableFierzEntry 2 3 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_233 (d : Fin 4) :
    covariantObservableFierzEntry 2 3 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_300 (d : Fin 4) :
    covariantObservableFierzEntry 3 0 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_301 (d : Fin 4) :
    covariantObservableFierzEntry 3 0 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_302 (d : Fin 4) :
    covariantObservableFierzEntry 3 0 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_303 (d : Fin 4) :
    covariantObservableFierzEntry 3 0 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_310 (d : Fin 4) :
    covariantObservableFierzEntry 3 1 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_311 (d : Fin 4) :
    covariantObservableFierzEntry 3 1 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_312 (d : Fin 4) :
    covariantObservableFierzEntry 3 1 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_313 (d : Fin 4) :
    covariantObservableFierzEntry 3 1 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_320 (d : Fin 4) :
    covariantObservableFierzEntry 3 2 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_321 (d : Fin 4) :
    covariantObservableFierzEntry 3 2 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_322 (d : Fin 4) :
    covariantObservableFierzEntry 3 2 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_323 (d : Fin 4) :
    covariantObservableFierzEntry 3 2 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_330 (d : Fin 4) :
    covariantObservableFierzEntry 3 3 0 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_331 (d : Fin 4) :
    covariantObservableFierzEntry 3 3 1 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_332 (d : Fin 4) :
    covariantObservableFierzEntry 3 3 2 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_333 (d : Fin 4) :
    covariantObservableFierzEntry 3 3 3 d := by
  fin_cases d <;> covariantObservableFierzFinish

private theorem covariant_observable_fierz_00 (c d : Fin 4) :
    covariantObservableFierzEntry 0 0 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_000 d
    | exact covariant_observable_fierz_001 d
    | exact covariant_observable_fierz_002 d
    | exact covariant_observable_fierz_003 d

private theorem covariant_observable_fierz_01 (c d : Fin 4) :
    covariantObservableFierzEntry 0 1 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_010 d
    | exact covariant_observable_fierz_011 d
    | exact covariant_observable_fierz_012 d
    | exact covariant_observable_fierz_013 d

private theorem covariant_observable_fierz_02 (c d : Fin 4) :
    covariantObservableFierzEntry 0 2 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_020 d
    | exact covariant_observable_fierz_021 d
    | exact covariant_observable_fierz_022 d
    | exact covariant_observable_fierz_023 d

private theorem covariant_observable_fierz_03 (c d : Fin 4) :
    covariantObservableFierzEntry 0 3 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_030 d
    | exact covariant_observable_fierz_031 d
    | exact covariant_observable_fierz_032 d
    | exact covariant_observable_fierz_033 d

private theorem covariant_observable_fierz_10 (c d : Fin 4) :
    covariantObservableFierzEntry 1 0 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_100 d
    | exact covariant_observable_fierz_101 d
    | exact covariant_observable_fierz_102 d
    | exact covariant_observable_fierz_103 d

private theorem covariant_observable_fierz_11 (c d : Fin 4) :
    covariantObservableFierzEntry 1 1 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_110 d
    | exact covariant_observable_fierz_111 d
    | exact covariant_observable_fierz_112 d
    | exact covariant_observable_fierz_113 d

private theorem covariant_observable_fierz_12 (c d : Fin 4) :
    covariantObservableFierzEntry 1 2 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_120 d
    | exact covariant_observable_fierz_121 d
    | exact covariant_observable_fierz_122 d
    | exact covariant_observable_fierz_123 d

private theorem covariant_observable_fierz_13 (c d : Fin 4) :
    covariantObservableFierzEntry 1 3 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_130 d
    | exact covariant_observable_fierz_131 d
    | exact covariant_observable_fierz_132 d
    | exact covariant_observable_fierz_133 d

private theorem covariant_observable_fierz_20 (c d : Fin 4) :
    covariantObservableFierzEntry 2 0 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_200 d
    | exact covariant_observable_fierz_201 d
    | exact covariant_observable_fierz_202 d
    | exact covariant_observable_fierz_203 d

private theorem covariant_observable_fierz_21 (c d : Fin 4) :
    covariantObservableFierzEntry 2 1 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_210 d
    | exact covariant_observable_fierz_211 d
    | exact covariant_observable_fierz_212 d
    | exact covariant_observable_fierz_213 d

private theorem covariant_observable_fierz_22 (c d : Fin 4) :
    covariantObservableFierzEntry 2 2 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_220 d
    | exact covariant_observable_fierz_221 d
    | exact covariant_observable_fierz_222 d
    | exact covariant_observable_fierz_223 d

private theorem covariant_observable_fierz_23 (c d : Fin 4) :
    covariantObservableFierzEntry 2 3 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_230 d
    | exact covariant_observable_fierz_231 d
    | exact covariant_observable_fierz_232 d
    | exact covariant_observable_fierz_233 d

private theorem covariant_observable_fierz_30 (c d : Fin 4) :
    covariantObservableFierzEntry 3 0 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_300 d
    | exact covariant_observable_fierz_301 d
    | exact covariant_observable_fierz_302 d
    | exact covariant_observable_fierz_303 d

private theorem covariant_observable_fierz_31 (c d : Fin 4) :
    covariantObservableFierzEntry 3 1 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_310 d
    | exact covariant_observable_fierz_311 d
    | exact covariant_observable_fierz_312 d
    | exact covariant_observable_fierz_313 d

private theorem covariant_observable_fierz_32 (c d : Fin 4) :
    covariantObservableFierzEntry 3 2 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_320 d
    | exact covariant_observable_fierz_321 d
    | exact covariant_observable_fierz_322 d
    | exact covariant_observable_fierz_323 d

private theorem covariant_observable_fierz_33 (c d : Fin 4) :
    covariantObservableFierzEntry 3 3 c d := by
  fin_cases c
  all_goals first
    | exact covariant_observable_fierz_330 d
    | exact covariant_observable_fierz_331 d
    | exact covariant_observable_fierz_332 d
    | exact covariant_observable_fierz_333 d

/-- The Fierz completeness relation for the sixteen matrices generated by the
cubical Clifford root.  The tensor sum runs over all ordered pairs and
therefore carries the conventional factor `1/2`. -/
theorem covariant_observable_fierz_completeness
    (a b c d : Fin 4) :
    standardCell4Basis d a * standardCell4Basis b c =
      covariantObservableSpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          covariantSpinorOperatorEntry covariantObservableGammaFive a b *
            covariantSpinorOperatorEntry covariantObservableGammaFive c d +
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b *
              covariantSpinorOperatorEntry (covariantObservableGammaLower mu) c d) -
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b *
              covariantSpinorOperatorEntry (covariantObservableAxialLower mu) c d) +
          covariantObservableTensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
              covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d) := by
  change covariantObservableFierzEntry a b c d
  fin_cases a <;> fin_cases b
  all_goals first
    | exact covariant_observable_fierz_00 c d | exact covariant_observable_fierz_01 c d
    | exact covariant_observable_fierz_02 c d | exact covariant_observable_fierz_03 c d
    | exact covariant_observable_fierz_10 c d | exact covariant_observable_fierz_11 c d
    | exact covariant_observable_fierz_12 c d | exact covariant_observable_fierz_13 c d
    | exact covariant_observable_fierz_20 c d | exact covariant_observable_fierz_21 c d
    | exact covariant_observable_fierz_22 c d | exact covariant_observable_fierz_23 c d
    | exact covariant_observable_fierz_30 c d | exact covariant_observable_fierz_31 c d
    | exact covariant_observable_fierz_32 c d | exact covariant_observable_fierz_33 c d

/-- Certificate for channel counting, derived normalizations, sigma
antisymmetry, and Fierz completeness. -/
structure BilinearCliffordClosureCertificate : Prop where
  channelCount : Fintype.card CovariantObservableBilinearChannel = 16
  spinorNormalization : covariantObservableSpinorChannelNormalization = (1 / 4 : ℂ)
  tensorNormalization : covariantObservableTensorPairNormalization = (1 / 2 : ℂ)
  gammaFive : CompleteBilinearCertificate
  sigmaDiagonal : ∀ mu z, covariantSpinorSigma mu mu z = 0
  sigmaAntisymmetric : ∀ mu nu z,
    covariantSpinorSigma nu mu z = fun component => -covariantSpinorSigma mu nu z component
  fierzCompleteness : ∀ a b c d,
    standardCell4Basis d a * standardCell4Basis b c =
      covariantObservableSpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          covariantSpinorOperatorEntry covariantObservableGammaFive a b *
            covariantSpinorOperatorEntry covariantObservableGammaFive c d +
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorGamma mu) a b *
              covariantSpinorOperatorEntry (covariantObservableGammaLower mu) c d) -
          (∑ mu : Fin 4,
            covariantSpinorOperatorEntry (covariantObservableAxialUpper mu) a b *
              covariantSpinorOperatorEntry (covariantObservableAxialLower mu) c d) +
          covariantObservableTensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            covariantSpinorOperatorEntry (covariantSpinorSigma mu nu) a b *
              covariantSpinorOperatorEntry (covariantObservableSigmaLower mu nu) c d)

theorem covariant_observable_bilinear_clifford_closure :
    BilinearCliffordClosureCertificate where
  channelCount := covariant_observable_bilinear_channel_count
  spinorNormalization := covariant_observable_spinor_channel_normalization_eq_quarter
  tensorNormalization := covariant_observable_tensor_pair_normalization_eq_half
  gammaFive := complete_bilinears
  sigmaDiagonal := covariant_observable_sigma_diagonal_zero
  sigmaAntisymmetric := covariant_observable_sigma_antisymmetric
  fierzCompleteness := covariant_observable_fierz_completeness

end
end LeanDirac
