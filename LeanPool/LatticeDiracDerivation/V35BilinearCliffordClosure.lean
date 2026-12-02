/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 43859849eb6ed37e16c802fbae3fd50dd731665c.
Upstream source is dual-licensed under MIT or CC0 1.0; used here under MIT.
-/

module

public import LeanPool.LatticeDiracDerivation.V35CompleteBilinears

/-!
# V3.5 Stage 6: sixteen-channel Clifford closure

The five covariant classes contain 1 + 1 + 4 + 4 + 6 channels. The six tensor
labels count the independent antisymmetric components. The matrix-entry
identity sums over both orderings and uses a factor of `1/2`.
-/

@[expose] public section

namespace LeanDirac.V2

noncomputable section

/-- The sixteen scalar, pseudoscalar, vector, axial, and independent tensor
channels. -/
inductive V35BilinearChannel where
  | scalar
  | pseudoscalar
  | vector (mu : Fin 4)
  | axial (mu : Fin 4)
  | tensor (pair : Fin 6)
  deriving DecidableEq, Fintype

/-- Gamma operator with its spatial index lowered in the chosen signature. -/
def v35GammaLower (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  if mu = 0 then v34Gamma mu z else fun component => -v34Gamma mu z component

/-- Axial operator with an upper covariant index. -/
def v35AxialUpper (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  v34Gamma mu (v35GammaFive z)

/-- Axial operator with its covariant index lowered. -/
def v35AxialLower (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  v35GammaLower mu (v35GammaFive z)

/-- Antisymmetric sigma operator with both indices lowered. -/
def v35SigmaLower (mu nu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  if (mu = 0) = (nu = 0) then v34Sigma mu nu z
  else fun component => -v34Sigma mu nu z component

/-- Inverse of the number of complex channels in the derived spinor. -/
def v35SpinorChannelNormalization : ℂ :=
  ((Fintype.card (Fin 4) : ℕ) : ℂ)⁻¹

/-- Inverse of the two orderings of each off-diagonal antisymmetric pair. -/
def v35TensorPairNormalization : ℂ :=
  ((Fintype.card (Fin 2) : ℕ) : ℂ)⁻¹

theorem v35_spinor_channel_normalization_eq_quarter :
    v35SpinorChannelNormalization = (1 / 4 : ℂ) := by
  norm_num [v35SpinorChannelNormalization]

theorem v35_tensor_pair_normalization_eq_half :
    v35TensorPairNormalization = (1 / 2 : ℂ) := by
  norm_num [v35TensorPairNormalization]

theorem v35_bilinear_channel_count : Fintype.card V35BilinearChannel = 16 := by
  decide

theorem v35_sigma_diagonal_zero (mu : Fin 4) (z : CubicalCell4) :
    v34Sigma mu mu z = 0 := by
  funext component
  simp [v34Sigma]

theorem v35_sigma_antisymmetric (mu nu : Fin 4) (z : CubicalCell4) :
    v34Sigma nu mu z = fun component => -v34Sigma mu nu z component := by
  funext component
  simp [v34Sigma]
  ring

/-- One component of the Fierz completeness identity. -/
def v35FierzEntry (a b c d : Fin 4) : Prop :=
    standardCell4Basis d a * standardCell4Basis b c =
      v35SpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          v34OperatorEntry v35GammaFive a b *
            v34OperatorEntry v35GammaFive c d +
          (∑ mu : Fin 4,
            v34OperatorEntry (v34Gamma mu) a b *
              v34OperatorEntry (v35GammaLower mu) c d) -
          (∑ mu : Fin 4,
            v34OperatorEntry (v35AxialUpper mu) a b *
              v34OperatorEntry (v35AxialLower mu) c d) +
          v35TensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            v34OperatorEntry (v34Sigma mu nu) a b *
              v34OperatorEntry (v35SigmaLower mu nu) c d)

private def gammaColumn (mu : Fin 4) : Fin 4 → Fin 4 :=
  match mu with
  | 0 => ![0, 1, 2, 3]
  | 1 => ![3, 2, 1, 0]
  | 2 => ![3, 2, 1, 0]
  | _ => ![2, 3, 0, 1]

private def gammaCoefficient (mu : Fin 4) : Fin 4 → ℂ :=
  match mu with
  | 0 => ![1, 1, -1, -1]
  | 1 => ![1, 1, -1, -1]
  | 2 => ![-Complex.I, Complex.I, Complex.I, -Complex.I]
  | _ => ![1, -1, -1, 1]

private def gammaFiveColumn : Fin 4 → Fin 4 := ![2, 3, 0, 1]

private def gammaSignature (mu : Fin 4) : ℂ := if mu = 0 then 1 else -1

-- Evaluate the inherited monomial operators once, with arbitrary spinor
-- entries. The entry lemmas below reuse these identities for every basis state.
private theorem gamma_apply (mu row : Fin 4) (z : CubicalCell4) :
    v34Gamma mu z row = gammaCoefficient mu row * z (gammaColumn mu row) := by
  fin_cases mu <;> fin_cases row <;>
    simp [v34Gamma, cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      cubicalStandardBeta, cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, gammaColumn, gammaCoefficient]

private theorem gamma_five_apply (row : Fin 4) (z : CubicalCell4) :
    v35GammaFive z row = z (gammaFiveColumn row) := by
  fin_cases row <;>
    simp [v35GammaFive, gamma_apply, gammaColumn, gammaCoefficient,
      gammaFiveColumn, ← mul_assoc]

private theorem gamma_entry (mu a b : Fin 4) :
    v34OperatorEntry (v34Gamma mu) a b =
      gammaCoefficient mu a * standardCell4Basis b (gammaColumn mu a) :=
  gamma_apply mu a (standardCell4Basis b)

private theorem gamma_five_entry (a b : Fin 4) :
    v34OperatorEntry v35GammaFive a b =
      standardCell4Basis b (gammaFiveColumn a) :=
  gamma_five_apply a (standardCell4Basis b)

private theorem gamma_lower_entry (mu a b : Fin 4) :
    v34OperatorEntry (v35GammaLower mu) a b =
      gammaSignature mu * v34OperatorEntry (v34Gamma mu) a b := by
  by_cases timeIndex : mu = 0 <;>
    simp [v34OperatorEntry, v35GammaLower, gammaSignature, timeIndex]

private theorem axial_upper_entry (mu a b : Fin 4) :
    v34OperatorEntry (v35AxialUpper mu) a b =
      gammaCoefficient mu a * standardCell4Basis b (gammaFiveColumn (gammaColumn mu a)) := by
  simp only [v34OperatorEntry, v35AxialUpper, gamma_apply, gamma_five_apply]

private theorem axial_lower_entry (mu a b : Fin 4) :
    v34OperatorEntry (v35AxialLower mu) a b =
      gammaSignature mu * v34OperatorEntry (v35AxialUpper mu) a b := by
  by_cases timeIndex : mu = 0 <;>
    simp [v34OperatorEntry, v35AxialLower, v35AxialUpper, v35GammaLower,
      gammaSignature, timeIndex]

private theorem sigma_entry (mu nu a b : Fin 4) :
    v34OperatorEntry (v34Sigma mu nu) a b =
      (Complex.I / 2) *
        (gammaCoefficient mu a * gammaCoefficient nu (gammaColumn mu a) *
            standardCell4Basis b (gammaColumn nu (gammaColumn mu a)) -
          gammaCoefficient nu a * gammaCoefficient mu (gammaColumn nu a) *
            standardCell4Basis b (gammaColumn mu (gammaColumn nu a))) := by
  simp only [v34OperatorEntry, v34Sigma, gamma_apply, mul_assoc]

private theorem sigma_lower_entry (mu nu a b : Fin 4) :
    v34OperatorEntry (v35SigmaLower mu nu) a b =
      gammaSignature mu * gammaSignature nu * v34OperatorEntry (v34Sigma mu nu) a b := by
  by_cases muTime : mu = 0 <;> by_cases nuTime : nu = 0 <;>
    simp [v34OperatorEntry, v35SigmaLower, gammaSignature, muTime, nuTime]

/-- Discharge a Fierz entry using the proved coordinate formulas. -/
local macro "v35FierzFinish" : tactic =>
  `(tactic|
    simp only [v35FierzEntry, v35_spinor_channel_normalization_eq_quarter,
      v35_tensor_pair_normalization_eq_half, Fin.sum_univ_four, gamma_lower_entry,
      axial_lower_entry, sigma_lower_entry, gamma_entry, gamma_five_entry,
      axial_upper_entry, sigma_entry] <;>
    norm_num [gammaColumn, gammaCoefficient, gammaFiveColumn,
      gammaSignature, standardCell4Basis, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq])

-- The diagonal tensor entries vanish, and reversing both factors preserves
-- their product. The pair normalization then leaves one term per pair.
private theorem tensor_sum_of_pairs (f : Fin 4 → Fin 4 → ℂ)
    (diagonal : ∀ mu, f mu mu = 0) (symmetric : ∀ mu nu, f nu mu = f mu nu) :
    v35TensorPairNormalization * (∑ mu, ∑ nu, f mu nu) =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  simp only [v35_tensor_pair_normalization_eq_half, Fin.sum_univ_four, diagonal]
  rw [symmetric 0 1, symmetric 0 2, symmetric 0 3,
    symmetric 1 2, symmetric 1 3, symmetric 2 3]
  ring

-- Each Clifford operator is monomial on the coordinate basis. With the
-- two output rows fixed, its scalar coefficient and input column are
-- determined. Grouping the resulting products proves all input columns
-- at once.
private theorem fierz_of_rows (a b c d : Fin 4) : v35FierzEntry a b c d := by
  have diagonal (mu : Fin 4) :
      v34OperatorEntry (v34Sigma mu mu) a b *
        v34OperatorEntry (v35SigmaLower mu mu) c d = 0 := by
    simp [v34OperatorEntry, v35_sigma_diagonal_zero]
  have antisymmetric (mu nu row column : Fin 4) :
      v34OperatorEntry (v34Sigma nu mu) row column =
        -v34OperatorEntry (v34Sigma mu nu) row column :=
    congrFun (v35_sigma_antisymmetric mu nu (standardCell4Basis column)) row
  have symmetric (mu nu : Fin 4) :
      v34OperatorEntry (v34Sigma nu mu) a b *
          v34OperatorEntry (v35SigmaLower nu mu) c d =
        v34OperatorEntry (v34Sigma mu nu) a b *
          v34OperatorEntry (v35SigmaLower mu nu) c d := by
    rw [sigma_lower_entry nu mu, sigma_lower_entry mu nu,
      antisymmetric mu nu a b, antisymmetric mu nu c d]
    ring
  unfold v35FierzEntry
  rw [tensor_sum_of_pairs _ diagonal symmetric]
  fin_cases a <;> fin_cases c <;>
    simp only [v35_spinor_channel_normalization_eq_quarter, Fin.sum_univ_four,
      gamma_lower_entry, axial_lower_entry, sigma_lower_entry, gamma_entry, gamma_five_entry,
      axial_upper_entry, sigma_entry] <;>
    norm_num [gammaColumn, gammaCoefficient, gammaFiveColumn, gammaSignature] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

-- Keep one direct coordinate check alongside the shared row proof.
private theorem v35_fierz_000 (d : Fin 4) : v35FierzEntry 0 0 0 d := by
  fin_cases d <;> v35FierzFinish
private theorem v35_fierz_001 (d : Fin 4) : v35FierzEntry 0 0 1 d := by
  exact fierz_of_rows 0 0 1 d
private theorem v35_fierz_002 (d : Fin 4) : v35FierzEntry 0 0 2 d := by
  exact fierz_of_rows 0 0 2 d
private theorem v35_fierz_003 (d : Fin 4) : v35FierzEntry 0 0 3 d := by
  exact fierz_of_rows 0 0 3 d

private theorem v35_fierz_00 (c d : Fin 4) : v35FierzEntry 0 0 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_000 d | exact v35_fierz_001 d
    | exact v35_fierz_002 d | exact v35_fierz_003 d

private theorem v35_fierz_010 (d : Fin 4) : v35FierzEntry 0 1 0 d := by
  exact fierz_of_rows 0 1 0 d
private theorem v35_fierz_011 (d : Fin 4) : v35FierzEntry 0 1 1 d := by
  exact fierz_of_rows 0 1 1 d
private theorem v35_fierz_012 (d : Fin 4) : v35FierzEntry 0 1 2 d := by
  exact fierz_of_rows 0 1 2 d
private theorem v35_fierz_013 (d : Fin 4) : v35FierzEntry 0 1 3 d := by
  exact fierz_of_rows 0 1 3 d

private theorem v35_fierz_01 (c d : Fin 4) : v35FierzEntry 0 1 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_010 d | exact v35_fierz_011 d
    | exact v35_fierz_012 d | exact v35_fierz_013 d

private theorem v35_fierz_020 (d : Fin 4) : v35FierzEntry 0 2 0 d := by
  exact fierz_of_rows 0 2 0 d
private theorem v35_fierz_021 (d : Fin 4) : v35FierzEntry 0 2 1 d := by
  exact fierz_of_rows 0 2 1 d
private theorem v35_fierz_022 (d : Fin 4) : v35FierzEntry 0 2 2 d := by
  exact fierz_of_rows 0 2 2 d
private theorem v35_fierz_023 (d : Fin 4) : v35FierzEntry 0 2 3 d := by
  exact fierz_of_rows 0 2 3 d

private theorem v35_fierz_02 (c d : Fin 4) : v35FierzEntry 0 2 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_020 d | exact v35_fierz_021 d
    | exact v35_fierz_022 d | exact v35_fierz_023 d

private theorem v35_fierz_030 (d : Fin 4) : v35FierzEntry 0 3 0 d := by
  exact fierz_of_rows 0 3 0 d
private theorem v35_fierz_031 (d : Fin 4) : v35FierzEntry 0 3 1 d := by
  exact fierz_of_rows 0 3 1 d
private theorem v35_fierz_032 (d : Fin 4) : v35FierzEntry 0 3 2 d := by
  exact fierz_of_rows 0 3 2 d
private theorem v35_fierz_033 (d : Fin 4) : v35FierzEntry 0 3 3 d := by
  exact fierz_of_rows 0 3 3 d

private theorem v35_fierz_03 (c d : Fin 4) : v35FierzEntry 0 3 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_030 d | exact v35_fierz_031 d
    | exact v35_fierz_032 d | exact v35_fierz_033 d

private theorem v35_fierz_100 (d : Fin 4) : v35FierzEntry 1 0 0 d := by
  exact fierz_of_rows 1 0 0 d
private theorem v35_fierz_101 (d : Fin 4) : v35FierzEntry 1 0 1 d := by
  exact fierz_of_rows 1 0 1 d
private theorem v35_fierz_102 (d : Fin 4) : v35FierzEntry 1 0 2 d := by
  exact fierz_of_rows 1 0 2 d
private theorem v35_fierz_103 (d : Fin 4) : v35FierzEntry 1 0 3 d := by
  exact fierz_of_rows 1 0 3 d

private theorem v35_fierz_10 (c d : Fin 4) : v35FierzEntry 1 0 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_100 d | exact v35_fierz_101 d
    | exact v35_fierz_102 d | exact v35_fierz_103 d

private theorem v35_fierz_110 (d : Fin 4) : v35FierzEntry 1 1 0 d := by
  exact fierz_of_rows 1 1 0 d
private theorem v35_fierz_111 (d : Fin 4) : v35FierzEntry 1 1 1 d := by
  exact fierz_of_rows 1 1 1 d
private theorem v35_fierz_112 (d : Fin 4) : v35FierzEntry 1 1 2 d := by
  exact fierz_of_rows 1 1 2 d
private theorem v35_fierz_113 (d : Fin 4) : v35FierzEntry 1 1 3 d := by
  exact fierz_of_rows 1 1 3 d

private theorem v35_fierz_11 (c d : Fin 4) : v35FierzEntry 1 1 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_110 d | exact v35_fierz_111 d
    | exact v35_fierz_112 d | exact v35_fierz_113 d

private theorem v35_fierz_120 (d : Fin 4) : v35FierzEntry 1 2 0 d := by
  exact fierz_of_rows 1 2 0 d
private theorem v35_fierz_121 (d : Fin 4) : v35FierzEntry 1 2 1 d := by
  exact fierz_of_rows 1 2 1 d
private theorem v35_fierz_122 (d : Fin 4) : v35FierzEntry 1 2 2 d := by
  exact fierz_of_rows 1 2 2 d
private theorem v35_fierz_123 (d : Fin 4) : v35FierzEntry 1 2 3 d := by
  exact fierz_of_rows 1 2 3 d

private theorem v35_fierz_12 (c d : Fin 4) : v35FierzEntry 1 2 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_120 d | exact v35_fierz_121 d
    | exact v35_fierz_122 d | exact v35_fierz_123 d

private theorem v35_fierz_130 (d : Fin 4) : v35FierzEntry 1 3 0 d := by
  exact fierz_of_rows 1 3 0 d
private theorem v35_fierz_131 (d : Fin 4) : v35FierzEntry 1 3 1 d := by
  exact fierz_of_rows 1 3 1 d
private theorem v35_fierz_132 (d : Fin 4) : v35FierzEntry 1 3 2 d := by
  exact fierz_of_rows 1 3 2 d
private theorem v35_fierz_133 (d : Fin 4) : v35FierzEntry 1 3 3 d := by
  exact fierz_of_rows 1 3 3 d

private theorem v35_fierz_13 (c d : Fin 4) : v35FierzEntry 1 3 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_130 d | exact v35_fierz_131 d
    | exact v35_fierz_132 d | exact v35_fierz_133 d

private theorem v35_fierz_200 (d : Fin 4) : v35FierzEntry 2 0 0 d := by
  exact fierz_of_rows 2 0 0 d
private theorem v35_fierz_201 (d : Fin 4) : v35FierzEntry 2 0 1 d := by
  exact fierz_of_rows 2 0 1 d
private theorem v35_fierz_202 (d : Fin 4) : v35FierzEntry 2 0 2 d := by
  exact fierz_of_rows 2 0 2 d
private theorem v35_fierz_203 (d : Fin 4) : v35FierzEntry 2 0 3 d := by
  exact fierz_of_rows 2 0 3 d

private theorem v35_fierz_20 (c d : Fin 4) : v35FierzEntry 2 0 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_200 d | exact v35_fierz_201 d
    | exact v35_fierz_202 d | exact v35_fierz_203 d

private theorem v35_fierz_210 (d : Fin 4) : v35FierzEntry 2 1 0 d := by
  exact fierz_of_rows 2 1 0 d
private theorem v35_fierz_211 (d : Fin 4) : v35FierzEntry 2 1 1 d := by
  exact fierz_of_rows 2 1 1 d
private theorem v35_fierz_212 (d : Fin 4) : v35FierzEntry 2 1 2 d := by
  exact fierz_of_rows 2 1 2 d
private theorem v35_fierz_213 (d : Fin 4) : v35FierzEntry 2 1 3 d := by
  exact fierz_of_rows 2 1 3 d

private theorem v35_fierz_21 (c d : Fin 4) : v35FierzEntry 2 1 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_210 d | exact v35_fierz_211 d
    | exact v35_fierz_212 d | exact v35_fierz_213 d

private theorem v35_fierz_220 (d : Fin 4) : v35FierzEntry 2 2 0 d := by
  exact fierz_of_rows 2 2 0 d
private theorem v35_fierz_221 (d : Fin 4) : v35FierzEntry 2 2 1 d := by
  exact fierz_of_rows 2 2 1 d
private theorem v35_fierz_222 (d : Fin 4) : v35FierzEntry 2 2 2 d := by
  exact fierz_of_rows 2 2 2 d
private theorem v35_fierz_223 (d : Fin 4) : v35FierzEntry 2 2 3 d := by
  exact fierz_of_rows 2 2 3 d

private theorem v35_fierz_22 (c d : Fin 4) : v35FierzEntry 2 2 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_220 d | exact v35_fierz_221 d
    | exact v35_fierz_222 d | exact v35_fierz_223 d

private theorem v35_fierz_230 (d : Fin 4) : v35FierzEntry 2 3 0 d := by
  exact fierz_of_rows 2 3 0 d
private theorem v35_fierz_231 (d : Fin 4) : v35FierzEntry 2 3 1 d := by
  exact fierz_of_rows 2 3 1 d
private theorem v35_fierz_232 (d : Fin 4) : v35FierzEntry 2 3 2 d := by
  exact fierz_of_rows 2 3 2 d
private theorem v35_fierz_233 (d : Fin 4) : v35FierzEntry 2 3 3 d := by
  exact fierz_of_rows 2 3 3 d

private theorem v35_fierz_23 (c d : Fin 4) : v35FierzEntry 2 3 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_230 d | exact v35_fierz_231 d
    | exact v35_fierz_232 d | exact v35_fierz_233 d

private theorem v35_fierz_300 (d : Fin 4) : v35FierzEntry 3 0 0 d := by
  exact fierz_of_rows 3 0 0 d
private theorem v35_fierz_301 (d : Fin 4) : v35FierzEntry 3 0 1 d := by
  exact fierz_of_rows 3 0 1 d
private theorem v35_fierz_302 (d : Fin 4) : v35FierzEntry 3 0 2 d := by
  exact fierz_of_rows 3 0 2 d
private theorem v35_fierz_303 (d : Fin 4) : v35FierzEntry 3 0 3 d := by
  exact fierz_of_rows 3 0 3 d

private theorem v35_fierz_30 (c d : Fin 4) : v35FierzEntry 3 0 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_300 d | exact v35_fierz_301 d
    | exact v35_fierz_302 d | exact v35_fierz_303 d

private theorem v35_fierz_310 (d : Fin 4) : v35FierzEntry 3 1 0 d := by
  exact fierz_of_rows 3 1 0 d
private theorem v35_fierz_311 (d : Fin 4) : v35FierzEntry 3 1 1 d := by
  exact fierz_of_rows 3 1 1 d
private theorem v35_fierz_312 (d : Fin 4) : v35FierzEntry 3 1 2 d := by
  exact fierz_of_rows 3 1 2 d
private theorem v35_fierz_313 (d : Fin 4) : v35FierzEntry 3 1 3 d := by
  exact fierz_of_rows 3 1 3 d

private theorem v35_fierz_31 (c d : Fin 4) : v35FierzEntry 3 1 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_310 d | exact v35_fierz_311 d
    | exact v35_fierz_312 d | exact v35_fierz_313 d

private theorem v35_fierz_320 (d : Fin 4) : v35FierzEntry 3 2 0 d := by
  exact fierz_of_rows 3 2 0 d
private theorem v35_fierz_321 (d : Fin 4) : v35FierzEntry 3 2 1 d := by
  exact fierz_of_rows 3 2 1 d
private theorem v35_fierz_322 (d : Fin 4) : v35FierzEntry 3 2 2 d := by
  exact fierz_of_rows 3 2 2 d
private theorem v35_fierz_323 (d : Fin 4) : v35FierzEntry 3 2 3 d := by
  exact fierz_of_rows 3 2 3 d

private theorem v35_fierz_32 (c d : Fin 4) : v35FierzEntry 3 2 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_320 d | exact v35_fierz_321 d
    | exact v35_fierz_322 d | exact v35_fierz_323 d

private theorem v35_fierz_330 (d : Fin 4) : v35FierzEntry 3 3 0 d := by
  exact fierz_of_rows 3 3 0 d
private theorem v35_fierz_331 (d : Fin 4) : v35FierzEntry 3 3 1 d := by
  exact fierz_of_rows 3 3 1 d
private theorem v35_fierz_332 (d : Fin 4) : v35FierzEntry 3 3 2 d := by
  exact fierz_of_rows 3 3 2 d
private theorem v35_fierz_333 (d : Fin 4) : v35FierzEntry 3 3 3 d := by
  exact fierz_of_rows 3 3 3 d

private theorem v35_fierz_33 (c d : Fin 4) : v35FierzEntry 3 3 c d := by
  fin_cases c
  all_goals first
    | exact v35_fierz_330 d | exact v35_fierz_331 d
    | exact v35_fierz_332 d | exact v35_fierz_333 d


/-- The Fierz completeness relation for the sixteen matrices generated by the
cubical Clifford root.  The tensor sum runs over all ordered pairs and
therefore carries the conventional factor `1/2`. -/
theorem v35_fierz_completeness
    (a b c d : Fin 4) :
    standardCell4Basis d a * standardCell4Basis b c =
      v35SpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          v34OperatorEntry v35GammaFive a b *
            v34OperatorEntry v35GammaFive c d +
          (∑ mu : Fin 4,
            v34OperatorEntry (v34Gamma mu) a b *
              v34OperatorEntry (v35GammaLower mu) c d) -
          (∑ mu : Fin 4,
            v34OperatorEntry (v35AxialUpper mu) a b *
              v34OperatorEntry (v35AxialLower mu) c d) +
          v35TensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            v34OperatorEntry (v34Sigma mu nu) a b *
              v34OperatorEntry (v35SigmaLower mu nu) c d) := by
  change v35FierzEntry a b c d
  fin_cases a <;> fin_cases b
  all_goals first
    | exact v35_fierz_00 c d | exact v35_fierz_01 c d
    | exact v35_fierz_02 c d | exact v35_fierz_03 c d
    | exact v35_fierz_10 c d | exact v35_fierz_11 c d
    | exact v35_fierz_12 c d | exact v35_fierz_13 c d
    | exact v35_fierz_20 c d | exact v35_fierz_21 c d
    | exact v35_fierz_22 c d | exact v35_fierz_23 c d
    | exact v35_fierz_30 c d | exact v35_fierz_31 c d
    | exact v35_fierz_32 c d | exact v35_fierz_33 c d

/-- Close a Fierz matrix-entry goal using the public completeness theorem. -/
macro "v35FierzFinish" : tactic =>
  `(tactic| exact v35_fierz_completeness _ _ _ _)

/-- Certificate for channel counting, derived normalizations, sigma
antisymmetry, and Fierz completeness. -/
structure V35BilinearCliffordClosureCertificate : Prop where
  channelCount : Fintype.card V35BilinearChannel = 16
  spinorNormalization : v35SpinorChannelNormalization = (1 / 4 : ℂ)
  tensorNormalization : v35TensorPairNormalization = (1 / 2 : ℂ)
  gammaFive : V35CompleteBilinearCertificate
  sigmaDiagonal : ∀ mu z, v34Sigma mu mu z = 0
  sigmaAntisymmetric : ∀ mu nu z,
    v34Sigma nu mu z = fun component => -v34Sigma mu nu z component
  fierzCompleteness : ∀ a b c d,
    standardCell4Basis d a * standardCell4Basis b c =
      v35SpinorChannelNormalization *
        (standardCell4Basis b a * standardCell4Basis d c +
          v34OperatorEntry v35GammaFive a b *
            v34OperatorEntry v35GammaFive c d +
          (∑ mu : Fin 4,
            v34OperatorEntry (v34Gamma mu) a b *
              v34OperatorEntry (v35GammaLower mu) c d) -
          (∑ mu : Fin 4,
            v34OperatorEntry (v35AxialUpper mu) a b *
              v34OperatorEntry (v35AxialLower mu) c d) +
          v35TensorPairNormalization * ∑ mu : Fin 4, ∑ nu : Fin 4,
            v34OperatorEntry (v34Sigma mu nu) a b *
              v34OperatorEntry (v35SigmaLower mu nu) c d)

theorem v35_bilinear_clifford_closure :
    V35BilinearCliffordClosureCertificate where
  channelCount := v35_bilinear_channel_count
  spinorNormalization := v35_spinor_channel_normalization_eq_quarter
  tensorNormalization := v35_tensor_pair_normalization_eq_half
  gammaFive := v35_complete_bilinears
  sigmaDiagonal := v35_sigma_diagonal_zero
  sigmaAntisymmetric := v35_sigma_antisymmetric
  fierzCompleteness := v35_fierz_completeness

end
end LeanDirac.V2
