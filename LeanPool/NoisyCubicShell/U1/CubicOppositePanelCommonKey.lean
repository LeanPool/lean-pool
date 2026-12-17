/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelLabels

/-! # Cubic Opposite Panel Common Key -/

@[expose] public section

namespace U1.Chi
open Polynomial Submodule
noncomputable section

local notation "x" => primeLabel CubicPrime.x
local notation "y" => primeLabel CubicPrime.y
local notation "z" => primeLabel CubicPrime.z

/-- Both physical spans use the actual native site labels and the same corner normalization.
-/
def lowerPanelSpan (R : ℕ) : Submodule (ZMod 2) RF :=
  span (ZMod 2)
    (Set.range
      (fun i : OppositePanelIndex R =>
        oppositePanelNormalizedLabel R (lowerPanelSite R i.1 i.2)))

/-- Normalized upper-panel span in the same ambient rational-function field. -/
def upperPanelSpan (R : ℕ) : Submodule (ZMod 2) RF :=
  span (ZMod 2)
    (Set.range
      (fun i : OppositePanelIndex R =>
        oppositePanelNormalizedLabel R (upperPanelSite R i.1 i.2)))

/-- The polynomial embedding followed by division by the common clearing factor. -/
def oppositePanelUnclear (R : ℕ) : BinaryPoly →ₗ[ZMod 2] RF :=
  (LinearMap.mulLeft (ZMod 2) (((x * y) ^ (2 * R))⁻¹)).comp
    (IsScalarTower.toAlgHom (ZMod 2) BinaryPoly RF).toLinearMap

theorem oppositePanelUnclear_apply (R : ℕ) (q : BinaryPoly) :
    oppositePanelUnclear R q = ((x * y) ^ (2 * R))⁻¹ * algebraMap BinaryPoly RF q :=
  rfl

theorem oppositePanelUnclear_injective (R : ℕ) :
    Function.Injective (oppositePanelUnclear R) :=
  by
  intro p q h
  rw [oppositePanelUnclear_apply, oppositePanelUnclear_apply] at h
  exact
    RatFunc.algebraMap_injective (ZMod 2)
      (mul_left_cancel₀
        (inv_ne_zero
          (pow_ne_zero _ (mul_ne_zero (primeLabel_ne_zero .x) (primeLabel_ne_zero .y))))
        h)

private theorem algebraMap_tangent (i j : ℕ) :
    algebraMap BinaryPoly RF (OppositePanelPolynomial.tangent i j) = x ^ i * y ^ j :=
  by
  unfold OppositePanelPolynomial.tangent
  rw [map_mul, map_pow, map_pow]
  rfl

private theorem algebraMap_key (N : ℕ) :
    algebraMap BinaryPoly RF (OppositePanelPolynomial.key N) = z ^ N :=
  by
  rw [OppositePanelPolynomial.key, map_pow]
  rfl

private theorem unclear_tangent (R : ℕ) (i j : Fin (2 * R + 1)) :
    oppositePanelUnclear R (OppositePanelPolynomial.tangent (2 * R - i.val) (2 * R - j.val)) =
      oppositePanelNormalizedLabel R (lowerPanelSite R i j) :=
  by
  have hi : i.val ≤ 2 * R := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ 2 * R := Nat.le_of_lt_succ j.isLt
  have hx := primeLabel_ne_zero .x
  have hy := primeLabel_ne_zero .y
  rw [oppositePanelUnclear_apply, algebraMap_tangent, lowerPanelNormalizedLabel,
    pow_sub₀ _ hx hi, pow_sub₀ _ hy hj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    mul_pow]
  field_simp

theorem oppositePanelUnclear_key (R : ℕ) :
    oppositePanelUnclear R (OppositePanelPolynomial.key (2 * R)) =
      oppositePanelRatio ^ (2 * R) :=
  by
  rw [oppositePanelUnclear_apply, algebraMap_key, oppositePanelRatio, div_pow, div_eq_mul_inv,
    mul_comm]

private theorem unclear_key_mul_tangent (R : ℕ) (i j : Fin (2 * R + 1)) :
    oppositePanelUnclear R
        (OppositePanelPolynomial.key (2 * R) * OppositePanelPolynomial.tangent i.val j.val) =
      oppositePanelNormalizedLabel R (upperPanelSite R i j) :=
  by
  rw [oppositePanelUnclear_apply, map_mul, algebraMap_tangent, ← mul_assoc, ←
    oppositePanelUnclear_apply, oppositePanelUnclear_key, upperPanelNormalizedLabel,
    mul_assoc]

/-- Clearing the lower panel gives the donor's full polynomial tangent span. -/
theorem lowerPanelSpan_cleared (R : ℕ) :
    lowerPanelSpan R = (OppositePanelPolynomial.lower (2 * R)).map (oppositePanelUnclear R) :=
  by
  unfold lowerPanelSpan OppositePanelPolynomial.lower
  rw [map_span]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact
      ⟨_, ⟨2 * R - i.val, Nat.sub_le .., 2 * R - j.val, Nat.sub_le .., rfl⟩,
        unclear_tangent R i j⟩
  · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩
    let i' : Fin (2 * R + 1) := ⟨2 * R - i, Nat.lt_succ_of_le (Nat.sub_le ..)⟩
    let j' : Fin (2 * R + 1) := ⟨2 * R - j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩
    refine ⟨(i', j'), ?_⟩
    change oppositePanelNormalizedLabel R (lowerPanelSite R i' j') = _
    rw [← unclear_tangent]
    simp only [i', j', Nat.sub_sub_self hi, Nat.sub_sub_self hj]

/-- Clearing the upper panel gives z^(2R) times the same full tangent span. -/
theorem upperPanelSpan_cleared (R : ℕ) :
    upperPanelSpan R = (OppositePanelPolynomial.upper (2 * R)).map (oppositePanelUnclear R) :=
  by
  unfold upperPanelSpan OppositePanelPolynomial.upper
  rw [map_span]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact
      ⟨_, ⟨_, ⟨i.val, Nat.le_of_lt_succ i.isLt, j.val, Nat.le_of_lt_succ j.isLt, rfl⟩, rfl⟩,
        unclear_key_mul_tangent R i j⟩
  · rintro ⟨_, ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩, rfl⟩
    exact
      ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩),
        (unclear_key_mul_tangent R ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩).symm⟩

/-- The actual physical panels share exactly the one-dimensional span of g^(2R). -/
theorem oppositePanel_common_key (R : ℕ) :
    lowerPanelSpan R ⊓ upperPanelSpan R = span (ZMod 2) {oppositePanelRatio ^ (2 * R)} := by
  rw [lowerPanelSpan_cleared, upperPanelSpan_cleared, ←
    Submodule.map_inf _ (oppositePanelUnclear_injective R),
    OppositePanelPolynomial.common_key, map_span, Set.image_singleton,
    oppositePanelUnclear_key]

theorem oppositePanel_common_key_finrank (R : ℕ) :
    Module.finrank (ZMod 2) ↥(lowerPanelSpan R ⊓ upperPanelSpan R) = 1 :=
  by
  rw [oppositePanel_common_key]
  exact finrank_span_singleton (pow_ne_zero _ oppositePanelRatio_ne_zero)

/-- The key is the clean label at the actual southwest corner of the upper panel. -/
theorem upperPanelCornerNormalizedLabel (R : ℕ) :
    oppositePanelNormalizedLabel R (upperPanelSite R 0 0) = oppositePanelRatio ^ (2 * R) :=
  by
  rw [upperPanelNormalizedLabel]
  simp

private theorem tangent_natDegree_le (i j : ℕ) :
    (OppositePanelPolynomial.tangent i j).natDegree ≤ i + j :=
  by
  unfold OppositePanelPolynomial.tangent
  exact natDegree_mul_le.trans (by simp)

private theorem unclear_center (R : ℕ) :
    oppositePanelUnclear R
        (OppositePanelPolynomial.tangent R R * OppositePanelPolynomial.key R) =
      oppositePanelNormalizedLabel R 0 :=
  by
  rw [centerPanelNormalizedLabel, oppositePanelUnclear_apply, map_mul, algebraMap_tangent,
    algebraMap_key, ← mul_pow, show 2 * R = R + R by omega, pow_add, oppositePanelRatio,
    div_pow]
  have hxy := mul_ne_zero (primeLabel_ne_zero .x) (primeLabel_ne_zero .y)
  field_simp

/-- The actual normalized center belongs to the normalized lower-panel span. -/
theorem centerPanelNormalizedLabel_mem_lowerPanelSpan (R : ℕ) :
    oppositePanelNormalizedLabel R 0 ∈ lowerPanelSpan R :=
  by
  rw [lowerPanelSpan_cleared, ← unclear_center]
  apply mem_map_of_mem
  rw [OppositePanelPolynomial.lower_span, mem_degreeLE, ← natDegree_le_iff_degree_le]
  have h :=
    natDegree_mul_le (p := OppositePanelPolynomial.tangent R R) (q :=
      OppositePanelPolynomial.key R)
  rw [OppositePanelPolynomial.key_degree] at h
  have htan := tangent_natDegree_le R R
  omega

/-- A lower-panel position other than its northeast corner. -/
abbrev PuncturedLowerPanelIndex (R : ℕ) :=
  { i : OppositePanelIndex R // 0 < i.1.val + i.2.val }

/-- Span of the actual normalized lower readings with the northeast corner removed. -/
def puncturedLowerPanelSpan (R : ℕ) : Submodule (ZMod 2) RF :=
  span (ZMod 2)
    (Set.range
      (fun i : PuncturedLowerPanelIndex R =>
        oppositePanelNormalizedLabel R (lowerPanelSite R i.val.1 i.val.2)))

/-- The one shared key is linearly independent of the punctured lower readings. -/
theorem oppositePanel_key_notMem_puncturedLowerPanelSpan (R : ℕ) (hR : 0 < R) :
    oppositePanelRatio ^ (2 * R) ∉ puncturedLowerPanelSpan R :=
  by
  let D := degreeLE (ZMod 2) (↑(2 * (2 * R) - 1 : ℕ) : WithBot ℕ)
  have hle : puncturedLowerPanelSpan R ≤ D.map (oppositePanelUnclear R) :=
    by
    apply span_le.mpr
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    change 0 < i.val + j.val at hij
    change
      oppositePanelNormalizedLabel R (lowerPanelSite R i j) ∈ D.map (oppositePanelUnclear R)
    rw [← unclear_tangent]
    apply mem_map_of_mem
    change _ ∈ degreeLE (ZMod 2) (↑(2 * (2 * R) - 1 : ℕ) : WithBot ℕ)
    rw [mem_degreeLE, ← natDegree_le_iff_degree_le]
    have hi := i.isLt
    have hj := j.isLt
    have hdeg := tangent_natDegree_le (2 * R - i.val) (2 * R - j.val)
    omega
  intro hmem
  have hmap := hle hmem
  rw [← oppositePanelUnclear_key] at hmap
  obtain ⟨p, hp, heq⟩ := hmap
  have hpkey : p = OppositePanelPolynomial.key (2 * R) := oppositePanelUnclear_injective R heq
  subst p
  change _ ∈ degreeLE (ZMod 2) (↑(2 * (2 * R) - 1 : ℕ) : WithBot ℕ) at hp
  rw [mem_degreeLE, ← natDegree_le_iff_degree_le, OppositePanelPolynomial.key_degree] at hp
  omega

end
end U1.Chi
