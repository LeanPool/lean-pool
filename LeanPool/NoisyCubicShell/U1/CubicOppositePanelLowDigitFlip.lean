/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelNativeHaar
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelLowDigitPolynomial
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Cubic Opposite Panel Low Digit Flip -/

@[expose] public section

namespace U1.Chi

open Submodule OppositePanelPolynomial
noncomputable section

local notation "x" => primeLabel CubicPrime.x
local notation "y" => primeLabel CubicPrime.y
local notation "zLabel" => primeLabel CubicPrime.z

private theorem mapTangent (i j : ℕ) :
    algebraMap BinaryPoly RF (tangent i j) = x ^ i * y ^ j :=
  by
  rw [tangent, map_mul, map_pow, map_pow]
  rfl

private theorem unclearCenter (R : ℕ) :
    oppositePanelUnclear R (tangent R R * key R) = oppositePanelRatio ^ R :=
  by
  have hkey : algebraMap BinaryPoly RF (key R) = zLabel ^ R :=
    by
    rw [key, map_pow]
    rfl
  rw [oppositePanelUnclear_apply, map_mul, mapTangent, hkey, ← mul_pow,
    show 2 * R = R + R by omega, pow_add, oppositePanelRatio, div_pow]
  have hxy := mul_ne_zero (primeLabel_ne_zero .x) (primeLabel_ne_zero .y)
  field_simp

private theorem unclearLower (R : ℕ) (i j : Fin (2 * R + 1)) :
    oppositePanelUnclear R (tangent (2 * R - i.val) (2 * R - j.val)) =
      oppositePanelNormalizedLabel R (lowerPanelSite R i j) :=
  by
  have hi : i.val ≤ 2 * R := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ 2 * R := Nat.le_of_lt_succ j.isLt
  have hx := primeLabel_ne_zero .x
  have hy := primeLabel_ne_zero .y
  rw [oppositePanelUnclear_apply, mapTangent, lowerPanelNormalizedLabel, pow_sub₀ _ hx hi,
    pow_sub₀ _ hy hj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow]
  field_simp

/-- A rational-function character flips the normalized center, vanishes on the
entire actual upper span and vanishes on lower readings beyond offset sum
twice the lowest nonzero binary place. -/
theorem exists_oppositePanel_lowDigitFlip (R h r : ℕ) (hR : R = 2 ^ h * r) (hr : Odd r) :
    ∃ l : RF →ₗ[F₂] F₂,
      l (oppositePanelRatio ^ R) = 1 ∧
        (∀ p ∈ upperPanelSpan R, l p = 0) ∧
          ∀ i j : Fin (2 * R + 1),
            2 * 2 ^ h < i.val + j.val →
              l (oppositePanelNormalizedLabel R (lowerPanelSite R i j)) = 0 :=
  by
  have hrpos : 0 < r := by obtain ⟨a, rfl⟩ := hr; omega
  let clear := oppositePanelUnclear R
  let toRat := LinearEquiv.ofInjective clear (oppositePanelUnclear_injective R)
  obtain ⟨coeff, hcoeff⟩ :=
    ((lowDigitCoefficients R (2 ^ h)).comp toRat.symm.toLinearMap).exists_extend
  have hread (q : BinaryPoly) : coeff (clear q) = lowDigitCoefficients R (2 ^ h) q :=
    by
    have h := LinearMap.congr_fun hcoeff (toRat q)
    simpa [toRat] using h
  let f : LowerPanelDual R := coeff.comp (lowerPanelSpan R).subtype
  have hkey : f (lowerPanelKey R) = (0 : UpperPanelDual R) (upperPanelKey R) :=
    by
    change coeff (oppositePanelRatio ^ (2 * R)) = 0
    rw [← oppositePanelUnclear_key, show oppositePanelUnclear R = clear from rfl, hread]
    simpa only [hR] using lowDigitCoefficients_key h r hr
  let joined := (oppositePanelDualEquiv R).symm ⟨(f, 0), hkey⟩
  have hjoined : oppositePanelDualRestrict R joined = (f, 0) :=
    congrArg Subtype.val ((oppositePanelDualEquiv R).apply_symm_apply ⟨(f, 0), hkey⟩)
  obtain ⟨l, hl⟩ := joined.exists_extend
  have hleft (p : lowerPanelSpan R) : l p.val = coeff p.val := by
    calc
      l p.val = joined (lowerIntoPanels R p) := LinearMap.congr_fun hl (lowerIntoPanels R p)
      _ = coeff p.val := congrArg (fun g => g.1 p) hjoined
  have hright (p : upperPanelSpan R) : l p.val = 0 := by
    calc
      l p.val = joined (upperIntoPanels R p) := LinearMap.congr_fun hl (upperIntoPanels R p)
      _ = 0 := congrArg (fun g => g.2 p) hjoined
  refine ⟨l, ?_, fun p hp => hright ⟨p, hp⟩, ?_⟩
  · have hmem : oppositePanelRatio ^ R ∈ lowerPanelSpan R :=
      centerPanelNormalizedLabel R ▸ centerPanelNormalizedLabel_mem_lowerPanelSpan R
    rw [hleft ⟨_, hmem⟩]
    change coeff (oppositePanelRatio ^ R) = 1
    rw [← unclearCenter R, show oppositePanelUnclear R = clear from rfl, hread]
    simpa only [hR] using lowDigitCoefficients_center h r hrpos
  · intro i j hij
    have hmem : oppositePanelNormalizedLabel R (lowerPanelSite R i j) ∈ lowerPanelSpan R :=
      subset_span (Set.mem_range_self (i, j))
    rw [hleft ⟨_, hmem⟩]
    change coeff (oppositePanelNormalizedLabel R (lowerPanelSite R i j)) = 0
    rw [← unclearLower R i j, show oppositePanelUnclear R = clear from rfl, hread]
    exact
      lowDigitCoefficients_lower R (2 ^ h) i.val j.val (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) hij

private theorem flipCard_le (R b : ℕ) (l : RF →ₗ[F₂] F₂)
    (hu : ∀ i j : Fin (2 * R + 1), l (siteM (upperPanelSite R i j)) = 0)
    (hl :
      ∀ i j : Fin (2 * R + 1), 2 * b < i.val + j.val → l (siteM (lowerPanelSite R i j)) = 0) :
    (Finset.univ.filter (fun i => l (siteM (oppositePanelNativeSite R i)) ≠ 0)).card ≤
      (2 * b + 1) ^ 2 :=
  by
  let changed := Finset.univ.filter (fun i => l (siteM (oppositePanelNativeSite R i)) ≠ 0)
  let box := (Finset.range (2 * b + 1)) ×ˢ (Finset.range (2 * b + 1))
  have hpos (i : OppositePanelIndex R ⊕ OppositePanelIndex R) (hi : i ∈ changed) :
    ∃ j : OppositePanelIndex R, i = Sum.inl j ∧ j.1.val + j.2.val ≤ 2 * b :=
    by
    have hne := (Finset.mem_filter.mp hi).2
    rcases i with j | j
    · refine ⟨j, rfl, Nat.le_of_not_gt fun hfar => hne ?_⟩
      exact hl j.1 j.2 hfar
    · exact (hne (hu j.1 j.2)).elim
  let position : OppositePanelIndex R ⊕ OppositePanelIndex R → ℕ × ℕ :=
    Sum.elim (fun i => (i.1.val, i.2.val)) fun _ => (0, 0)
  have hcard : changed.card ≤ box.card :=
    by
    apply Finset.card_le_card_of_injOn position
    · intro i hi
      obtain ⟨⟨j, k⟩, rfl, hjk⟩ := hpos i hi
      change j.val + k.val ≤ 2 * b at hjk
      change (j.val, k.val) ∈ box
      exact
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · intro i hi j hj heq
      obtain ⟨⟨a, b⟩, rfl, _⟩ := hpos i hi
      obtain ⟨⟨c, d⟩, rfl, _⟩ := hpos j hj
      change (a.val, b.val) = (c.val, d.val) at heq
      exact
        congrArg Sum.inl
          (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq)))
  simpa [box, pow_two] using hcard

/-- The actual finite clean-word flip, on the original site labels and original
center. The number of changed readings is bounded on the literal two-panel
index set. -/
theorem exists_oppositePanel_native_lowDigitFlip (R h r : ℕ) (hR : R = 2 ^ h * r)
    (hr : Odd r) :
    ∃ l : RF →ₗ[F₂] F₂,
      l 1 = 1 ∧
        (∀ i j : Fin (2 * R + 1), l (siteM (upperPanelSite R i j)) = 0) ∧
          (∀ i j : Fin (2 * R + 1),
              2 * 2 ^ h < i.val + j.val → l (siteM (lowerPanelSite R i j)) = 0) ∧
            (Finset.univ.filter (fun i => l (siteM (oppositePanelNativeSite R i)) ≠ 0)).card ≤
              (2 * 2 ^ h + 1) ^ 2 :=
  by
  obtain ⟨l, hcenter, hupper, hlower⟩ := exists_oppositePanel_lowDigitFlip R h r hR hr
  let native := l.comp (oppositePanelNormalization R).toLinearMap
  have hnativeCenter : native 1 = 1 :=
    by
    change l (oppositePanelNormalization R 1) = 1
    rw [oppositePanelNormalization_center, centerPanelNormalizedLabel, hcenter]
  have hnativeUpper (i j : Fin (2 * R + 1)) : native (siteM (upperPanelSite R i j)) = 0 :=
    hupper _ (subset_span (Set.mem_range_self (i, j)))
  have hnativeLower (i j : Fin (2 * R + 1)) (hij : 2 * 2 ^ h < i.val + j.val) :
    native (siteM (lowerPanelSite R i j)) = 0 := hlower i j hij
  exact
    ⟨native, hnativeCenter, hnativeUpper, hnativeLower,
      flipCard_le R (2 ^ h) native hnativeUpper hnativeLower⟩

/-- The lowest nonzero binary place at any positive natural radius is the
power of two specified by the native natural multiplicity. -/
theorem oppositePanel_radius_odd_factor (R : ℕ) (hR : 0 < R) :
    ∃ r : ℕ, R = 2 ^ multiplicity 2 R * r ∧ Odd r :=
  by
  obtain ⟨r, hr⟩ := (multiplicity_dvd_iff_le (p := 2) hR.ne').mpr (le_refl (multiplicity 2 R))
  refine ⟨r, hr, Nat.not_even_iff_odd.mp fun he => ?_⟩
  obtain ⟨s, hs⟩ := he.two_dvd
  apply pow_succ_multiplicity_not_dvd (p := 2) hR.ne'
  refine ⟨s, hr.trans ?_⟩
  rw [hs, pow_succ, mul_assoc]

/-- The finite native flip exists for every positive radius, with its support
bound expressed directly in terms of the lowest nonzero binary place. -/
theorem exists_oppositePanel_native_lowDigitFlip_of_pos (R : ℕ) (hR : 0 < R) :
    ∃ l : RF →ₗ[F₂] F₂,
      l 1 = 1 ∧
        (∀ i j : Fin (2 * R + 1), l (siteM (upperPanelSite R i j)) = 0) ∧
          (∀ i j : Fin (2 * R + 1),
              2 * 2 ^ multiplicity 2 R < i.val + j.val →
                l (siteM (lowerPanelSite R i j)) = 0) ∧
            (Finset.univ.filter (fun i => l (siteM (oppositePanelNativeSite R i)) ≠ 0)).card ≤
              (2 * 2 ^ multiplicity 2 R + 1) ^ 2 :=
  by
  obtain ⟨r, hfactor, hr⟩ := oppositePanel_radius_odd_factor R hR
  exact exists_oppositePanel_native_lowDigitFlip R (multiplicity 2 R) r hfactor hr

end
end U1.Chi
