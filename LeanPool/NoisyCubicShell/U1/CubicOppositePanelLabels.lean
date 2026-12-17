/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel
public import LeanPool.NoisyCubicShell.U1.CubicPrimeValuations
public import LeanPool.NoisyCubicShell.U1.CubicGroundParity
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelPolynomial

/-! # Cubic Opposite Panel Labels -/

@[expose] public section

namespace U1.Chi
open Submodule
noncomputable section

/-- The lower northeast corner used to normalize all three label families. -/
def lowerPanelCorner (R : ℕ) : Site :=
  (R, R, -(R : ℤ))

/-- The coordinate description of the two literal panels in the integer cube. -/
def IsZPanelSite (R : ℕ) (z : ℤ) (p : Site) : Prop :=
  -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ R ∧ p.2.2 = z

theorem range_lowerPanelSite (R : ℕ) :
    Set.range (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2) =
      {p | IsZPanelSite R (-(R : ℤ)) p} :=
  by
  ext p
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    have hi := i.isLt
    have hj := j.isLt
    change IsZPanelSite R (-(R : ℤ)) (lowerPanelSite R i j)
    exact
      ⟨by dsimp [lowerPanelSite]; omega, by dsimp [lowerPanelSite]; omega, by
        dsimp [lowerPanelSite]; omega, by dsimp [lowerPanelSite]; omega, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    let i : Fin (2 * R + 1) := ⟨((R : ℤ) - p.1).toNat, by omega⟩
    let j : Fin (2 * R + 1) := ⟨((R : ℤ) - p.2.1).toNat, by omega⟩
    exact
      ⟨(i, j),
        Prod.ext (by dsimp [lowerPanelSite, i]; omega)
          (Prod.ext (by dsimp [lowerPanelSite, j]; omega) h₅.symm)⟩

theorem range_upperPanelSite (R : ℕ) :
    Set.range (fun i : OppositePanelIndex R => upperPanelSite R i.1 i.2) =
      {p | IsZPanelSite R (R : ℤ) p} :=
  by
  ext p
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    have hi := i.isLt
    have hj := j.isLt
    change IsZPanelSite R (R : ℤ) (upperPanelSite R i j)
    exact
      ⟨by dsimp [upperPanelSite]; omega, by dsimp [upperPanelSite]; omega, by
        dsimp [upperPanelSite]; omega, by dsimp [upperPanelSite]; omega, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    let i : Fin (2 * R + 1) := ⟨(p.1 + R).toNat, by omega⟩
    let j : Fin (2 * R + 1) := ⟨(p.2.1 + R).toNat, by omega⟩
    exact
      ⟨(i, j),
        Prod.ext (by dsimp [upperPanelSite, i]; omega)
          (Prod.ext (by dsimp [upperPanelSite, j]; omega) h₅.symm)⟩

/-- For positive radius the two enumerations together have no repeated physical reading. -/
theorem oppositePanelSite_injective (R : ℕ) (hR : 0 < R) :
    Function.Injective
      (Sum.elim (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2)
        (fun i : OppositePanelIndex R => upperPanelSite R i.1 i.2)) :=
  by
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) h
  all_goals
    simp only [Sum.elim_inl, Sum.elim_inr, lowerPanelSite, upperPanelSite, Prod.mk.injEq] at h
  · exact
      congrArg Sum.inl
        (Prod.ext (Fin.ext (show i.val = i'.val by omega))
          (Fin.ext (show j.val = j'.val by omega)))
  · omega
  · omega
  · exact
      congrArg Sum.inr
        (Prod.ext (Fin.ext (show i.val = i'.val by omega))
          (Fin.ext (show j.val = j'.val by omega)))

theorem oppositePanelSite_mem_sites (R : ℕ)
    (index : Sum (OppositePanelIndex R) (OppositePanelIndex R)) :
    Sum.elim (fun i => lowerPanelSite R i.1 i.2) (fun i => upperPanelSite R i.1 i.2) index ∈
      sites R :=
  by
  classical
    cases index with
  | inl
    a =>
    have hp : IsZPanelSite R (-(R : ℤ)) (lowerPanelSite R a.1 a.2) :=
      by
      change lowerPanelSite R a.1 a.2 ∈ {p | IsZPanelSite R (-(R : ℤ)) p}
      rw [← range_lowerPanelSite]
      exact Set.mem_range_self a
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hp
    simp [sites, Finset.mem_Icc, h₁, h₂, h₃, h₄, h₅]
  | inr
    a =>
    have hp : IsZPanelSite R (R : ℤ) (upperPanelSite R a.1 a.2) :=
      by
      change upperPanelSite R a.1 a.2 ∈ {p | IsZPanelSite R (R : ℤ) p}
      rw [← range_upperPanelSite]
      exact Set.mem_range_self a
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hp
    simp [sites, Finset.mem_Icc, h₁, h₂, h₃, h₄, h₅]

/-- Actual Laurent label after multiplying by the inverse corner label. -/
def oppositePanelNormalizedLabel (R : ℕ) (p : Site) : RF :=
  (siteM (lowerPanelCorner R))⁻¹ * siteM p

theorem oppositePanelNormalizedLabel_eq (R : ℕ) (p : Site) :
    oppositePanelNormalizedLabel R p = siteM (p - lowerPanelCorner R) :=
  by
  have h := siteM_add_cubic (lowerPanelCorner R) (p - lowerPanelCorner R)
  have hsite : lowerPanelCorner R + (p - lowerPanelCorner R) = p := by abel
  rw [hsite] at h
  rw [oppositePanelNormalizedLabel, h, ← mul_assoc,
    inv_mul_cancel₀ (siteM_nonzero (lowerPanelCorner R)), one_mul]

/-- The native rational function z/(xy), with x=t, y=t+1, z=t²+t+1. -/
def oppositePanelRatio : RF :=
  primeLabel .z / (primeLabel .x * primeLabel .y)

theorem oppositePanelRatio_ne_zero : oppositePanelRatio ≠ 0 :=
  div_ne_zero (primeLabel_ne_zero _)
    (mul_ne_zero (primeLabel_ne_zero _) (primeLabel_ne_zero _))

theorem oppositePanelRatio_readback :
    oppositePanelRatio =
      (RatFunc.X ^ 2 + RatFunc.X + 1) / (RatFunc.X * (RatFunc.X + 1) : RF) :=
  by simp [oppositePanelRatio, primeLabel, primePoly, RatFunc.algebraMap_X]

theorem lowerPanelNormalizedLabel (R : ℕ) (i j : Fin (2 * R + 1)) :
    oppositePanelNormalizedLabel R (lowerPanelSite R i j) =
      (primeLabel .x) ^ (-(i.val : ℤ)) * (primeLabel .y) ^ (-(j.val : ℤ)) :=
  by
  rw [oppositePanelNormalizedLabel_eq, siteM_primeLabels]
  simp only [lowerPanelSite, lowerPanelCorner, Prod.fst_sub, Prod.snd_sub, sub_self,
    zpow_zero, mul_one]
  rw [show (R : ℤ) - i.val - R = -(i.val : ℤ) by omega,
    show (R : ℤ) - j.val - R = -(j.val : ℤ) by omega]

theorem upperPanelNormalizedLabel (R : ℕ) (i j : Fin (2 * R + 1)) :
    oppositePanelNormalizedLabel R (upperPanelSite R i j) =
      oppositePanelRatio ^ (2 * R) * (primeLabel .x) ^ i.val * (primeLabel .y) ^ j.val :=
  by
  rw [oppositePanelNormalizedLabel_eq, siteM_primeLabels]
  simp only [upperPanelSite, lowerPanelCorner, Prod.fst_sub, Prod.snd_sub]
  rw [show -(R : ℤ) + i.val - R = -((2 * R : ℕ) : ℤ) + i.val by omega,
    show -(R : ℤ) + j.val - R = -((2 * R : ℕ) : ℤ) + j.val by omega,
    show (R : ℤ) - -R = ((2 * R : ℕ) : ℤ) by omega, zpow_add₀ (primeLabel_ne_zero .x),
    zpow_add₀ (primeLabel_ne_zero .y)]
  simp only [zpow_neg, zpow_natCast, oppositePanelRatio, mul_pow, div_eq_mul_inv, mul_inv_rev,
    inv_pow]
  ring

theorem centerPanelNormalizedLabel (R : ℕ) :
    oppositePanelNormalizedLabel R 0 = oppositePanelRatio ^ R :=
  by
  rw [oppositePanelNormalizedLabel_eq, siteM_primeLabels, zero_sub]
  change
    (primeLabel .x) ^ (-(R : ℤ)) * (primeLabel .y) ^ (-(R : ℤ)) *
        (primeLabel .z) ^ (-(-(R : ℤ))) =
      _
  simp only [neg_neg, zpow_neg, zpow_natCast, oppositePanelRatio, mul_pow, div_eq_mul_inv,
    mul_inv_rev, inv_pow]
  ring

end
end U1.Chi
