/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Level
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationWeights
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PotentialAlgebra
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.StrictCrossing

/-!
# Calibration by an outer cocycle

For three ordered recovering cocycles, a vanishing Jacobian forces each path calibrated by the
middle cocycle to be calibrated by an outer one. The conclusion holds for finite paths and for
rays. This supports Corollary 5.3 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

private theorem pathWeight_lt_cocycle_of_not_calibrated
    (ω : WeightEnvironment) (B : LatticeField)
    (hadd : isAdditive B) (hrec : recoversEnvironment ω B)
    (u : Lattice) (d : ℕ × ℕ) (p : Path u d)
    (hnot : ¬ CalibratesFinitePath ω B p) :
    pathWeight ω p < B u (u + ((d.1 : ℤ), (d.2 : ℤ))) := by
  -- Use the path weight bound and its equality case, `eq:calibration`.
  have hWeights := pathWeight_le_and_eq_iff_calibrated ω ⟨B, hadd, hrec⟩ u d p
  by_contra hnotlt
  have heq : pathWeight ω p = B u (u + ((d.1 : ℤ), (d.2 : ℤ))) :=
    le_antisymm hWeights.1 (le_of_not_gt hnotlt)
  exact hnot (hWeights.2.mp heq)

private theorem geodesic_calibration_alternative_finite
    (ω : WeightEnvironment) (B₁ B₂ B₃ : LatticeField)
    (hadd₁ : isAdditive B₁) (hadd₂ : isAdditive B₂) (hadd₃ : isAdditive B₃)
    (hrec₁ : recoversEnvironment ω B₁)
    (hrec₂ : recoversEnvironment ω B₂)
    (hrec₃ : recoversEnvironment ω B₃)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃)
    (hzero : ∀ z : Lattice, J[B₁,B₂,B₃] z = 0)
    (u : Lattice) (d : ℕ × ℕ) (p : Path u d)
    (hcal₂ : CalibratesFinitePath ω B₂ p) :
    CalibratesFinitePath ω B₁ p ∨ CalibratesFinitePath ω B₃ p := by
  by_cases hcal₁ : CalibratesFinitePath ω B₁ p
  · exact Or.inl hcal₁
  by_cases hcal₃ : CalibratesFinitePath ω B₃ p
  · exact Or.inr hcal₃
  -- A failed calibration forces a nonempty path, including the zero-length case.
  have hlength : 0 < d.1 + d.2 := by
    by_contra hnonpos
    have hzeroLength : d.1 + d.2 = 0 := by omega
    apply hcal₁
    intro k
    have hk : Fin 0 := by simpa only [hzeroLength] using k
    exact False.elim (Fin.elim0 hk)
  -- Compare both outer fields with the path's endpoint, Corollary 5.3.
  have hstrict₁ :=
    pathWeight_lt_cocycle_of_not_calibrated ω B₁ hadd₁ hrec₁ u d p hcal₁
  have hstrict₃ :=
    pathWeight_lt_cocycle_of_not_calibrated ω B₃ hadd₃ hrec₃ u d p hcal₃
  let y : Lattice := p.vertex (Fin.last (d.1 + d.2))
  have hstrict₁' : pathWeight ω p < B₁ u y := by
    simpa [y, p.finish] using hstrict₁
  have hstrict₃' : pathWeight ω p < B₃ u y := by
    simpa [y, p.finish] using hstrict₃
  have hweight₂ : pathWeight ω p = B₂ u y := by
    have hcalibratedWeights :=
      pathWeight_le_and_eq_iff_calibrated ω ⟨B₂, hadd₂, hrec₂⟩ u d p
    have hweightEndpoint := hcalibratedWeights.2.mpr hcal₂
    change pathWeight ω p = B₂ u (p.vertex (Fin.last (d.1 + d.2)))
    calc
      pathWeight ω p = B₂ u (u + ((d.1 : ℤ), (d.2 : ℤ))) := hweightEndpoint
      _ = B₂ u (p.vertex (Fin.last (d.1 + d.2))) := by rw [← p.finish]
  have hB₂₁ : B₂ u y < B₁ u y := by
    rw [hweight₂] at hstrict₁'
    exact hstrict₁'
  have hB₂₃ : B₂ u y < B₃ u y := by
    rw [hweight₂] at hstrict₃'
    exact hstrict₃'
  let φ : Lattice → ℝ := phiPotential B₁ B₂
  let ψ : Lattice → ℝ := psiPotential B₂ B₃
  -- The potential increments have the signs needed for the crossing argument.
  have hφ : IsDownRightNondecreasing φ := by
    simpa [φ] using
      phiPotential_is_down_right_nondecreasing B₁ B₂ hadd₁ hadd₂ horder₁₂
  have hψ : IsDownRightNondecreasing ψ := by
    simpa [ψ] using
      psiPotential_is_down_right_nondecreasing B₂ B₃ hadd₂ hadd₃ horder₂₃
  -- Endpoint cocycle gaps become strict potential gaps, `eq:phipsi`.
  have hφGap : φ u < φ y := by
    have hdiff := phiPotential_sub_eq_field B₁ B₂ hadd₁ hadd₂ u y
    linarith [hB₂₁]
  have hψGap : ψ y < ψ u := by
    have hdiff := psiPotential_sub_eq_field B₂ B₃ hadd₂ hadd₃ u y
    linarith [hB₂₃]
  have hyLevel : antidiagonalLevel y =
      antidiagonalLevel u + ((d.1 + d.2 : ℕ) : ℤ) := by
    have hlevel := p.level (Fin.last (d.1 + d.2))
    simpa only [antidiagonalLevel, y, Fin.val_last] using hlevel
  have hlevelGap : antidiagonalLevel u < antidiagonalLevel y := by
    rw [hyLevel]
    omega
  -- Strict crossing gives two positive incoming cocycle differences and a positive Jacobian
  -- determinant.
  obtain ⟨z, hcross₁, hcross₃⟩ :=
    Proof.exists_strict_crossing φ ψ hφ hψ ⟨u, y, hlevelGap, hφGap, hψGap⟩
  have hJ₁ : 0 < B₁ (z - e₁) z - B₂ (z - e₁) z := by
    have hdiff := phiPotential_sub_eq_field B₁ B₂ hadd₁ hadd₂ (z - e₁) z
    rw [← hdiff]
    exact sub_pos.mpr hcross₁
  have hJ₃ : 0 < B₃ (z - e₂) z - B₂ (z - e₂) z := by
    have hdiff := psiPotential_sub_eq_field B₂ B₃ hadd₂ hadd₃ (z - e₂) z
    have hdiff' : ψ (z - e₂) - ψ z =
        B₃ (z - e₂) z - B₂ (z - e₂) z := by linarith [hdiff]
    rw [← hdiff']
    exact sub_pos.mpr hcross₃
  have hJpositive : 0 < J[B₁,B₂,B₃] z := by
    change 0 <
      (B₁ (z - e₁) z - B₂ (z - e₁) z) *
        (B₃ (z - e₂) z - B₂ (z - e₂) z)
    exact mul_pos hJ₁ hJ₃
  have hJzero := hzero z
  change 0 <
    (B₁ (z - e₁) z - B₂ (z - e₁) z) *
      (B₃ (z - e₂) z - B₂ (z - e₂) z) at hJpositive
  change
    (B₁ (z - e₁) z - B₂ (z - e₁) z) *
      (B₃ (z - e₂) z - B₂ (z - e₂) z) = 0 at hJzero
  linarith

/-- *Geodesics with a common direction*, Corollary 5.3.

If the Jacobian determinant vanishes everywhere (`eq:J-zero`), one outer cocycle calibrates
the entire middle-cocycle path. This holds for finite paths and rays, with arbitrary roots
and tie choices. -/
theorem Proof.geodesic_calibration_alternative
    (ω : WeightEnvironment) (B₁ B₂ B₃ : LatticeField)
    (hadd₁ : isAdditive B₁) (hadd₂ : isAdditive B₂) (hadd₃ : isAdditive B₃)
    (hrec₁ : recoversEnvironment ω B₁)
    (hrec₂ : recoversEnvironment ω B₂)
    (hrec₃ : recoversEnvironment ω B₃)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃)
    (hzero : ∀ z : Lattice, J[B₁,B₂,B₃] z = 0) :
    (∀ (u : Lattice) (d : ℕ × ℕ) (p : Path u d),
      CalibratesFinitePath ω B₂ p →
      CalibratesFinitePath ω B₁ p ∨ CalibratesFinitePath ω B₃ p) ∧
    (∀ γ : ℕ → Lattice, IsUpRightRay γ →
      CalibratesRay ω B₂ γ → CalibratesRay ω B₁ γ ∨ CalibratesRay ω B₃ γ) := by
  constructor
  · exact geodesic_calibration_alternative_finite ω B₁ B₂ B₃
      hadd₁ hadd₂ hadd₃ hrec₁ hrec₂ hrec₃ horder₁₂ horder₂₃ hzero
  · intro γ hRay hcal₂
    by_cases hcal₁ : CalibratesRay ω B₁ γ
    · exact Or.inl hcal₁
    by_cases hcal₃ : CalibratesRay ω B₃ γ
    · exact Or.inr hcal₃
    -- Arbitrary failed edges lie together in one containing path prefix.
    have hex₁ : ∃ n : ℕ, B₁ (γ n) (γ (n + 1)) ≠ ω (γ n) := by
      by_contra h
      push Not at h
      exact hcal₁ h
    have hex₃ : ∃ n : ℕ, B₃ (γ n) (γ (n + 1)) ≠ ω (γ n) := by
      by_contra h
      push Not at h
      exact hcal₃ h
    obtain ⟨n₁, hn₁⟩ := hex₁
    obtain ⟨n₃, hn₃⟩ := hex₃
    let N : ℕ := max n₁ n₃ + 1
    have hn₁N : n₁ < N := by dsimp [N]; omega
    have hn₃N : n₃ < N := by dsimp [N]; omega
    obtain ⟨d, p, hlength, htrace⟩ :=
      LPP.GeodesicGeometry.exists_upRightRay_segment_path γ hRay 0 N
    have hcal₂p : CalibratesFinitePath ω B₂ p := by
      intro k
      rw [htrace k.castSucc, htrace k.succ]
      simpa only [Fin.val_castSucc, Fin.val_succ, Nat.zero_add] using hcal₂ k.val
    rcases geodesic_calibration_alternative_finite ω B₁ B₂ B₃
        hadd₁ hadd₂ hadd₃ hrec₁ hrec₂ hrec₃ horder₁₂ horder₂₃ hzero
        (γ 0) d p hcal₂p with hcal₁p | hcal₃p
    · let k : Fin (d.1 + d.2) := ⟨n₁, by rw [hlength]; exact hn₁N⟩
      have heq := hcal₁p k
      rw [htrace k.castSucc, htrace k.succ] at heq
      have heq' : B₁ (γ n₁) (γ (n₁ + 1)) = ω (γ n₁) := by
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.zero_add] using heq
      exact False.elim (hn₁ heq')
    · let k : Fin (d.1 + d.2) := ⟨n₃, by rw [hlength]; exact hn₃N⟩
      have heq := hcal₃p k
      rw [htrace k.castSucc, htrace k.succ] at heq
      have heq' : B₃ (γ n₃) (γ (n₃ + 1)) = ω (γ n₃) := by
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.zero_add] using heq
      exact False.elim (hn₃ heq')

end LPP.NoThreeGeodesics
