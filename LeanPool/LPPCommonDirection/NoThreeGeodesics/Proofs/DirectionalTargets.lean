/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.Martin2004.Analysis.RationalPassageNormalization

/-!
# Deterministic targets in a fixed direction

Translated floor targets converge to the specified direction after normalization. They therefore
give face-directed sequences for the fixed-direction Busemann limit. This supports Theorem 3.4
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private theorem tendsto_int_floor_mul_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) * c⌋ : ℤ) : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  have hFloorCast (n : ℕ) :
      ((⌊(n : ℝ) * c⌋ : ℤ) : ℝ) = (⌊(n : ℝ) * c⌋₊ : ℝ) := by
    have h := Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg n) hc.le)
    exact_mod_cast h.symm
  refine Tendsto.congr' (Eventually.of_forall fun n => ?_)
    (LPPDifferentiability.tendsto_nat_floor_mul_div_nat c hc.le)
  exact congrArg (fun z : ℝ => z / (n : ℝ)) (hFloorCast n).symm

/-- The translated floor targets in `directionalTarget` are directed toward `ξ`, as needed for
the passage limit in Theorem 3.4 and `eq:buslim`. -/
theorem directionalTarget_is_face_directed_sequence
    (g : DifferentiableShape) (u : Lattice) (ξ : Direction) :
    IsFaceDirectedSequence g ξ (fun n => directionalTarget u ξ n) := by
  let a : ℝ := (ξ.val.1 : ℝ)
  let b : ℝ := (ξ.val.2 : ℝ)
  let X : ℕ → ℝ := fun n => ((directionalTarget u ξ n).1 : ℝ)
  let Y : ℕ → ℝ := fun n => ((directionalTarget u ξ n).2 : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast ξ.property.1
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast ξ.property.2.1
  have hab : a + b = 1 := by
    exact ξ.property.2.2
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hU1 : Tendsto (fun n : ℕ => (u.1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := (u.1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hU2 : Tendsto (fun n : ℕ => (u.2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := (u.2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  -- Scaling each translated coordinate by n leaves only its directional coordinate.
  have hXRatio : Tendsto (fun n => X n / (n : ℝ)) atTop (𝓝 a) := by
    have h := hU1.add (tendsto_int_floor_mul_div a ha)
    have hEq :
        (fun n => X n / (n : ℝ)) =ᶠ[atTop]
          (fun n => (u.1 : ℝ) / (n : ℝ) +
            ((⌊(n : ℝ) * a⌋ : ℤ) : ℝ) / (n : ℝ)) := by
      filter_upwards with n
      simp [X, directionalTarget, a, Int.cast_add, add_div]
    simpa only [zero_add] using h.congr' hEq.symm
  have hYRatio : Tendsto (fun n => Y n / (n : ℝ)) atTop (𝓝 b) := by
    have h := hU2.add (tendsto_int_floor_mul_div b hb)
    have hEq :
        (fun n => Y n / (n : ℝ)) =ᶠ[atTop]
          (fun n => (u.2 : ℝ) / (n : ℝ) +
            ((⌊(n : ℝ) * b⌋ : ℤ) : ℝ) / (n : ℝ)) := by
      filter_upwards with n
      simp [Y, directionalTarget, b, Int.cast_add, add_div]
    simpa only [zero_add] using h.congr' hEq.symm
  have hXTop : Tendsto X atTop atTop :=
    hN.num ha hXRatio
  have hYTop : Tendsto Y atTop atTop :=
    hN.num hb hYRatio
  have hNormLower (n : ℕ) : X n ≤ latticeNorm (directionalTarget u ξ n) := by
    dsimp [X, latticeNorm]
    exact le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
  have hNormTop :
      Tendsto (fun n => latticeNorm (directionalTarget u ξ n)) atTop atTop :=
    tendsto_atTop_mono hNormLower hXTop
  have hXNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ X n :=
    hXTop.eventually (eventually_ge_atTop 0)
  have hYNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ Y n :=
    hYTop.eventually (eventually_ge_atTop 0)
  have hSumRatio : Tendsto (fun n => (X n + Y n) / (n : ℝ)) atTop (𝓝 1) := by
    have hSum := hXRatio.add hYRatio
    have hEq :
        (fun n => (X n + Y n) / (n : ℝ)) =ᶠ[atTop]
          (fun n => X n / (n : ℝ) + Y n / (n : ℝ)) := by
      filter_upwards with n
      rw [add_div]
    simpa only [hab] using hSum.congr' hEq.symm
  have hSumTop : Tendsto (fun n => X n + Y n) atTop atTop :=
    hN.num zero_lt_one hSumRatio
  have hSumPos : ∀ᶠ n : ℕ in atTop, 0 < X n + Y n :=
    hSumTop.eventually (eventually_gt_atTop 0)
  -- Normalize by the sum of the coordinates to obtain a limit on the direction simplex.
  have hXRatioFace : Tendsto (fun n => X n / (X n + Y n)) atTop (𝓝 a) := by
    have hScaled := hXRatio.div hSumRatio (by norm_num : (1 : ℝ) ≠ 0)
    have hEq :
        (fun n => X n / (X n + Y n)) =ᶠ[atTop]
          (fun n => (X n / (n : ℝ)) / ((X n + Y n) / (n : ℝ))) := by
      filter_upwards [eventually_ne_atTop 0, hSumPos] with n hn hsum
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hsumNe : X n + Y n ≠ 0 := ne_of_gt hsum
      field_simp [hnReal, hsumNe]
    simpa only [div_one] using hScaled.congr' hEq.symm
  have hYRatioFace : Tendsto (fun n => Y n / (X n + Y n)) atTop (𝓝 b) := by
    have hScaled := hYRatio.div hSumRatio (by norm_num : (1 : ℝ) ≠ 0)
    have hEq :
        (fun n => Y n / (X n + Y n)) =ᶠ[atTop]
          (fun n => (Y n / (n : ℝ)) / ((X n + Y n) / (n : ℝ))) := by
      filter_upwards [eventually_ne_atTop 0, hSumPos] with n hn hsum
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hsumNe : X n + Y n ≠ 0 := ne_of_gt hsum
      field_simp [hnReal, hsumNe]
    simpa only [div_one] using hScaled.congr' hEq.symm
  have hNormalizedEq :
      (fun n => normalizedLatticePoint (directionalTarget u ξ n)) =ᶠ[atTop]
        (fun n => (X n / (X n + Y n), Y n / (X n + Y n))) := by
    filter_upwards [hXNonneg, hYNonneg] with n hXn hYn
    have hNorm : latticeNorm (directionalTarget u ξ n) = X n + Y n := by
      simp [latticeNorm, X, Y, abs_of_nonneg hXn, abs_of_nonneg hYn]
    change (X n / latticeNorm (directionalTarget u ξ n),
      Y n / latticeNorm (directionalTarget u ξ n)) =
      (X n / (X n + Y n), Y n / (X n + Y n))
    rw [hNorm]
  have hNormalized :
      Tendsto (fun n => normalizedLatticePoint (directionalTarget u ξ n)) atTop
        (𝓝 (a, b)) := by
    exact Tendsto.congr' hNormalizedEq.symm
      (Tendsto.prodMk_nhds hXRatioFace hYRatioFace)
  have hCoordinates : (a, b) = quadrantInclusion ξ.val := by
    rfl
  have hFaceMember :
      quadrantInclusion ξ.val ∈ quadrantInclusion '' (Subtype.val '' gFace g ξ) :=
    ⟨ξ.val, ⟨ξ, rfl, rfl⟩, rfl⟩
  refine ⟨hNormTop, ?_⟩
  intro η hη
  obtain ⟨φ, hφ, hφTop⟩ := MapClusterPt.exists_seq_tendsto hη
  -- The normalized target sequence has only ξ as a cluster point in the face.
  have hLimitToξ :
      Tendsto (fun k => normalizedLatticePoint (directionalTarget u ξ (φ k))) atTop
        (𝓝 (quadrantInclusion ξ.val)) := by
    rw [← hCoordinates]
    exact hNormalized.comp hφTop
  have hEta : η = quadrantInclusion ξ.val := tendsto_nhds_unique hφ hLimitToξ
  rw [hEta]
  exact hFaceMember

end LPP.NoThreeGeodesics
