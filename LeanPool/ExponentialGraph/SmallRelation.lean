/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.BoxCoefficients
public import LeanPool.ExponentialGraph.CoordinateProjection
public import LeanPool.ExponentialGraph.EvaluationMinorHeight
public import LeanPool.ExponentialGraph.LatticePresentation
public import LeanPool.ExponentialGraph.MatrixImage
public import LeanPool.ExponentialGraph.QuantitativeAvoidance
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar

/-! # Lattice avoidance with prescribed tangent rank -/

public section
namespace ExponentialGraph
open Matrix Finset MvPolynomial

/-- The integer box argument, with the excluded subspace determined by the
actual evaluation and tangent maps. -/
theorem exists_integral_relation_from_presentation {J K : Type*} [Fintype J]
    [Field K] [NumberField K] {r t : ℕ} (ht : 0 < t)
    (A : Matrix (Fin r) J ℤ) (hA : Function.Surjective A.mulVec)
    (b : Fin r → K) (hb : LinearIndependent ℚ b) (u : J → K)
    (hu : ∀ j, u j = ∑ i, (A i j : ℚ) • b i)
    (E T : (J → ℚ) →ₗ[ℚ] K) (hE : ∀ c, E c = ∑ j, c j • u j)
    (ht' : t ≤ Module.finrank ℚ (T.domRestrict E.ker).range)
    (p : Fin r → J) (hp : (A.submatrix id p).det ≠ 0)
    (hmax : ∀ p' : Fin r → J, (A.submatrix id p').det.natAbs ≤ (A.submatrix id p).det.natAbs) :
    ∃ c : J → ℤ, E (fun j ↦ (c j : ℚ)) = 0 ∧ T (fun j ↦ (c j : ℚ)) ≠ 0 ∧
      ∀ j, |(c j : ℝ)| ≤
        (((A.submatrix id p).det.natAbs * (2 * Fintype.card J + 1) ^ r : ℕ) : ℝ) ^ (1 / (t : ℝ))
          := by
  classical
  let N := Fintype.card J
  let Aq := A.map (Int.castRingHom ℚ)
  let F := Aq.toLin'
  have hF (c : J → ℚ) : E c = ∑ i, F c i • b i := by
    rw [hE]
    simp only [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ← Finset.sum_smul, Aq,
      Matrix.map_apply, mul_comm]
    rfl
  have hker : E.ker = F.ker := by
    apply Submodule.ext
    intro c
    simp only [LinearMap.mem_ker, hF]
    rw [Fintype.linearIndependent_iff] at hb
    constructor
    · intro h
      exact funext (hb _ h)
    · intro h
      rw [h]
      simp
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have hFsurj : Function.Surjective F := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨B.map (Int.castRingHom ℚ), ?_⟩
    have h := congrArg (fun X : Matrix (Fin r) (Fin r) ℤ ↦ X.map (Int.castRingHom ℚ)) hB
    rw [Matrix.map_mul] at h
    change Aq * B.map (Int.castRingHom ℚ) = 1
    rw [h]
    exact (Int.castRingHom ℚ).mapMatrix.map_one
  have hdim : r + Module.finrank ℚ E.ker = N := by
    have h := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hFsurj, finrank_top, Module.finrank_fin_fun, ← hker] at h
    simpa [N, Module.finrank_pi] using h
  let V := E.ker ⊓ T.ker
  let G := T.domRestrict E.ker
  have hV : Module.finrank ℚ V = Module.finrank ℚ G.ker := by
    let g : G.ker →ₗ[ℚ] V :=
      (E.ker.subtype.comp G.ker.subtype).codRestrict V (fun x ↦ ⟨x.1.2, x.2⟩)
    have hbij : Function.Bijective g := by
      constructor
      · intro x y h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun v : V ↦ v.val) h
      · intro v
        exact ⟨⟨⟨v.1, v.2.1⟩, v.2.2⟩, rfl⟩
    exact (LinearEquiv.ofBijective g hbij).finrank_eq.symm
  obtain ⟨s, hs, hproj⟩ := exists_coordinate_projection V
  have hrank := G.finrank_range_add_finrank_ker
  have hN : N = r + s.card + Module.finrank ℚ G.range := by omega
  let D := (A.submatrix id p).det.natAbs * (2 * N + 1) ^ r
  have hD : 1 ≤ D := by
    have hm : 0 < (A.submatrix id p).det.natAbs := Int.natAbs_pos.mpr hp
    exact Nat.mul_pos hm (pow_pos (by omega) _)
  have himage (H : ℕ) :
      ((Icc (0 : J → ℤ) (fun _ ↦ (H : ℤ))).image A.mulVec).card ≤ D * (H + 1) ^ r := by
    have hh : 2 * (N * H) + 1 ≤ (2 * N + 1) * (H + 1) := by nlinarith
    refine (card_matrix_box_image A p H hp hmax).trans ?_
    rw [show Fintype.card (Fin r) = r by simp, ← show N = Fintype.card J from rfl]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh r)).trans_eq (by rw [mul_pow]; simp [D,
      mul_assoc])
  obtain ⟨x, y, hxy, hAy, hVxy⟩ := exists_small_difference A.mulVec V s r
    (Module.finrank ℚ G.range) D (ht.trans_le ht') hD hN hproj himage
  let c := x - y
  have hcast (j : J) : (c j : ℚ) = (x j : ℚ) - (y j : ℚ) := Int.cast_sub ..
  have hAz : (fun j ↦ (c j : ℚ)) ∈ F.ker := by
    change Aq.mulVec (fun j ↦ (c j : ℚ)) = 0
    have hz : A.mulVec c = 0 := by rw [show c = x - y from rfl, Matrix.mulVec_sub, hAy, sub_self]
    funext i
    have hh : (A.mulVec c i : ℚ) = 0 := by rw [hz]; rfl
    simpa [Aq, Matrix.mulVec, dotProduct] using hh
  have hEz : E (fun j ↦ (c j : ℚ)) = 0 := by
    rw [← hker] at hAz
    exact hAz
  refine ⟨c, hEz, ?_, ?_⟩
  · intro hTz
    apply hVxy
    simpa only [← hcast] using (show (fun j ↦ (c j : ℚ)) ∈ V from ⟨hEz, hTz⟩)
  · intro j
    have he : (1 : ℝ) / (Module.finrank ℚ G.range : ℝ) ≤ 1 / (t : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast ht) (by exact_mod_cast ht')
    have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    change |((x j - y j : ℤ) : ℝ)| ≤ (D : ℝ) ^ (1 / (t : ℝ))
    rw [Int.cast_sub]
    exact (hxy j).trans (Real.rpow_le_rpow_of_exponent_le hD' he)

end ExponentialGraph
