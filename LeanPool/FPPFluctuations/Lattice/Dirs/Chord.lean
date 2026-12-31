/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
import LeanPool.FPPFluctuations.Lattice.Dirs.Estimates
import LeanPool.FPPFluctuations.Lattice.LocTest.Aperture
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The subdivided strip chord estimate at a regular center. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem dirs_squareTime_le_of_width {D E R S : ℝ} (h : D * R ≤ E * S)
    (N : ℤ) (p : Vertex 1) (ω : Config 1) (x y : Vertex 1) :
    squareTime E p S N true ω x y ≤ squareTime D p R N true ω x y := by
  refine le_iInf₂ fun γ hγ => squareTime_le_walkCost ω γ ?_ hγ.2
  intro z hz
  obtain ⟨h₁, h₂⟩ := hγ.1 z hz
  exact ⟨h₁.trans h, h₂.trans h⟩

/-- At a regular center every bounded-slope chord in the working ball has a strip upper
error with any exponent strictly larger than the free shape exponent. -/
theorem dirs_exists_strip_chord_upper (μ : PtNorm 1) (v : ℝ≥0) (θ aS C c₁ Cs a : ℝ)
    (hθ : 0 < θ) (haS : 1 / 2 < aS) (haS₁ : aS < 0.6)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hCs : 0 < Cs) (ha : aS < a) :
    ∃ B l₀ : ℝ, 1 ≤ B ∧ 1 ≤ l₀ ∧ ∀ (N : ℤ), 2 ≤ N →
      ∀ (p : Vertex 1) (l : ℝ), l₀ ≤ l → ∀ ω : Config 1,
      RegAbove μ v θ aS C c₁ Cs N p l ω →
      ∀ R : ℝ, l ≤ R → ∀ x y : Vertex 1,
        ‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R →
        InStrip 0 N x → InStrip 0 N y →
        |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)| →
        (stripTime 0 N ω x y).toReal ≤ μ.val (point y - point x) + B * R ^ a := by
  obtain ⟨A, T, hA, hT, hloc⟩ :=
    exists_regAbove_estimates μ v θ aS C c₁ Cs hθ haS haS₁ hC hc₁ hCs
  obtain ⟨D, hD, hμ⟩ := dirs_exists_norm_upper μ
  have haS₀ : 0 ≤ aS := by linarith
  let E := max 12 (4 * Cs)
  let J := A * (4 : ℝ) ^ aS
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (by norm_num) haS₀)
  let W := 2 * C * (96 * A + 3) + 2 * D * (96 * A + 2) +
      2 * (4 * D + 1) * (24 * A + 1) / Real.log 2
  have hW : 0 ≤ W := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    dsimp [W]
    positivity
  let B := max 1 (W * J / (a - aS))
  let l₀ := max T (max 4 (Real.exp 1))
  have hl₀ : 1 ≤ l₀ := hT.trans (le_max_left _ _)
  refine ⟨B, l₀, le_max_left _ _, hl₀, ?_⟩
  intro N hN p l hl ω hreg R hR x y hx hy hxs hys hslope
  have hR₁ : 1 ≤ R := hl₀.trans (hl.trans hR)
  have hR₀ : 0 < R := by linarith
  have hR₄ : 4 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (hl.trans hR))
  have hlog : 1 ≤ Real.log R :=
    (Real.le_log_iff_exp_le hR₀).mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hl.trans hR)))
  have hTl : T ≤ l := (le_max_left _ _).trans hl
  obtain ⟨k, hk, hk'⟩ := dirs_exists_dyadic hR₁
  let S : ℝ := 2 ^ k
  let s := J * R ^ aS
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le hJ (Real.one_le_rpow hR₁ haS₀)
  have hscale {V : ℝ} (hV : 0 ≤ V) (h : V ≤ 4 * R) : V ^ aS ≤ (4 : ℝ) ^ aS * R ^ aS :=
    (Real.rpow_le_rpow hV h haS₀).trans_eq (Real.mul_rpow (by norm_num) hR₀.le)
  have hS : 0 ≤ S := hR₀.le.trans hk
  have hgood := hreg k (hR.trans hk)
  have hfree (u v' : Vertex 1) (hu : ‖point u - point p‖ ≤ 2 * R)
      (hv : ‖point v' - point p‖ ≤ 2 * R) :
      ∃ γ : (latticeGraph 1).Walk u v', (γ.length : ℝ) ≤ A * (‖point v' - point u‖ + s) ∧
        walkCost ω γ = passageTime ω u v' ∧
        (passageTime ω u v' : ℝ) ≤ μ.val (point v' - point u) + s := by
    obtain ⟨γ, hp, he⟩ := dirs_exists_free_geodesic haS₀ (by linarith) hc₁ hCs hreg u v'
    have hh := hloc N hN p l hTl ω hreg (2 * R) (by linarith) u v' hu hv
    have hpow := hscale (by positivity : 0 ≤ 2 * R) (by linarith : 2 * R ≤ 4 * R)
    have hpow' : (2 * R) ^ aS ≤ s :=
      hpow.trans (by
        dsimp [s, J]
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hA)
    have hpow'' : A * (2 * R) ^ aS ≤ s := by
      simpa only [s, J, mul_assoc] using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ A)
    exact ⟨γ, (hh.2.1 γ hp he).trans (by gcongr), he,
      by linarith only [(abs_le.mp hh.1).2, hpow'']⟩
  have hwidth : Cs * S ≤ E * R := calc
    _ ≤ Cs * (4 * R) := mul_le_mul_of_nonneg_left hk' hCs.le
    _ = (4 * Cs) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 12 _) hR₀.le
  have hcrude (u w : Vertex 1) (hu : ‖point u - point p‖ ≤ 2 * R)
      (hw : ‖point w - point p‖ ≤ 2 * R) (hus : InStrip 0 N u) (hws : InStrip 0 N w) :
      (squareTime E p R N true ω u w).toReal ≤ C * (‖point w - point u‖ + s) := by
    have hRS : 2 * R ≤ 2 * S := by linarith only [hk]
    obtain ⟨hb, _, _, hfin⟩ := hgood.2.2.1 u w (hu.trans hRS) (hw.trans hRS) hus hws
    have hle := ENNReal.toReal_mono hfin.ne (dirs_squareTime_le_of_width hwidth N p ω u w)
    have hpow : S ^ aS ≤ s := by
      refine (hscale hS hk').trans ?_
      dsimp [s, J]
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hA
    exact (hle.trans hb).trans (by gcongr)
  have hh := locTest_aperture_strip_upper hC.le (by positivity : 0 ≤ D) hμ
    hA hs hR₄ hlog (le_max_left 12 (4 * Cs)) hN hfree hcrude hx hy hxs hys hslope
  obtain ⟨_, _, _, hfin⟩ := hgood.2.2.1 x y
    (by linarith only [hx, hk, hS]) (by linarith only [hy, hk, hS]) hxs hys
  have hfin' := (dirs_squareTime_le_of_width hwidth N p ω x y).trans_lt hfin
  have hup := (ENNReal.toReal_mono hfin'.ne (stripTime_le_squareTime E p R N ω x y)).trans hh
  have hpowlog : W * s * Real.log R ≤ B * R ^ a := by
    have hlog' := Real.log_le_rpow_div (x := R) (ε := a - aS) hR₀.le (sub_pos.mpr ha)
    calc
      _ ≤ W * s * (R ^ (a - aS) / (a - aS)) := mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = (W * J / (a - aS)) * R ^ a := by
        dsimp [s]
        rw [show W * (J * R ^ aS) * (R ^ (a - aS) / (a - aS)) =
          (W * J / (a - aS)) * (R ^ aS * R ^ (a - aS)) by ring,
          ← Real.rpow_add hR₀, show aS + (a - aS) = a by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hR₀.le _)
  exact hup.trans (add_le_add_right hpowlog _)

end FPPLattice
