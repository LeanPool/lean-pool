/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Deterministic consequences of the square tests for the unrestricted passage times. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem locTest_free_finite {Cs R : ℝ} {p x y : Vertex 1} {N : ℤ} {ω : Config 1}
    (hR : 0 ≤ R) (hCs : 10 ≤ Cs)
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R) :
    squareTime Cs p R N false ω x y < ⊤ := by
  obtain ⟨γ, _, hlen⟩ := exists_isPath_length_eq_l1Dist x y
  have heq : l1Dist x y = l1Norm (y - x) := by
    rw [l1Dist_comm x y]
    rfl
  have hl : (γ.length : ℝ) ≤ 2 * ‖point y - point x‖ := by
    rw [hlen, heq]
    exact stripCompare_l1Norm_le x y
  have hs : (γ.length : ℝ) + 2 * R ≤ Cs * R := by
    linarith only [hl, locTest_norm_displacement_le hx hy,
      mul_le_mul_of_nonneg_right hCs hR]
  exact (squareTime_le_walkCost ω γ (locTest_support_in_square hx γ hs)
    (by simp)).trans_lt ENNReal.coe_lt_top

/-- A square-certified upper bound puts the free passage time below the cutoff for long paths. -/
theorem locTest_free_localized {μ : PtNorm 1} {v : ℝ≥0} {θ aS C c₁ Cs R B : ℝ}
    {N : ℤ} {p x y : Vertex 1} {ω : Config 1} {m : ℕ} (hR : 0 ≤ R)
    (hCs : 10 ≤ Cs) (hm₁ : R ^ aS ≤ m) (hm₂ : (m : ℝ) + 2 * R ≤ Cs * R)
    (hm₃ : B * (4 * R) + R ^ aS < c₁ * m) (hB : 0 ≤ B)
    (hnorm : μ.val (point y - point x) ≤ B * ‖point y - point x‖)
    (hgood : LocGood μ v θ aS C c₁ Cs N p R ω)
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R) :
    squareTime Cs p R N false ω x y = passageTime ω x y := by
  have hfree := (abs_le.mp (hgood.1 x y hx hy)).2
  have hbound := hnorm.trans (mul_le_mul_of_nonneg_left (locTest_norm_displacement_le hx hy) hB)
  have hle := ENNReal.toReal_mono (locTest_free_finite hR hCs hx hy).ne
    (passageTime_le_squareTime Cs p R N false ω x y)
  rw [ENNReal.coe_toReal] at hle
  exact locTest_squareTime_eq_passageTime N hx hm₁ hm₂ (fun z => hgood.2.1 x z hx)
    (by linarith only [hfree, hbound, hle, hm₃])

/-- Certified free-time accuracy and geodesic length on the ball of radius twice the test radius. -/
theorem locTest_free_consequences {μ : PtNorm 1} {v : ℝ≥0} {θ aS C c₁ Cs R B L : ℝ}
    {N : ℤ} {p x y : Vertex 1} {ω : Config 1} {m : ℕ}
    (hR : 0 ≤ R) (hCs : 10 ≤ Cs) (hc₁ : 0 < c₁)
    (hm₁ : R ^ aS ≤ m) (hm₂ : (m : ℝ) + 2 * R ≤ Cs * R)
    (hm₃ : B * (4 * R) + R ^ aS < c₁ * m) (hB : 0 ≤ B)
    (hL₀ : 1 ≤ L) (hL₁ : B ≤ c₁ * L) (hL₂ : 1 ≤ c₁ * L)
    (hnorm : μ.val (point y - point x) ≤ B * ‖point y - point x‖)
    (hgood : LocGood μ v θ aS C c₁ Cs N p R ω)
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R) :
    |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ R ^ aS ∧
      ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → walkCost ω γ = passageTime ω x y →
        (γ.length : ℝ) ≤ L * (‖point y - point x‖ + R ^ aS) := by
  have hshape := hgood.1 x y hx hy
  rw [locTest_free_localized hR hCs hm₁ hm₂ hm₃ hB hnorm hgood hx hy, ENNReal.coe_toReal] at hshape
  refine ⟨hshape, ?_⟩
  intro γ hg hcost
  have htop : (walkCost ω γ : ℝ) ≤ μ.val (point y - point x) + R ^ aS := by
    rw [hcost]
    linarith only [(abs_le.mp hshape).2]
  have hm : (walkCost ω γ : ℝ) < c₁ * m := by
    linarith only [htop, hm₃, hnorm.trans
      (mul_le_mul_of_nonneg_left (locTest_norm_displacement_le hx hy) hB)]
  have hs := locTest_path_inside_of_cheap hx hm₁ hm₂ (fun z => hgood.2.1 x z hx) γ hg hm.le
  have hrpow := Real.rpow_nonneg hR aS
  by_cases hlen : R ^ aS ≤ (γ.length : ℝ)
  · apply le_of_lt
    apply lt_of_mul_lt_mul_left _ hc₁.le
    calc
      c₁ * (γ.length : ℝ) < walkCost ω γ := hgood.2.1 x y hx γ hg hs hlen
      _ ≤ B * ‖point y - point x‖ + R ^ aS := htop.trans (add_le_add hnorm (le_refl _))
      _ ≤ c₁ * (L * (‖point y - point x‖ + R ^ aS)) := by
        rw [← mul_assoc, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL₂ hrpow)
  · refine (le_of_not_ge hlen).trans ?_
    calc
      R ^ aS ≤ ‖point y - point x‖ + R ^ aS := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ L * (‖point y - point x‖ + R ^ aS) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hL₀ (add_nonneg (norm_nonneg _) hrpow)

theorem locTest_strip_consequences {μ : PtNorm 1} {v : ℝ≥0} {θ aS C c₁ Cs R : ℝ}
    {N : ℤ} {p x y : Vertex 1} {ω : Config 1}
    (hR : 1 ≤ R) (haS : aS ≤ (0.85 : ℝ)) (hC : 1 ≤ C)
    (hgood : LocGood μ v θ aS C c₁ Cs N p R ω)
    (hfree : |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ R ^ aS)
    (hx : ‖point x - point p‖ ≤ 2 * R) (hy : ‖point y - point p‖ ≤ 2 * R)
    (hxs : InStrip 0 N x) (hys : InStrip 0 N y) :
    (stripTime 0 N ω x y).toReal ≤ C * (‖point y - point x‖ + R ^ aS) ∧
      (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R → R ^ (0.9 : ℝ) ≤ N →
        |(stripTime 0 N ω x y).toReal - μ.val (point y - point x)| ≤ C * R ^ (0.85 : ℝ)) ∧
      (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R →
        R ≤ C * ‖point y - point x‖ →
        |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)| →
        (stripTime 0 N ω x y).toReal ≤ μ.val (point y - point x) + C * R ^ aS * Real.log R) := by
  obtain ⟨hcrude, hshape, hchord, hfin⟩ := hgood.2.2.1 x y hx hy hxs hys
  have hle := stripTime_le_squareTime Cs p R N ω x y
  have hup := ENNReal.toReal_mono hfin.ne hle
  have hlo := ENNReal.toReal_mono (hle.trans_lt hfin).ne (passageTime_le_stripTime 0 N ω x y)
  rw [ENNReal.coe_toReal] at hlo
  refine ⟨hup.trans hcrude, ?_, fun hx' hy' hlong hs => hup.trans (hchord hx' hy' hlong hs)⟩
  intro hx' hy' hN
  have hshape' := abs_le.mp (hshape hx' hy' hN)
  have hrpow : R ^ aS ≤ C * R ^ (0.85 : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le hR haS).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (by linarith : 0 ≤ R) (0.85 : ℝ))
  exact abs_le.mpr ⟨by linarith only [hlo, hrpow, (abs_le.mp hfree).1],
    by linarith only [hup, hshape'.2]⟩

theorem locTest_heavy_consequence {μ : PtNorm 1} {v : ℝ≥0} {θ aS C c₁ Cs R : ℝ}
    {N : ℤ} {p x y : Vertex 1} {ω : Config 1}
    (hR : 0 ≤ R) (hCs : 4 ≤ Cs) (hgood : LocGood μ v θ aS C c₁ Cs N p R ω)
    (hx : ‖point x - point p‖ ≤ 2 * R) (γ : (latticeGraph 1).Walk x y)
    (hγ : γ.IsPath) (hl : R ^ aS ≤ γ.length) (hu : (γ.length : ℝ) ≤ Cs * R / 2) :
    θ * γ.length ≤ heavyCount v ω γ :=
  hgood.2.2.2 x y hx γ hγ (locTest_support_in_square hx γ (by
    linarith only [hu, mul_le_mul_of_nonneg_right hCs hR])) hl

end FPPLattice
