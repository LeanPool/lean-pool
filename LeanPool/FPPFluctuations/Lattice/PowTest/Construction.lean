/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
import LeanPool.FPPFluctuations.Lattice.PowTest.StripMesh
import LeanPool.FPPFluctuations.Lattice.PowTest.Walks
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest

/-! Construction of the local test from free-time, path-length, and strip-connection bounds. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem powLocalTest_of_bounds {μ : PtNorm 1} {n K r : ℕ} {p : Vertex 1} {ω : Config 1}
    {a Cs D A B L δ : ℝ} (ha : 0 < a) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖)
    (hL : 1 ≤ L) (hLB : B ≤ a * L) (hLs : 1 ≤ a * L)
    (hA₂ : 2 ≤ A) (hAD : D ≤ A) (hAB : 4 * B + 1 ≤ A)
    (hAm : 6 * D + 4 * B + (B + 1) * (64 * L + 1) ≤ A)
    (hr : 2 ≤ (r : ℝ)) (hCs : 12 ≤ Cs) (hCsR : Cs * (2 * r) = (K : ℝ) * r + 1)
    (hK : 2 ≤ K) (hKL : 9 * L + 4 ≤ (K : ℝ)) (hAK : A ≤ a * (K - 1))
    (hn : 2 ≤ (n : ℤ)) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hs : 4 ≤ δ ^ 2 * r) (hδL : 8 * L * δ ≤ 1)
    (hgeo : ∀ u v : Vertex 1, ∃ γ : (latticeGraph 1).Walk u v,
      γ.IsPath ∧ walkCost ω γ = passageTime ω u v)
    (hfree : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 4 * r → ‖point v - point p‖ ≤ 4 * r →
      |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ δ ^ 2 * r)
    (hcheap : ∀ u : Vertex 1, ‖point u - point p‖ ≤ 4 * r →
      ∀ (v : Vertex 1) (γ : (latticeGraph 1).Walk u v),
        γ.IsPath → δ ^ 2 * r ≤ γ.length → a * γ.length < (walkCost ω γ : ℝ))
    (hcrude : ∀ u v : Vertex 1, ‖point u - point p‖ ≤ 4 * r → ‖point v - point p‖ ≤ 4 * r →
      InStrip 0 n u → InStrip 0 n v →
      ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 n γ ∧
        (∀ z ∈ γ.support, InTestSquare Cs p (2 * r) z) ∧
        (γ.length : ℝ) ≤ 2 * (‖point v - point u‖ + 1) ∧
        (walkCost ω γ : ℝ) ≤ D * (‖point v - point u‖ + δ ^ 2 * r)) :
    PowLocalTest μ n p r K A δ ω := by
  let s := δ ^ 2 * (r : ℝ)
  have hr₀ : (0 : ℝ) ≤ r := by linarith
  have hsδ : s ≤ δ * r := by
    have hh := mul_le_mul_of_nonneg_right (show δ ^ 2 ≤ δ by
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]) hr₀
    exact hh
  have hsr : s ≤ (r : ℝ) := hsδ.trans (mul_le_of_le_one_left hr₀ (by linarith))
  have hs₀ : 0 ≤ s := by positivity
  have hball {u : Vertex 1} (hu : u ∈ stripCompareBox p r) : ‖point u - point p‖ ≤ 4 * r :=
    (pow_norm_le_of_mem_box hu).trans (by linarith)
  have hmetric (strip : Bool) (u v : Vertex 1) :
      squareTime 1 p (K * r + 1) n strip ω u v = squareTime Cs p (2 * r) n strip ω u v := by
    simp only [squareTime, InTestSquare, one_mul, hCsR]
  have hinside {z : Vertex 1} (hz : InTestSquare Cs p (2 * r) z) :
      z ∈ stripCompareBox p (K * r + 1) := by
    apply pow_mem_box_iff_inTestSquare.mpr
    simpa only [InTestSquare, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hCsR] using hz
  have hm (u v : Vertex 1) (hu : ‖point u - point p‖ ≤ 4 * r) (hv : ‖point v - point p‖ ≤ 4 * r) :
      ∃ γ : (latticeGraph 1).Walk u v, (γ.length : ℝ) ≤ L * (‖point v - point u‖ + s) ∧
        walkCost ω γ = passageTime ω u v ∧ (passageTime ω u v : ℝ) ≤ μ.val (point v - point u) +
            s :=
          by
    obtain ⟨γ, hp, hc⟩ := hgeo u v
    have ht : (passageTime ω u v : ℝ) ≤ μ.val (point v - point u) + s := by
      linarith only [(abs_le.mp (hfree u v hu hv)).2]
    exact ⟨γ, pow_geodesic_length_le ha hL hLB hLs hs₀ (hμ _) ht (hcheap u hu) γ hp hc, hc, ht⟩
  have hc (u v : Vertex 1) (hu : ‖point u - point p‖ ≤ 4 * r) (hv : ‖point v - point p‖ ≤ 4 * r)
      (hus : InStrip 0 n u) (hvs : InStrip 0 n v) :
      (squareTime Cs p (2 * r) n true ω u v).toReal ≤ D * (‖point v - point u‖ + s) := by
    obtain ⟨γ, hg, hsq, _, hw⟩ := hcrude u v hu hv hus hvs
    have hh := ENNReal.toReal_mono ENNReal.coe_ne_top (squareTime_le_walkCost (strip :=
      true) ω γ hsq (fun _ => hg))
    exact (by simpa only [ENNReal.coe_toReal] using hh : _ ≤ (walkCost ω γ : ℝ)).trans hw
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    have hu' := hball hu
    have hv' := hball hv
    obtain ⟨γ, hlen, heq, hcost⟩ := hm u v hu' hv'
    have hdisp : ‖point v - point u‖ ≤ 4 * r := by
      linarith only [locTest_norm_displacement_le (pow_norm_le_of_mem_box hu)
        (pow_norm_le_of_mem_box hv)]
    have hlen' : (γ.length : ℝ) + 2 * (2 * r) ≤ Cs * (2 * r) := by
      rw [hCsR]
      nlinarith only [hlen, mul_le_mul_of_nonneg_left (add_le_add (locTest_norm_displacement_le hu'
        hv')
        hsr) (show 0 ≤ L by linarith), mul_le_mul_of_nonneg_right hKL hr₀]
    have hsq := locTest_support_in_square (R := 2 * (r : ℝ)) (by linarith only [hu']) γ hlen'
    have hfreeEq : squareTime 1 p (K * r + 1) n false ω u v = passageTime ω u v := by
      refine le_antisymm ?_ (passageTime_le_squareTime 1 p (K * r + 1) n false ω u v)
      rw [hmetric, ← heq]
      exact squareTime_le_walkCost ω γ hsq (by simp)
    dsimp only
    rw [hfreeEq, ENNReal.coe_toReal]
    refine ⟨ENNReal.coe_lt_top, ?_, ?_⟩
    · rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hcost, hsr, hμ (point v - point u),
        mul_le_mul_of_nonneg_left hdisp hB, mul_le_mul_of_nonneg_right hAB hr₀]
    · refine (hfree u v hu' hv').trans ?_
      calc
        s ≤ δ * r := hsδ
        _ ≤ A * δ * r := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by linarith)
  · intro u hu v _hv hvs
    exact pow_shell_squareTime_ge ha.le hsr hK hAK hu hvs (hcheap u (hball hu))
  · intro u hu v hv hus hvs
    obtain ⟨γ, hg, hsq, hl, hw⟩ := hcrude u v (hball hu) (hball hv) hus hvs
    constructor
    · refine ⟨γ, hg, fun z hz => hinside (hsq z hz), hl.trans ?_, hw.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right hA₂ (by positivity)
      · exact (mul_le_mul_of_nonneg_left (add_le_add_right hsδ (‖point v - point u‖)) (by
        linarith)).trans
          (mul_le_mul_of_nonneg_right hAD (by positivity))
    · intro hn'
      have hupper := pow_wide_strip_upper (by linarith : 0 ≤ D) hB hμ hL hr hCs hn hδ hδ₁ hs hδL hn'
        hm hc (pow_norm_le_of_mem_box hu) (pow_norm_le_of_mem_box hv) hus hvs
      rw [hmetric]
      have hfin := (squareTime_le_walkCost (strip := true) ω γ hsq (fun _ => hg)).trans_lt
        ENNReal.coe_lt_top
      rw [← ENNReal.ofReal_toReal hfin.ne]
      apply ENNReal.ofReal_le_ofReal
      refine hupper.trans (add_le_add_right ?_ _)
      rw [mul_assoc A δ]
      exact mul_le_mul_of_nonneg_right hAm (by positivity)

end FPPLattice
