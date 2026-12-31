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
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.ApGeom.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-! Estimates at arbitrary working radii from the dyadic square certificates. -/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem dirs_exists_dyadic {R : ℝ} (hR : 1 ≤ R) :
    ∃ k : ℕ, R ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 4 * R := by
  let m := ⌈R⌉₊
  let j := Nat.clog 2 m
  refine ⟨j, (Nat.le_ceil R).trans ?_, ?_⟩
  · exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  · have hm : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
    cases hj : j with
    | zero => rw [pow_zero]; linarith
    | succ k =>
      have hj' : k < Nat.clog 2 m := by rw [← show j = Nat.clog 2 m from rfl, hj]; omega
      have hk : (2 ^ k : ℝ) < m :=
        by exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hj'
      rw [pow_succ]
      linarith

theorem dirs_exists_norm_upper (μ : PtNorm 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w : Pt 1, μ.val w ≤ B * ‖w‖ := by
  refine ⟨1 + μ.val (pt2 1 0) + μ.val (pt2 0 1), by
    linarith [apply_nonneg μ.val (pt2 1 0), apply_nonneg μ.val (pt2 0 1)], ?_⟩
  intro w
  have hw : w = w.fst • pt2 1 0 + (w.snd 0) • pt2 0 1 := by
    apply pt_ext
    · simp [pt2]
    · ext j
      fin_cases j
      simp [pt2]
  calc
    μ.val w ≤ μ.val (w.fst • pt2 1 0) + μ.val ((w.snd 0) • pt2 0 1) := by
      conv_lhs => rw [hw]
      exact map_add_le_add μ.val _ _
    _ ≤ _ := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h₁ := mul_le_mul_of_nonneg_right (stripCompare_abs_fst_le_norm w)
        (apply_nonneg μ.val (pt2 1 0))
      have h₂ := mul_le_mul_of_nonneg_right (stripCompare_abs_snd_le_norm w)
        (apply_nonneg μ.val (pt2 0 1))
      linarith only [h₁, h₂, norm_nonneg w]

private theorem dirs_in_square {Cs S R : ℝ} {p x y : Vertex 1}
    (hx : ‖point x - point p‖ ≤ R) (γ : (latticeGraph 1).Walk x y)
    (hlen : (γ.length : ℝ) + R ≤ Cs * S) :
    ∀ z ∈ γ.support, InTestSquare Cs p S z := by
  intro z hz
  have hn := (norm_sub_le_norm_sub_add_norm_sub (point z) (point x) (point p)).trans
    ((add_le_add (locTest_norm_support_le_length γ hz) hx).trans hlen)
  have h₁ := (stripCompare_abs_fst_le_norm (point z - point p)).trans hn
  have h₂ := (stripCompare_abs_snd_le_norm (point z - point p)).trans hn
  change |(z.1 : ℝ) - (p.1 : ℝ)| ≤ Cs * S at h₁
  change |(z.2 0 : ℝ) - (p.2 0 : ℝ)| ≤ Cs * S at h₂
  exact ⟨by simpa only [Int.cast_sub] using h₁, by simpa only [Int.cast_sub] using h₂⟩

private theorem dirs_free_at_scale {μ : PtNorm 1} {v : ℝ≥0} {θ aS C c₁ Cs S R B L : ℝ}
    {N : ℤ} {p x y : Vertex 1} {ω : Config 1} {m : ℕ}
    (hR : 0 < R) (hS : R ≤ S) (hc₁ : 0 < c₁) (hB : 0 ≤ B)
    (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖)
    (hL : 1 ≤ L) (hLB : B ≤ c₁ * L) (hL₁ : 1 ≤ c₁ * L)
    (hm₁ : S ^ aS ≤ m) (hm₂ : (m : ℝ) + R ≤ Cs * S)
    (hm₃ : B * (2 * R) + S ^ aS < c₁ * m) (hwidth : 5 * R ≤ Cs * S)
    (hgood : LocGood μ v θ aS C c₁ Cs N p S ω)
    (hx : ‖point x - point p‖ ≤ R) (hy : ‖point y - point p‖ ≤ R) :
    |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ S ^ aS ∧
      ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → walkCost ω γ = passageTime ω x y →
        (γ.length : ℝ) ≤ L * (‖point y - point x‖ + S ^ aS) := by
  have hxS : ‖point x - point p‖ ≤ 2 * S := by linarith
  have hyS : ‖point y - point p‖ ≤ 2 * S := by linarith
  have hdx := locTest_norm_displacement_le hx hy
  have hfin : squareTime Cs p S N false ω x y < ⊤ := by
    obtain ⟨γ, _, hlen⟩ := exists_isPath_length_eq_l1Dist x y
    have hl : (γ.length : ℝ) ≤ 2 * ‖point y - point x‖ := by
      rw [hlen, l1Dist_comm x y]
      exact stripCompare_l1Norm_le x y
    exact (squareTime_le_walkCost ω γ (dirs_in_square hx γ (by linarith))
      (by simp)).trans_lt ENNReal.coe_lt_top
  have hshape := hgood.1 x y hxS hyS
  have hup := ENNReal.toReal_mono hfin.ne (passageTime_le_squareTime Cs p S N false ω x y)
  rw [ENNReal.coe_toReal] at hup
  have hnorm := hμ (point y - point x)
  have hcap := mul_le_mul_of_nonneg_left hdx hB
  have hcost : (passageTime ω x y : ℝ) < c₁ * m := by
    linarith only [hup, (abs_le.mp hshape).2, hnorm, hcap, hm₃]
  let D := Cs * S / (R / 2)
  have hD : D * (R / 2) = Cs * S := div_mul_cancel₀ _ (by positivity)
  have heq : InTestSquare D p (R / 2) = InTestSquare Cs p S := by
    funext z
    simp only [InTestSquare, hD]
  have hsq : squareTime D p (R / 2) N false ω x y = squareTime Cs p S N false ω x y := by
    simp only [squareTime, heq]
  have hx' : ‖point x - point p‖ ≤ 2 * (R / 2) := by linarith
  have hm₂' : (m : ℝ) + 2 * (R / 2) ≤ D * (R / 2) := by rw [hD]; linarith
  have hcheap z (γ : (latticeGraph 1).Walk x z) (hg : γ.IsPath)
      (hs : ∀ w ∈ γ.support, InTestSquare D p (R / 2) w) (hl : S ^ aS ≤ γ.length) :
      c₁ * γ.length < walkCost ω γ :=
    hgood.2.1 x z hxS γ hg (fun w hw => heq ▸ hs w hw) hl
  have hf := locTest_squareTime_eq_passageTime N hx' hm₁ hm₂' hcheap hcost
  rw [hsq] at hf
  rw [hf, ENNReal.coe_toReal] at hshape
  refine ⟨hshape, ?_⟩
  intro γ hp he
  have hcheapPath : (walkCost ω γ : ℝ) ≤ c₁ * m := by rw [he]; exact hcost.le
  have hsupport := locTest_path_inside_of_cheap hx' hm₁ hm₂' hcheap γ hp hcheapPath
  have hpow := Real.rpow_nonneg (by linarith : 0 ≤ S) aS
  by_cases hl : S ^ aS ≤ (γ.length : ℝ)
  · have hlo := hcheap y γ hp hsupport hl
    have hhi : (walkCost ω γ : ℝ) ≤ B * ‖point y - point x‖ + S ^ aS := by
      rw [he]
      linarith only [(abs_le.mp hshape).2, hnorm]
    apply le_of_lt
    apply lt_of_mul_lt_mul_left _ hc₁.le
    calc
      c₁ * (γ.length : ℝ) < _ := hlo
      _ ≤ _ := hhi
      _ ≤ c₁ * (L * (‖point y - point x‖ + S ^ aS)) := by
        rw [← mul_assoc, mul_add]
        linarith only [mul_le_mul_of_nonneg_right hLB (norm_nonneg (point y - point x)),
          mul_le_mul_of_nonneg_right hL₁ hpow]
  · exact (le_of_not_ge hl).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) hpow) hL))

private theorem dirs_rpow_scale_le {D a R S : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hS : 0 ≤ S) (ha : 0 ≤ a) (h : S ≤ D * R) : S ^ a ≤ D ^ a * R ^ a := by
  exact (Real.rpow_le_rpow hS h ha).trans_eq (Real.mul_rpow hD hR)

private theorem dirs_rpow_mul_le_self {a T R : ℝ} (hR : 0 < R)
    (h : T ≤ R ^ (1 - a)) : T * R ^ a ≤ R := by
  calc
    _ ≤ R ^ (1 - a) * R ^ a := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR.le _)
    _ = R := by rw [← Real.rpow_add hR, sub_add_cancel, Real.rpow_one]

/-- Recenter dyadic tests at an arbitrary working radius. This is a geometric consequence
of the square certificate at all larger scales. -/
theorem exists_regAbove_estimates (μ : PtNorm 1) (v : ℝ≥0) (θ aS C c₁ Cs : ℝ)
    (_hθ : 0 < θ) (haS : 1 / 2 < aS) (haS₁ : aS < 0.6)
    (_hC : 0 < C) (hc₁ : 0 < c₁) (hCs : 0 < Cs) :
    ∃ A l₀ : ℝ, 1 ≤ A ∧ 1 ≤ l₀ ∧ ∀ (N : ℤ), 2 ≤ N →
      ∀ (p : Vertex 1) (l : ℝ), l₀ ≤ l → ∀ ω : Config 1,
      RegAbove μ v θ aS C c₁ Cs N p l ω →
      ∀ R : ℝ, l ≤ R → ∀ x y : Vertex 1,
        ‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R →
        |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ A * R ^ aS ∧
        (∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → walkCost ω γ = passageTime ω x y →
          (γ.length : ℝ) ≤ A * (‖point y - point x‖ + R ^ aS)) ∧
        (∀ γ : (latticeGraph 1).Walk x y, γ.IsPath →
          A * R ^ aS ≤ (γ.length : ℝ) → (γ.length : ℝ) ≤ A * R →
          θ * γ.length ≤ heavyCount v ω γ) ∧
        (InStrip 0 N x → InStrip 0 N y →
          (stripTime 0 N ω x y).toReal ≤ A * (‖point y - point x‖ + R ^ aS) ∧
          ((A * R) ^ (0.9 : ℝ) ≤ N →
            |(stripTime 0 N ω x y).toReal - μ.val (point y - point x)| ≤ A * R ^ (0.85 : ℝ))) := by
  obtain ⟨B, hB, hμ⟩ := dirs_exists_norm_upper μ
  have hB₀ : 0 ≤ B := by linarith
  have ha : 0 ≤ aS := by linarith
  let L := 1 + (B + 1) / c₁
  let K := 2 + (2 * B + 2) / c₁
  let D := max 1 ((K + 7) / Cs)
  let M := max 1 (2 / Cs)
  have hL : 1 ≤ L := by dsimp [L]; linarith [div_nonneg (by positivity : 0 ≤ B + 1) hc₁.le]
  have hLc : c₁ * L = c₁ + B + 1 := by dsimp [L]; field_simp; ring
  have hK : 2 ≤ K := by dsimp [K]; linarith [div_nonneg (by positivity : 0 ≤ 2 * B + 2) hc₁.le]
  have hKc : c₁ * K = 2 * c₁ + 2 * B + 2 := by dsimp [K]; field_simp; ring
  have hD : 1 ≤ D := le_max_left _ _
  have hM : 1 ≤ M := le_max_left _ _
  have hD₀ : 0 ≤ 4 * D := by positivity
  have hM₀ : 0 ≤ 4 * M := by positivity
  have hDwidth : K + 7 ≤ Cs * D := by
    rw [mul_comm]
    exact (div_le_iff₀ hCs).mp (le_max_right _ _)
  have hMwidth : 2 ≤ Cs * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hCs).mp (le_max_right _ _)
  have hlim := tendsto_rpow_atTop (show 0 < 1 - aS by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop ((4 * D) ^ aS))
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop ((4 * M) ^ aS))
  let J := (4 * D) ^ aS
  have hJ : 1 ≤ J := Real.one_le_rpow (by linarith) ha
  let H := max 1 C
  have hH : 1 ≤ H := le_max_left _ _
  let A := max U (max (4 * D) (max (L * J) (H * (4 * D) ^ (0.85 : ℝ) + H * J)))
  have hAD : 4 * D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAL : L * J ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAH : H * (4 * D) ^ (0.85 : ℝ) + H * J ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA : 1 ≤ A := by linarith
  refine ⟨A, max 1 T, hA, le_max_left _ _, ?_⟩
  intro N _ p l hl₀ ω hreg R hl x y hx hy
  have hR : 1 ≤ R := (le_max_left _ _).trans (hl₀.trans hl)
  have hR₀ : 0 < R := by linarith
  have hDR : R ≤ D * R := le_mul_of_one_le_left hR₀.le hD
  obtain ⟨k, hk, hk'⟩ := dirs_exists_dyadic (hR.trans hDR)
  let S : ℝ := 2 ^ k
  have hRS : R ≤ S := hDR.trans hk
  have hS : 0 < S := hR₀.trans_le hRS
  have hSR : S ≤ (4 * D) * R := by linarith only [hk']
  have hSJ : S ^ aS ≤ J * R ^ aS := dirs_rpow_scale_le hD₀ hR₀.le hS.le ha hSR
  have hS₁ : S ^ aS ≤ R := hSJ.trans
    (dirs_rpow_mul_le_self hR₀ (hT R ((le_max_right _ _).trans (hl₀.trans hl))))
  have hwidth : (K + 7) * R ≤ Cs * S := by
    calc
      _ ≤ (Cs * D) * R := mul_le_mul_of_nonneg_right hDwidth hR₀.le
      _ = Cs * (D * R) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hCs.le
  let m := ⌈K * R⌉₊
  have hm := Nat.le_ceil (K * R)
  have hm' := Nat.ceil_lt_add_one (show 0 ≤ K * R by positivity)
  have hgood := hreg k (hl.trans hRS)
  have hf := dirs_free_at_scale hR₀ hRS hc₁ hB₀ hμ hL (by linarith only [hLc, hc₁])
    (by linarith only [hLc, hc₁, hB]) (m := m)
    (hS₁.trans (by dsimp [m]; nlinarith only [hm, mul_le_mul_of_nonneg_right hK hR₀.le]))
    (by dsimp [m]; nlinarith only [hm', hwidth, hR])
    (by
      have hh := mul_le_mul_of_nonneg_left hm hc₁.le
      rw [← mul_assoc, hKc] at hh
      dsimp [m]
      nlinarith only [hh, hS₁, hR₀, mul_nonneg hc₁.le hR₀.le])
    (by nlinarith only [hwidth, mul_le_mul_of_nonneg_right hK hR₀.le, hR₀]) hgood hx hy
  have hRA := Real.rpow_nonneg hR₀.le aS
  have hJL : J ≤ L * J := le_mul_of_one_le_left (by positivity) hL
  have hHC : C ≤ H := le_max_right _ _
  have hHH : H ≤ A := by
    have hj := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ H)
    have hpow : 0 ≤ H * (4 * D) ^ (0.85 : ℝ) := by positivity
    linarith only [hAH, hj, hpow]
  refine ⟨hf.1.trans (hSJ.trans (mul_le_mul_of_nonneg_right (hJL.trans hAL) hRA)), ?_, ?_, ?_⟩
  · intro γ hp he
    refine (hf.2 γ hp he).trans ?_
    have hcoef := mul_le_mul_of_nonneg_right hAL hRA
    have hLA := (le_mul_of_one_le_right (by positivity : 0 ≤ L) hJ).trans hAL
    have hdist := mul_le_mul_of_nonneg_right hLA (norm_nonneg (point y - point x))
    have herr := mul_le_mul_of_nonneg_left hSJ (by positivity : 0 ≤ L)
    rw [mul_add, mul_add]
    linarith only [hcoef, hdist, herr]
  · intro γ hp hlo hhi
    have hMR : 1 ≤ M * A * R := by
      exact hR.trans (le_mul_of_one_le_left hR₀.le (one_le_mul_of_one_le_of_one_le hM hA))
    obtain ⟨j, hj, hj'⟩ := dirs_exists_dyadic hMR
    let V : ℝ := 2 ^ j
    have hRV : R ≤ V := (le_mul_of_one_le_left hR₀.le
      (one_le_mul_of_one_le_of_one_le hM hA)).trans hj
    have hV : 0 ≤ V := hR₀.le.trans hRV
    have hxV : ‖point x - point p‖ ≤ 2 * V := by linarith
    have hw : 2 * (A * R) ≤ Cs * V := by
      have h := mul_le_mul_of_nonneg_right hMwidth (show 0 ≤ A * R by positivity)
      nlinarith only [h, mul_le_mul_of_nonneg_left hj hCs.le]
    have hs := dirs_in_square (Cs := Cs) (S := V) hx γ (by
      have hh := le_mul_of_one_le_left hR₀.le hA
      linarith only [hhi, hh, hw])
    have hvpow : V ^ aS ≤ A * R ^ aS := by
      have hv := dirs_rpow_scale_le (D := 4 * M) (R := A * R)
        hM₀ (by positivity) hV ha (by nlinarith only [hj'])
      rw [Real.mul_rpow (by positivity : 0 ≤ A) hR₀.le, ← mul_assoc] at hv
      exact hv.trans (mul_le_mul_of_nonneg_right
        (dirs_rpow_mul_le_self (by positivity) (hU A (le_max_left _ _))) hRA)
    exact (hreg j (hl.trans hRV)).2.2.2 x y hxV γ hp hs (hvpow.trans hlo)
  · intro hxs hys
    have hx' : ‖point x - point p‖ ≤ 2 * S := by linarith
    have hy' : ‖point y - point p‖ ≤ 2 * S := by linarith
    obtain ⟨hcrude, hshape, _, hfin⟩ := hgood.2.2.1 x y hx' hy' hxs hys
    have hw := stripTime_le_squareTime Cs p S N ω x y
    have hupper := ENNReal.toReal_mono hfin.ne hw
    have hHJ : H * J ≤ A := by
      linarith only [hAH, show 0 ≤ H * (4 * D) ^ (0.85 : ℝ) by positivity]
    refine ⟨(hupper.trans hcrude).trans ?_, ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_right (hHC.trans hHH) (norm_nonneg (point y - point x))
      have h₂ := mul_le_mul_of_nonneg_right hHJ hRA
      have h₃ := mul_le_mul hHC hSJ (Real.rpow_nonneg hS.le _) (by positivity : 0 ≤ H)
      rw [mul_add, mul_add]
      linarith only [h₁, h₂, h₃]
    · intro hN
      have hSA := hSR.trans (mul_le_mul_of_nonneg_right hAD hR₀.le)
      have hSN := (Real.rpow_le_rpow hS.le hSA (by norm_num : (0 : ℝ) ≤ 0.9)).trans hN
      have hh := abs_le.mp (hshape (hx.trans hRS) (hy.trans hRS) hSN)
      have hlo := ENNReal.toReal_mono (hw.trans_lt hfin).ne (passageTime_le_stripTime 0 N ω x y)
      rw [ENNReal.coe_toReal] at hlo
      have h₁ := dirs_rpow_scale_le hD₀ hR₀.le hS.le (by norm_num : (0 : ℝ) ≤ 0.85) hSR
      have h₂ := mul_le_mul hHC h₁ (Real.rpow_nonneg hS.le _) (by positivity : 0 ≤ H)
      have h₃ := mul_le_mul_of_nonneg_right
        (show H * (4 * D) ^ (0.85 : ℝ) ≤ A by
          linarith only [hAH, show 0 ≤ H * J by positivity])
        (Real.rpow_nonneg hR₀.le (0.85 : ℝ))
      have h₄ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (show aS ≤ (0.85 : ℝ) by linarith)) (by positivity : 0
        ≤ J)
      have h₅ := mul_le_mul_of_nonneg_right (hJL.trans hAL) (Real.rpow_nonneg hR₀.le (0.85 : ℝ))
      exact abs_le.mpr ⟨by linarith only [hlo, (abs_le.mp hf.1).1, hSJ, h₄, h₅],
        by linarith only [hupper, hh.2, h₂, h₃]⟩

/-- A long simple prefix starting near the regular center has a linear cost. -/
theorem dirs_exists_prefix_cost_cutoff (aS Cs : ℝ) (ha : 0 ≤ aS) (ha₁ : aS < 1)
    (hCs : 0 < Cs) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {μ : PtNorm 1} {v : ℝ≥0} {θ C c₁ : ℝ} {N : ℤ}
      {p x y : Vertex 1} {l : ℝ} {ω : Config 1}, RegAbove μ v θ aS C c₁ Cs N p l ω →
      ∀ m : ℕ, T ≤ m → l ≤ m → ‖point x - point p‖ ≤ m →
        ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → m ≤ γ.length →
          c₁ * m < (walkCost ω γ : ℝ) := by
  let D := max 1 (2 / Cs)
  have hD : 1 ≤ D := le_max_left _ _
  have hDwidth : 2 ≤ Cs * D := by
    rw [mul_comm]
    exact (div_le_iff₀ hCs).mp (le_max_right _ _)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr ha₁)).eventually_ge_atTop ((4 * D) ^ aS))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro μ v θ C c₁ N p x y l ω hreg m hm hl hx γ hp hg
  have hm₁ : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hmD : (m : ℝ) ≤ D * m := le_mul_of_one_le_left hm₀.le hD
  obtain ⟨k, hk, hk'⟩ := dirs_exists_dyadic (hm₁.trans hmD)
  let S : ℝ := 2 ^ k
  have hmS : (m : ℝ) ≤ S := hmD.trans hk
  have hS : 0 ≤ S := hm₀.le.trans hmS
  have htest := hreg k (hl.trans hmS)
  have hs : S ^ aS ≤ m :=
    (dirs_rpow_scale_le (by positivity : 0 ≤ 4 * D) hm₀.le hS ha (by linarith only [hk'])).trans
      (dirs_rpow_mul_le_self hm₀ (hT m ((le_max_right _ _).trans hm)))
  have hpref : (γ.take m).length = m := by rw [SimpleGraph.Walk.take_length, min_eq_left hg]
  have hwidth : 2 * (m : ℝ) ≤ Cs * S := calc
    _ ≤ (Cs * D) * m := mul_le_mul_of_nonneg_right hDwidth hm₀.le
    _ = Cs * (D * m) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hk hCs.le
  have hsupp := dirs_in_square (Cs := Cs) (S := S) hx (γ.take m) (by rw [hpref]; linarith)
  have hh := htest.2.1 x _ (by linarith only [hx, hmS, hS]) (γ.take m) (hp.take m) hsupp
    (by rwa [hpref])
  rw [hpref] at hh
  exact hh.trans_le (locTest_real_walkCost_take_le ω γ m)

/-- The regularity certificate implies deterministic attainment of free passage times. -/
theorem dirs_exists_free_geodesic {μ : PtNorm 1} {v : ℝ≥0} {θ aS C c₁ Cs : ℝ} {N : ℤ}
    {p : Vertex 1} {l : ℝ} {ω : Config 1} (ha : 0 ≤ aS) (ha₁ : aS < 1)
    (hc₁ : 0 < c₁) (hCs : 0 < Cs) (hreg : RegAbove μ v θ aS C c₁ Cs N p l ω) (x y : Vertex 1) :
    ∃ γ : (latticeGraph 1).Walk x y, γ.IsPath ∧ walkCost ω γ = passageTime ω x y := by
  obtain ⟨T, _, hT⟩ := dirs_exists_prefix_cost_cutoff aS Cs ha ha₁ hCs
  refine CurvatureVariance.Infra.Geodesics.exists_isPath_walkCost_eq_passageTime hc₁
    (eventually_atTop.mpr ⟨⌈max T (max l ‖point x - point p‖)⌉₊, ?_⟩) y
  intro m hm z γ hp hg
  have h := (Nat.le_ceil (max T (max l ‖point x - point p‖))).trans
    (show (⌈max T (max l ‖point x - point p‖)⌉₊ : ℝ) ≤ m from by exact_mod_cast hm)
  exact (hT hreg m ((le_max_left _ _).trans h)
    ((le_max_left _ _).trans ((le_max_right _ _).trans h))
    ((le_max_right _ _).trans ((le_max_right _ _).trans h)) γ hp hg).le

end FPPLattice
