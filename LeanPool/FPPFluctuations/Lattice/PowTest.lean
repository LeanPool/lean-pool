/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
public import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import LeanPool.FPPFluctuations.Lattice.PowTest.Construction
import LeanPool.FPPFluctuations.Lattice.PowTest.FreeTail
import LeanPool.FPPFluctuations.Lattice.PowTest.Walks
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.LocTest.Tail
import LeanPool.FPPFluctuations.Lattice.LocTest.Chord
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime

/-! The variable-accuracy local tests from power.tex, lines 223–232. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem pow_absorb_count {r c t b : ℝ} {k : ℕ} (hk : k ≤ 4)
    (hr : 1 ≤ r) (hc : 0 < c) (hb : 0 ≤ b) (ht : r ^ (3 / 5 : ℝ) ≤ t)
    (hcount : r ^ (4 : ℕ) * Real.exp (-(c * r ^ (3 / 5 : ℝ))) ≤ 1) :
    ENNReal.ofReal ((7 * (2 * r)) ^ k) * ENNReal.ofReal (b * Real.exp (-(2 * c * t))) ≤
      ENNReal.ofReal (14 ^ 4 * b * Real.exp (-(c * t))) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht hc.le))
  have hcount' := (mul_le_mul_of_nonneg_left he (show 0 ≤ r ^ (4 : ℕ) by positivity)).trans hcount
  have hk' : (7 * (2 * r)) ^ k ≤ (14 * r) ^ (4 : ℕ) := by
    rw [show (7 : ℝ) * (2 * r) = 14 * r by ring]
    exact pow_le_pow_right₀ (by linarith) hk
  calc
    _ ≤ (14 * r) ^ (4 : ℕ) * (b * Real.exp (-(2 * c * t))) :=
      mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = (14 ^ 4 * b * Real.exp (-(c * t))) * (r ^ (4 : ℕ) * Real.exp (-(c * t))) := by
      rw [mul_pow, show -(2 * c * t) = -(c * t) + -(c * t) by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hcount'

theorem pow_measure_localTest_fail_of_exp
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (K r₀ : ℕ) (A c C δ₀ : ℝ), 2 ≤ K ∧ 2 ≤ r₀ ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧
      0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ r : ℕ, r₀ ≤ r → ∀ δ : ℝ, (r : ℝ) ^ (-1 / 10 : ℝ) ≤ δ → δ ≤ δ₀ →
        ∀ n : ℕ, 2 ≤ n → ∀ x : Vertex 1,
          MeasurableSet {ω | ¬ PowLocalTest μ n x r K A δ ω} ∧
          P {ω | ¬ PowLocalTest μ n x r K A δ ω} ≤
            ENNReal.ofReal (C * Real.exp (-(c * δ ^ 4 * r)))) ∧
      (∀ r : ℕ, r₀ ≤ r → ∀ δ : ℝ, (r : ℝ) ^ (-1 / 10 : ℝ) ≤ δ → δ ≤ δ₀ →
        ∀ n : ℕ, 2 ≤ n → ∀ x : Vertex 1, ∀ ω : Config 1, PowLocalTest μ n x r K A δ ω →
          ∀ u ∈ stripCompareBox x r, ∀ v ∈ stripCompareBox x r,
            |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ A * δ * r ∧
            (InStrip 0 n u → InStrip 0 n v → 10 * δ * r ≤ n →
              |(stripTime 0 n ω u v).toReal - μ.val (point v - point u)| ≤ A * δ * r)) := by
  obtain ⟨cf, R₀, hcf, _, hF⟩ := pow_measure_free_pair_bad F hW
  obtain ⟨a, ck, Bk, ha, hck, hBk, hKesten⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨D, Bs, cs, hD, hBs, hcs, hS⟩ := pow_measure_crude_pair_bad F hexp
  obtain ⟨B₀, hB₀, hnorm⟩ := locTest_timeConstant_le F hW
  let B := 2 * B₀
  have hB : 0 < B := by dsimp [B]; positivity
  have hnorm' : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖ :=
    locTest_norm_le_of_lattice hB₀.le (hnorm P hP μ hμ)
  let L := 1 + (B + 1) / a
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hLa : a * L = a + B + 1 := by dsimp [L]; field_simp; ring
  let A := 2 + D + (4 * B + 1) + (6 * D + 4 * B + (B + 1) * (64 * L + 1))
  have hA₂ : 2 ≤ A := by
    dsimp [A]
    nlinarith only [hB, hD, hL, mul_nonneg (show 0 ≤ B + 1 by linarith)
      (show 0 ≤ 64 * L + 1 by linarith)]
  have hAD : D ≤ A := by
    dsimp [A]
    nlinarith only [hB, hD, hL, mul_nonneg (show 0 ≤ B + 1 by linarith)
      (show 0 ≤ 64 * L + 1 by linarith)]
  have hAB : 4 * B + 1 ≤ A := by
    dsimp [A]
    nlinarith only [hB, hD, hL, mul_nonneg (show 0 ≤ B + 1 by linarith)
      (show 0 ≤ 64 * L + 1 by linarith)]
  have hAm : 6 * D + 4 * B + (B + 1) * (64 * L + 1) ≤ A := by
    dsimp [A]
    linarith only [hB, hD]
  let K : ℕ := ⌈24 + (9 * L + 4) + (A / a + 1)⌉₊
  have hKreal : 24 + (9 * L + 4) + (A / a + 1) ≤ (K : ℝ) := Nat.le_ceil _
  have hAKpos : 0 ≤ A / a := div_nonneg (by linarith) ha.le
  have hK24 : (24 : ℝ) ≤ K := by linarith only [hKreal, hL, hAKpos]
  have hK₂ : 2 ≤ K := by exact_mod_cast (show (2 : ℝ) ≤ K by linarith)
  have hKL : 9 * L + 4 ≤ (K : ℝ) := by linarith only [hKreal, hAKpos]
  have hAK : A ≤ a * ((K : ℝ) - 1) := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp (by linarith only [hKreal, hL])
  let δ₀ : ℝ := (8 * L)⁻¹
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδhalf : δ₀ ≤ 1 / 2 := by
    dsimp [δ₀]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hL]
  let c := min cf (min ck cs) / 2
  have hmin : 0 < min cf (min ck cs) := lt_min hcf (lt_min hck hcs)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcf' : 2 * c ≤ cf := by dsimp [c]; linarith only [min_le_left cf (min ck cs)]
  have hck' : 2 * c ≤ ck := by
    dsimp [c]
    linarith only [(min_le_right cf (min ck cs)).trans (min_le_left ck cs)]
  have hcs' : 2 * c ≤ cs := by
    dsimp [c]
    linarith only [(min_le_right cf (min ck cs)).trans (min_le_right ck cs)]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (locTest_eventually_power_mul_exp_le (show (0 : ℝ) < 3 / 5 by norm_num) hc 4)
  let r₀ : ℕ := ⌈max 16 (max R₀ T)⌉₊
  have hrbase : max 16 (max R₀ T) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀ : 2 ≤ r₀ := by exact_mod_cast (show (2 : ℝ) ≤ r₀ by linarith [le_max_left 16 (max R₀ T)])
  let C := (14 : ℝ) ^ 4 * (1 + Bk + Bs)
  refine ⟨K, r₀, A, c, C, δ₀, hK₂, hr₀, by linarith, hc, by dsimp [C]; positivity,
    hδ₀, by linarith, ?_, ?_⟩
  · intro r hr δ hδ hδ' n hn x
    refine ⟨(measurableSet_powLocalTest μ n x r K A δ).compl, ?_⟩
    have hrall : max 16 (max R₀ T) ≤ (r : ℝ) := hrbase.trans (by exact_mod_cast hr)
    have hr16 : 16 ≤ (r : ℝ) := (le_max_left _ _).trans hrall
    have hr₂ : 2 ≤ (r : ℝ) := by linarith
    have hr₁ : 1 ≤ (r : ℝ) := by linarith
    have hn' : 2 ≤ (n : ℤ) := by exact_mod_cast hn
    have hδpos : 0 < δ := (Real.rpow_pos_of_pos (by linarith : 0 < (r : ℝ)) _).trans_le hδ
    have hδ₂ : δ ≤ 1 / 2 := hδ'.trans hδhalf
    have hδ₁ : δ ≤ 1 := by linarith
    have hδL : 8 * L * δ ≤ 1 := by
      calc
        _ ≤ 8 * L * δ₀ := mul_le_mul_of_nonneg_left hδ' (by positivity)
        _ = _ := mul_inv_cancel₀ (by positivity)
    let s := δ ^ 2 * (r : ℝ)
    let t := δ ^ 4 * (r : ℝ)
    let Cs := ((K : ℝ) * r + 1) / (2 * r)
    have hCsR : Cs * (2 * r) = (K : ℝ) * r + 1 := div_mul_cancel₀ _ (by positivity)
    have hCs : 12 ≤ Cs := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * r)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hK24 (Nat.cast_nonneg r)])
    have hs : 4 ≤ s := by
      have hh := Real.sqrt_le_sqrt hr16
      have hfour : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hfour, Real.sqrt_eq_rpow] at hh
      exact hh.trans ((Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)).trans
        (pow_rpow_two_lower hr₁ hδ))
    have ht := pow_rpow_four_lower hr₁ hδ
    have hts : t ≤ s := by
      dsimp [t, s]
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδpos.le (sub_nonneg.mpr hδ₁)]
      nlinarith only [mul_le_mul_of_nonneg_right hδsq (show 0 ≤ δ ^ 2 * (r : ℝ) by positivity)]
    have hcount := hT r ((le_max_right R₀ T).trans ((le_max_right 16 _).trans hrall))
    let BadF (u v : Vertex 1) : Set (Config 1) :=
      {ω | s < |(passageTime ω u v : ℝ) - μ.val (point v - point u)|}
    let BadK (u : Vertex 1) : Set (Config 1) :=
      {ω | ∃ (v : Vertex 1) (γ : (latticeGraph 1).Walk u v), γ.IsPath ∧
        ⌈s⌉₊ ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
    let BadS (u v : Vertex 1) : Set (Config 1) :=
      {ω | InStrip 0 n u ∧ InStrip 0 n v ∧
        ¬ ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 n γ ∧
          (∀ z ∈ γ.support, InTestSquare Cs x (2 * r) z) ∧
          (γ.length : ℝ) ≤ 2 * (‖point v - point u‖ + 1) ∧
          (walkCost ω γ : ℝ) ≤ D * (‖point v - point u‖ + s)}
    let EF : Set (Config 1) := {ω | ∃ u v : Vertex 1, ‖point u - point x‖ ≤ 4 * r ∧
      ‖point v - point x‖ ≤ 4 * r ∧ ω ∈ BadF u v}
    let EK : Set (Config 1) := {ω | ∃ u : Vertex 1, ‖point u - point x‖ ≤ 4 * r ∧ ω ∈ BadK u}
    let ES : Set (Config 1) := {ω | ∃ u v : Vertex 1, ‖point u - point x‖ ≤ 4 * r ∧
      ‖point v - point x‖ ≤ 4 * r ∧ ω ∈ BadS u v}
    have hrad : 1 ≤ 2 * (r : ℝ) := by linarith
    have hrad' : 2 * (2 * (r : ℝ)) = 4 * r := by ring
    have hres {d T : ℝ} (hd : 2 * c ≤ d) (hT : t ≤ T) :
        Real.exp (-(d * T)) ≤ Real.exp (-(2 * c * t)) := by
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hd hT (by dsimp [t]; positivity)
        (by linarith)))
    have hbF : P EF ≤ ENNReal.ofReal (14 ^ 4 * 1 * Real.exp (-(c * t))) := by
      have hpair (u v : Vertex 1) (hu : ‖point u - point x‖ ≤ 2 * (2 * r))
          (hv : ‖point v - point x‖ ≤ 2 * (2 * r)) :
          P (BadF u v) ≤ ENNReal.ofReal (1 * Real.exp (-(2 * c * t))) := by
        rw [hrad'] at hu hv
        have hdist : ‖point v - point u‖ ≤ 8 * r := by
          linarith only [locTest_norm_displacement_le hu hv]
        exact (hF P hP μ hμ r δ ((le_max_left R₀ T).trans ((le_max_right 16 _).trans hrall))
          hδ hδ₁ u v hdist).trans (ENNReal.ofReal_le_ofReal (by
            simpa only [one_mul, t, mul_assoc] using (hres hcf' (le_refl t))))
      have hp := locTest_measure_bad_pairs_le P x hrad BadF hpair
      rw [hrad'] at hp
      exact hp.trans (pow_absorb_count (le_refl 4) hr₁ hc zero_le_one ht hcount)
    have hbK : P EK ≤ ENNReal.ofReal (14 ^ 4 * Bk * Real.exp (-(c * t))) := by
      have hp := locTest_measure_bad_vertices_le P x hrad BadK
        (fun u _ => (hKesten P hP u ⌈s⌉₊).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hres hck' (hts.trans (Nat.le_ceil s))) hBk.le)))
      rw [hrad'] at hp
      exact hp.trans (pow_absorb_count (by decide : (2 : ℕ) ≤ 4) hr₁ hc hBk.le ht hcount)
    have hbS : P ES ≤ ENNReal.ofReal (14 ^ 4 * Bs * Real.exp (-(c * t))) := by
      have hpair (u v : Vertex 1) (hu : ‖point u - point x‖ ≤ 2 * (2 * r))
          (hv : ‖point v - point x‖ ≤ 2 * (2 * r)) :
          P (BadS u v) ≤ ENNReal.ofReal (Bs * Real.exp (-(2 * c * t))) := by
        by_cases hg : InStrip 0 n u ∧ InStrip 0 n v
        · simpa only [BadS, hg.1, hg.2, true_and] using
            ((hS P hP hCs hrad (by linarith : 1 ≤ s) hn' hu hv hg.1 hg.2).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hres hcs' hts) hBs.le)))
        · have hz : BadS u v = ∅ := by
            ext ω
            exact ⟨fun h => (hg ⟨h.1, h.2.1⟩).elim, False.elim⟩
          rw [hz, measure_empty]
          exact bot_le
      have hp := locTest_measure_bad_pairs_le P x hrad BadS hpair
      rw [hrad'] at hp
      exact hp.trans (pow_absorb_count (le_refl 4) hr₁ hc hBs.le ht hcount)
    have hsub : {ω | ¬ PowLocalTest μ n x r K A δ ω} ≤ᵐ[P] EF ∪ EK ∪ ES := by
      filter_upwards [ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP] with ω hgeo hbad
      by_contra hgood
      apply hbad
      refine powLocalTest_of_bounds ha hD hB.le hnorm' hL (by linarith only [hLa, ha])
        (by linarith only [hLa, ha, hB]) hA₂ hAD hAB hAm hr₂ hCs hCsR hK₂ hKL hAK
        hn' hδpos hδ₂ hs hδL hgeo ?_ ?_ ?_
      · intro u v hu hv
        exact le_of_not_gt fun h => hgood (Or.inl (Or.inl ⟨u, v, hu, hv, h⟩))
      · intro u hu v γ hp hl
        exact lt_of_not_ge fun h => hgood (Or.inl (Or.inr ⟨u, hu, v, γ, hp, Nat.ceil_le.mpr hl, h⟩))
      · intro u v hu hv hus hvs
        by_contra h
        exact hgood (Or.inr ⟨u, v, hu, hv, hus, hvs, h⟩)
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add hbF hbK)) hbS).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C, t]
    rw [mul_assoc c]
    ring_nf
    exact le_rfl
  · intro r hr δ hδ _ n _ x ω h u hu v hv
    have hr' : 0 < (r : ℝ) := by
      exact_mod_cast (show 0 < r by omega)
    exact powLocalTest_passageTime_bounds (by omega) (by linarith)
      ((Real.rpow_nonneg hr'.le _).trans hδ) h hu hv

end FPPLattice
