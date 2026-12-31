/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
# Width and length estimates under the failure inequality

Concentration and the nonrandom error bound the envelope from above on a
violator. The deterministic envelope floor then forces the length to grow
and the deviation parameters to be small relative to it. A uniform positive
second difference on the slope window gives the transverse estimate.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem scWidth_norm_displacement_le (n : ℕ) (y : ℤ)
    (hy : |(y : ℝ)| ≤ 2 * n) : ‖point (vtx n y) - point (0 : Vertex 1)‖ ≤ 3 * n := by
  rw [point_zero, sub_zero]
  have hsq : ‖point (vtx n y)‖ ^ 2 = (n : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [vtx, transversePoint, Real.norm_eq_abs, sq_abs]
  have hysq : (y : ℝ) ^ 2 ≤ (2 * n) ^ 2 := by
    rw [← sq_abs (y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  exact (le_abs_self _).trans ((sq_le_sq.mp (by
    nlinarith only [hsq, hysq, sq_nonneg (n : ℝ)])).trans_eq
      (abs_of_nonneg (by positivity : 0 ≤ 3 * (n : ℝ))))

private theorem scWidth_sqrt_length_le {r n : ℝ} (hr : r ≤ 3 * n) (hn : 0 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (r * x) ≤ 2 * Real.sqrt (n * x) := calc
  _ ≤ Real.sqrt (4 * (n * x)) := by
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_right hr hx, mul_nonneg hn hx]
  _ = _ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]

theorem sc_violator_le_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
    (_hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z x : ℝ) (y : ℤ), 1 ≤ n → 1 ≤ z → 1 ≤ x →
      |(y : ℝ)| ≤ 2 * n →
      ENNReal.ofReal (Real.exp (-x)) < P {ω | envelopeB μ ρ z n ((y : ℝ) / n) / 4 <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} →
      envelopeB μ ρ z n ((y : ℝ) / n) ≤
        C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨D, hD, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  let K := max (4 * B) (2 * D)
  have hK : 0 < K := (mul_pos (by norm_num) hB).trans_le (le_max_left _ _)
  refine ⟨4 * K, by positivity, ?_⟩
  intro n z x y hn _hz hx hy hfail
  let t := (y : ℝ) / n
  let Q := envelopeB μ ρ z n t
  let r := ‖point (vtx n y) - point (0 : Vertex 1)‖
  let m := ∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P
  let a := Real.sqrt n * Real.log (2 + n)
  let b := Real.sqrt (n * x) + x
  have hQ : Q ≤ 4 * K * (a + b) := by
    by_contra! hlarge
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hx₀ := zero_le_one.trans hx
    have hr₀ : 0 ≤ r := norm_nonneg _
    have hr : r ≤ 3 * n := scWidth_norm_displacement_le n y hy
    have hv : (0 : Vertex 1) ≠ vtx n y := by
      intro he
      have hzero : (0 : ℤ) = n := congrArg Prod.fst he
      have hzero' : n = 0 := by exact_mod_cast hzero.symm
      omega
    have hlog : Real.log (2 + r) ≤ 2 * Real.log (2 + n) := calc
      _ ≤ Real.log ((2 + (n : ℝ)) ^ 2) :=
        Real.log_le_log (by linarith only [hr₀])
          (by nlinarith only [hr, hn', sq_nonneg (n : ℝ)])
      _ = _ := by rw [Real.log_pow]; norm_num
    have hlog₀ : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith only [hr₀])
    have hsr : Real.sqrt r ≤ 2 * Real.sqrt n := by
      simpa only [mul_one] using scWidth_sqrt_length_le hr hn₀ zero_le_one
    obtain ⟨hmlo, hmhi⟩ := hmean P hP μ hμ 0 (vtx n y) hv
    have hcenter : μ.val (point (vtx n y) - point (0 : Vertex 1)) = n * slopeCost μ t := by
      rw [point_zero, sub_zero, norm_point_vtx_eq_mul_slopeCost μ n hn y]
    rw [hcenter] at hmlo hmhi
    have hmean' : |m - n * slopeCost μ t| ≤ K * a := calc
      _ = m - n * slopeCost μ t := abs_of_nonneg (sub_nonneg.mpr hmlo)
      _ ≤ B * (Real.sqrt r * Real.log (2 + r)) := by linarith only [hmhi]
      _ ≤ B * ((2 * Real.sqrt n) * (2 * Real.log (2 + n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsr hlog hlog₀ (by positivity)) hB.le
      _ = 4 * B * a := by dsimp only [a]; ring
      _ ≤ K * a := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith only [hn'])))
    have hfluct : D * (Real.sqrt (r * x) + x) ≤ K * b := calc
      _ ≤ D * (2 * Real.sqrt (n * x) + x) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (scWidth_sqrt_length_le hr hn₀ hx₀) _) hD.le
      _ ≤ (2 * D) * b := by
        dsimp only [b]
        nlinarith only [mul_nonneg hD.le hx₀]
      _ ≤ K * b := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (Real.sqrt_nonneg _) hx₀)
    have hsub :
        {ω | Q / 4 < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t|} ⊆
        {ω | D * (Real.sqrt (r * x) + x) < |(passageTime ω 0 (vtx n y) : ℝ) - m|} := by
      intro ω hω
      change Q / 4 < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t| at hω
      change D * (Real.sqrt (r * x) + x) < |(passageTime ω 0 (vtx n y) : ℝ) - m|
      have htri := abs_sub_le (passageTime ω 0 (vtx n y) : ℝ) m (n * slopeCost μ t)
      linarith only [hlarge, hω, htri, hmean', hfluct]
    exact hfail.not_ge ((measure_mono hsub).trans (hconc P hP 0 (vtx n y) hv x hx))
  simpa only [a, b, ← add_assoc] using hQ

private theorem scWidth_sqrt_add_le {n : ℝ} (hn : 1 ≤ n) :
    Real.sqrt (2 + n) ≤ 2 * Real.sqrt n := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hn)]
  linarith only [hn]

private theorem scWidth_log_cost_le {n : ℝ} (hn : 1 ≤ n) :
    Real.sqrt n * Real.log (2 + n) ≤ 4 * n := by
  have hn₀ := zero_le_one.trans hn
  have hs := scWidth_sqrt_add_le hn
  have hlog := Real.log_le_rpow_div (x := 2 + n) (ε := 1 / 2) (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at hlog
  calc
    _ ≤ Real.sqrt n * (Real.sqrt (2 + n) / (1 / 2)) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * (4 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (Real.sqrt_nonneg _)
    _ = 4 * n := by rw [mul_left_comm, Real.mul_self_sqrt hn₀]

private theorem scWidth_log_cost_eventually_le {η : ℝ} (hη : 0 < η) :
    ∃ N : ℝ, ∀ n : ℝ, 1 ≤ n → N ≤ n → Real.sqrt n * Real.log (2 + n) ≤ η * n := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun n hn hnN => ?_⟩
  have hn₀ := zero_le_one.trans hn
  have hs := scWidth_sqrt_add_le hn
  have hlog := hN (2 + n) (by linarith only [hnN])
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  calc
    _ ≤ Real.sqrt n * ((η / 2) * Real.sqrt (2 + n)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlog) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * ((η / 2) * (2 * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs (half_pos hη).le) (Real.sqrt_nonneg _)
    _ = η * n := by rw [show (η / 2) * (2 * Real.sqrt n) = η * Real.sqrt n by ring,
      mul_left_comm, Real.mul_self_sqrt hn₀]

private theorem scWidth_violator_arithmetic {c C δ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hδ : 0 < δ) (M : ℝ) :
    ∃ A₁ : ℝ, 1 ≤ A₁ ∧ ∀ (n A x Q : ℝ), 1 ≤ n → A₁ ≤ A → 1 ≤ x →
      c * (A * x) ^ 2 ≤ Q →
      Q ≤ C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) →
      M ≤ n ∧ x ≤ δ * n ∧ Q ≤ δ * n := by
  let η := min 1 (min δ (δ / (3 * C)))
  have hη : 0 < η := lt_min zero_lt_one (lt_min hδ (div_pos hδ (by positivity)))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hηC : 3 * C * η ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N, hN⟩ := scWidth_log_cost_eventually_le hη
  let K := 7 * C / c
  have hK : 0 < K := by positivity
  let B := max (max M N) (η ^ 2)⁻¹
  have hB : 0 < B := (inv_pos.mpr (pow_pos hη 2)).trans_le (le_max_right _ _)
  refine ⟨max 1 (Real.sqrt (K * B)), le_max_left _ _, ?_⟩
  intro n A x Q hn hA hx hlo hhi
  have hn₀ := zero_le_one.trans hn
  have hx₀ := zero_le_one.trans hx
  have hsq : K * B ≤ A ^ 2 := by
    rw [← Real.sq_sqrt (mul_nonneg hK.le hB.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hA) 2
  have hsqrt : Real.sqrt (n * x) ≤ n + x :=
    (Real.sqrt_le_left (add_nonneg hn₀ hx₀)).mpr
      (by nlinarith only [sq_nonneg n, sq_nonneg x, mul_nonneg hn₀ hx₀])
  have hgrowth : Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x ≤ 7 * (n * x) := by
    nlinarith only [scWidth_log_cost_le hn, hsqrt,
      mul_le_mul_of_nonneg_left hx hn₀, mul_le_mul_of_nonneg_right hn hx₀]
  have hAx : A ^ 2 * x ≤ K * n := by
    have hscaled : (c * (A ^ 2 * x)) * x ≤ (7 * C * n) * x := calc
      _ = c * (A * x) ^ 2 := by ring
      _ ≤ Q := hlo
      _ ≤ C * (7 * (n * x)) := hhi.trans (mul_le_mul_of_nonneg_left hgrowth hC.le)
      _ = _ := by ring
    apply le_of_mul_le_mul_left _ hc
    calc
      c * (A ^ 2 * x) ≤ 7 * C * n := le_of_mul_le_mul_right hscaled (zero_lt_one.trans_le hx)
      _ = c * (K * n) := by
        dsimp only [K]
        rw [← mul_assoc, mul_comm c, div_mul_cancel₀ _ hc.ne']
  have hBx : B * x ≤ n := by
    apply le_of_mul_le_mul_left _ hK
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsq hx₀).trans hAx
  have hBn : B ≤ n := (le_mul_of_one_le_right hB.le hx).trans hBx
  have hxsmall : x ≤ η ^ 2 * n := by
    have hη₂ := pow_pos hη 2
    have he := mul_le_mul_of_nonneg_right (le_max_right (max M N) ((η ^ 2)⁻¹)) hx₀
    rw [mul_comm (η ^ 2) n]
    apply (div_le_iff₀ hη₂).mp
    rw [div_eq_inv_mul]
    exact he.trans hBx
  have hηsq : η ^ 2 ≤ η := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hη₁ hη.le
  have hxη : x ≤ η * n := hxsmall.trans (mul_le_mul_of_nonneg_right hηsq hn₀)
  have hroot : Real.sqrt (n * x) ≤ η * n := by
    apply (Real.sqrt_le_left (mul_nonneg hη.le hn₀)).mpr
    calc
      n * x ≤ n * (η ^ 2 * n) := mul_le_mul_of_nonneg_left hxsmall hn₀
      _ = (η * n) ^ 2 := by ring
  have hbase := hN n hn (((le_max_right M N).trans (le_max_left _ _)).trans hBn)
  refine ⟨((le_max_left M N).trans (le_max_left _ _)).trans hBn,
    hxη.trans (mul_le_mul_of_nonneg_right hηδ hn₀), ?_⟩
  calc
    Q ≤ C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x) := hhi
    _ ≤ C * (η * n + η * n + η * n) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hbase hroot) hxη) hC.le
    _ = (3 * C * η) * n := by ring
    _ ≤ δ * n := mul_le_mul_of_nonneg_right hηC hn₀

theorem sc_violator_small_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ A₁ : ℝ, 1 ≤ A₁ ∧ ∀ (n : ℕ) (A x : ℝ) (y : ℤ), 1 ≤ n → A₁ ≤ A → 1 ≤ x →
      |(y : ℝ)| ≤ 2 * n →
      ENNReal.ofReal (Real.exp (-x)) < P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} →
      1 / ε ≤ n ∧ x ≤ ε * n ∧ envelopeB μ ρ (A * x) n ((y : ℝ) / n) ≤ ε * n ∧
        scWidth μ n ((y : ℝ) / n) (envelopeB μ ρ (A * x) n ((y : ℝ) / n)) ≤ ε * n := by
  intro ε hε
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨d, hd, hgap⟩ := exists_le_secondDiff_of_strictConvex μ hS 2 ε hε
  obtain ⟨c, _, hc, _, henv⟩ := envelopeB_bounds μ hρ hρ'.le
  obtain ⟨C, hC, hviol⟩ := sc_violator_le_of_atom_lt_half F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ ρ hρ hρ'
  let δ := min ε (d / 2)
  have hδ : 0 < δ := lt_min hε (half_pos hd)
  obtain ⟨A₁, hA₁, hsmall⟩ := scWidth_violator_arithmetic hc hC hδ (1 / ε)
  refine ⟨A₁, hA₁, ?_⟩
  intro n A x y hn hA hx hy hfail
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hz : 1 ≤ A * x := one_le_mul_of_one_le_of_one_le (hA₁.trans hA) hx
  let t := (y : ℝ) / n
  let Q := envelopeB μ ρ (A * x) n t
  let w := scWidth μ n t Q
  have ht : |t| ≤ 2 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀]
    exact hy
  have hfloor := (henv t (ht.trans (by norm_num)) (A * x) n hz hn₁).1
  have hlo : c * (A * x) ^ 2 ≤ Q := calc
    _ ≤ c * (A * x) ^ 2 * (n : ℝ) ^ ρ :=
      le_mul_of_one_le_right (mul_nonneg hc.le (sq_nonneg _))
        (Real.one_le_rpow hn₁ hρ.le)
    _ ≤ Q := hfloor
  have hQ : 0 < Q := (mul_pos hc (pow_pos (zero_lt_one.trans_le hz) 2)).trans_le hlo
  obtain ⟨hnM, hxδ, hQδ⟩ := hsmall n A x Q hn₁ hA hx hlo (hviol n (A * x) x y hn hz hx hy hfail)
  have hδε : δ ≤ ε := min_le_left _ _
  refine ⟨hnM, hxδ.trans (mul_le_mul_of_nonneg_right hδε hn₀.le),
    hQδ.trans (mul_le_mul_of_nonneg_right hδε hn₀.le), ?_⟩
  have heq : n * secondDiff μ t (w / n) = Q := (scWidth_spec μ hn₀ hQ t).2
  by_contra! hlt
  have harg : ε ≤ w / n := (le_div_iff₀ hn₀).mpr (by simpa only [mul_comm] using hlt.le)
  have hsecond := (secondDiff_monotoneOn μ t) (mem_Ici.mpr hε.le)
    (mem_Ici.mpr (hε.le.trans harg)) harg
  have hdQ : n * d ≤ Q := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ((hgap t ht).trans hsecond) hn₀.le
  have hδd : δ < d := (min_le_right _ _).trans_lt (by linarith only [hd])
  exact (mul_lt_mul_of_pos_right hδd hn₀).not_ge (by
    simpa only [mul_comm] using hdQ.trans hQδ)

end FPPLattice

end
