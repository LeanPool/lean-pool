/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.ALE
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopClockTails
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRankRigidity
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopLongIncrements
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryPreliminaryModulus

/-! # DAU-TL: package tail bounds for a parabolic Airy line ensemble

Wrappers of the Dauvergne–Virág bounds of the DOV package, with the package's hypotheses
discharged from `IsParabolicAiryLineEnsembleLaw` (`ale_package_hyps`):

* `ale_top_one_point_tails`: 3/2-power tails of `A₁(s) + s²` (`detrended_clock_top_tails`);
* `ale_rank_one_point_tail`: exponential two-sided tail of `Aᵢ(s) + s²` for each line
  (`detrended_clock_rank_tail`);
* `ale_top_increment_tail`: Gaussian tails of top-line increments, all durations
  (`dv_airy_top_increment_tail`);
* `ale_modulus`: the random modulus of line `k` on unit windows with Gaussian-tailed constant
  (`dv_airy_preliminary_modulus`). -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace KPZIdentification.Dau24.Tails

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs
  KPZIdentification.Dau24.Interface

/-- The detrended one-time vector `(Lᵢ(s) + s²)ᵢ`. -/
private def clockVec (s : ℝ) (L : LineEnsemble) : ℕ → ℝ := fun i => L i s + s ^ 2

private theorem measurable_clockVec (s : ℝ) : Measurable (clockVec s) :=
  Measurable.of_eval fun i => ((ContinuousMap.measurable_eval s).comp
    (measurable_pi_apply i)).add_const _

private theorem clockVec_rect {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) (s : ℝ) (r N : ℕ) (rank : Fin 1 → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) :
    Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
      (𝓝 ((P.map (clockVec s)).map (fun z (b : Fin (1 * r)) =>
        z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2))) := by
  obtain ⟨-, -, -, -, hrect⟩ := ale_package_hyps hP
  have h := hrect 1 r N (fun _ => s) (Subsingleton.strictMono _) rank hN
  convert h using 2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (Measurable.of_eval fun b => (measurable_pi_apply _).sub_const _)
    (measurable_clockVec s)]
  congr 1
  funext L b
  simp [clockVec]

/-- 3/2-power one-point tails of the detrended top line, uniform in the time. -/
theorem ale_top_one_point_tails :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ P : ProbabilityMeasure LineEnsemble,
      IsParabolicAiryLineEnsembleLaw P → ∀ s x : ℝ, 0 ≤ x →
      (P : Measure LineEnsemble).real {L | x < L 0 s + s ^ 2} ≤
          C * Real.exp (-d * x ^ (3 / 2 : ℝ)) ∧
      (P : Measure LineEnsemble).real {L | L 0 s + s ^ 2 ≤ -x} ≤
          C * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, d, hC, hd, h⟩ := detrended_clock_top_tails
  refine ⟨C, d, hC, hd, fun P hP s x hx => ?_⟩
  have h1 := h s x (P.map (clockVec s)) hx (clockVec_rect hP s)
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (measurable_clockVec s)
      (measurableSet_lt measurable_const (measurable_pi_apply 0)),
    map_measureReal_apply (measurable_clockVec s)
      (measurableSet_le (measurable_pi_apply 0) measurable_const)] at h1
  exact h1

/-- Exponential two-sided one-point tail of every line at every time (constants depending on the
line and the time). -/
theorem ale_rank_one_point_tail {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) (i : ℕ) (s : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : ℝ, 0 ≤ u →
      (P : Measure LineEnsemble).real {L | u < |L i s|} ≤ C * Real.exp (-(c * u)) := by
  obtain ⟨β, C, hβ, hC, h⟩ := detrended_clock_rank_tail
  let j : ℕ+ := ⟨i + 1, Nat.succ_pos i⟩
  set q : ℝ := (j.val : ℝ) ^ (-(1 : ℝ) / 3)
  set e : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * (j.val : ℝ) ^ ((2 : ℝ) / 3)
  have hj : (0 : ℝ) < j.val := by exact_mod_cast j.pos
  have hq : 0 < q := Real.rpow_pos_of_pos hj _
  have he : 0 ≤ e := by positivity
  -- `u > |L i s|` forces deviation `(u - s² - e)` of the detrended value.
  set b := s ^ 2 + e + q * (β * Real.log ((j.val : ℝ) + 1) + 1)
  have hlog : 0 ≤ Real.log ((j.val : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hb : 0 ≤ b := by positivity
  set c := 1 / (5 * q)
  have hc : 0 < c := by positivity
  refine ⟨(C + 1) * Real.exp (c * b), c, by positivity, hc, fun u hu => ?_⟩
  by_cases hub : b ≤ u
  · set m := (u - s ^ 2 - e) / q
    have hm : β * Real.log ((j.val : ℝ) + 1) < m := by
      rw [lt_div_iff₀ hq]
      have : b ≤ u := hub
      simp only [b] at this
      nlinarith
    have h1 := h s j m (P.map (clockVec s)) (clockVec_rect hP s) hm
    have hset : MeasurableSet {v : ℕ → ℝ | m * q ≤ |v (j.val - 1) + e|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply _).add_const _))
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (measurable_clockVec s) hset] at h1
    have hsub : {L : LineEnsemble | u < |L i s|} ⊆
        clockVec s ⁻¹' {v | m * q ≤ |v (j.val - 1) + e|} := by
      intro L hL
      have hmq : m * q = u - s ^ 2 - e := div_mul_cancel₀ _ hq.ne'
      change m * q ≤ |L i s + s ^ 2 + e|
      rw [hmq]
      have hL' : u < |L i s| := hL
      have h3 : |L i s| ≤ |L i s + s ^ 2 + e| + (s ^ 2 + e) := by
        have := abs_sub (L i s + s ^ 2 + e) (s ^ 2 + e)
        rwa [abs_of_nonneg (show 0 ≤ s ^ 2 + e by positivity),
          show L i s + s ^ 2 + e - (s ^ 2 + e) = L i s by ring] at this
      linarith
    refine (measureReal_mono hsub).trans (h1.trans ?_)
    have hexp : Real.exp (-m / 5) ≤ Real.exp (c * b) * Real.exp (-(c * u)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h5 : -m / 5 = -(c * (u - s ^ 2 - e)) := by simp only [m, c]; field_simp
      have h6 : s ^ 2 + e ≤ b := by simp only [b]; nlinarith [mul_nonneg hβ.le hlog]
      rw [h5]
      nlinarith
    calc C * Real.exp (-m / 5) ≤ C * (Real.exp (c * b) * Real.exp (-(c * u))) :=
          mul_le_mul_of_nonneg_left hexp hC.le
      _ ≤ (C + 1) * Real.exp (c * b) * Real.exp (-(c * u)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine measureReal_le_one.trans ?_
    have h1 : 1 ≤ Real.exp (c * b) * Real.exp (-(c * u)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [not_le.1 hub])
    rw [mul_assoc]
    nlinarith

/-- Gaussian tails of the detrended top-line increments, for all durations. -/
theorem ale_top_increment_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ P : ProbabilityMeasure LineEnsemble,
      IsParabolicAiryLineEnsembleLaw P → ∀ t s v : ℝ, 0 < s → 0 < v →
      (P : Measure LineEnsemble).real {L |
        v * Real.sqrt s < |(L 0 t + t ^ 2) - (L 0 (t + s) + (t + s) ^ 2)|} ≤
        Real.exp (C - d * v ^ 2) := by
  obtain ⟨C, d, hC, hd, h⟩ := dv_airy_top_increment_tail
  refine ⟨C, d, hC, hd, fun P hP t s v hs hv => ?_⟩
  obtain ⟨Q, hpad, hQ, hstrict, hrect⟩ := ale_package_hyps hP
  exact h Q hpad P hQ hstrict hrect t s v hs hv

/-- The random modulus of line `k` (`k ≥ 0`) on the unit window `[a, a + 1]`. -/
theorem ale_modulus :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ P : ProbabilityMeasure LineEnsemble,
      IsParabolicAiryLineEnsembleLaw P → ∀ (k : ℕ) (a : ℝ),
      ∃ M : LineEnsemble → ℝ, Measurable M ∧ (∀ L, 0 ≤ M L) ∧
        (∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t s : ℝ, 0 ≤ s →
          t ∈ Icc a (a + 1) → t + s ∈ Icc a (a + 1) →
          |(L k t + t ^ 2) - (L k (t + s) + (t + s) ^ 2)| ≤
            M L * Real.sqrt s * Real.sqrt (Real.log (2 / s))) ∧
        ∀ m : ℝ, 0 < m → (P : Measure LineEnsemble).real {L | m < M L} ≤
          Real.exp (C * ((k : ℝ) + 1) - d * m ^ 2) := by
  obtain ⟨C, d, hC, hd, h⟩ := dv_airy_preliminary_modulus
  refine ⟨C, d, hC, hd, fun P hP k a => ?_⟩
  obtain ⟨Q, hpad, hQ, hstrict, hrect⟩ := ale_package_hyps hP
  have h1 := h Q hpad P hQ hstrict hrect ⟨k + 1, Nat.succ_pos k⟩ a
  simpa only [PNat.mk_coe, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using h1

end KPZIdentification.Dau24.Tails

end
