/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseEnvelope
public import LeanPool.C182DirectionalRank.PhaseFrameReadback
public import LeanPool.C182DirectionalRank.PhaseTraceReadback
public import LeanPool.C182DirectionalRank.PhaseTraceUpper
public import LeanPool.C182DirectionalRank.PhaseSector
import Mathlib.Tactic

/-! Bounds uniform in phase when the three pockets share an open affine transversal. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ContinuousLinearMap C182TriadOp U22V
open C182Joint (Config)
open scoped InnerProductSpace CStarAlgebra ENNReal Topology

namespace C182FiniteTag

private theorem same_phase_excess {d : ℕ}
    (P Q : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3)))))
    (hs : ∀ U : Finset (Fin 3), commonMaskedHole P U = commonMaskedHole Q U) :
    commonMaskedExcess P = commonMaskedExcess Q := by
  simp only [commonMaskedExcess, hs]

/-- The native common-line crossover. One fixed singular-phase frame supplies
the lower bound for every phase. Both bounds hold on the actual common-mask
witness, with constants fixed before both the radius and phase. -/
theorem actual_round_phase_uniform_crossover_of_dependent_pi
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D + 2)) (hnu : ‖nu‖ = 1)
    (dep : ¬ LinearIndependent ℂ (fun i :
      actualLineVisible (Finset.univ : Finset (Fin 3)) Ω x nu =>
        unitPhaseTag (-1) i.val.val)) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (q : ℂ), ‖q‖ = 1 → (1/2 : ℝ) ≤ q.re →
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U =
              ∑' n, (-1 : ℝ) ^ n * modeCoefficient (unitPhaseTag (-(q ^ 3))) U Ω A R n) ∧
          c * R^(D+2) * nativePhaseEnvelope R (1-q.re) ≤ commonMaskedExcess P ∧
          commonMaskedExcess P ≤ C * R^(D+2) * nativePhaseEnvelope R (1-q.re) := by
  classical
  intro A S
  have hd : 0 < D+2 := by omega
  have meas (i : Fin 3) : MeasurableSet (Ω i) := (op i).measurableSet
  have hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ := volume)).ne
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  have hpi : ∀ i, ‖unitPhaseTag (-1) i‖ = 1 :=
    native_unitPhaseTag_norm (-1) (by simp)
  obtain ⟨cf, gam, hcf, hgam, hFrame⟩ :=
    actual_round_dependent_visible_low_rayleigh_frame a ha (unitPhaseTag (-1))
      hpi S Ω op bound sep x nu hnu dep
  obtain ⟨cPsi, hcPsi, hPsi⟩ := nativePhaseEnvelope_rate_lower hgam
  obtain ⟨cExp, hcExp, hUpper⟩ :=
    actual_nativePhase_measured_ceiling hd Ω A meas bound sep hA ma ab
  let K := 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A 1
  have hK : 0 ≤ K := by
    unfold K physicalTraceBudget
    positivity
  let C := (4*K+1)*max cExp 1
  have hC : 0 < C := mul_pos (by linarith only [hK])
    (zero_lt_one.trans_le (le_max_right _ _))
  refine ⟨cf*cPsi, C, mul_pos hcf hcPsi, hC, ?_⟩
  have tend : Tendsto (fun R : ℝ => Real.exp (-(gam*R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop' hgam tendsto_id)
  have hsmall : ∀ᶠ R : ℝ in atTop, Real.exp (-(gam*R)) < (3/40 : ℝ) :=
    tend.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 3/40))
  filter_upwards [hFrame, hsmall, eventually_ge_atTop (1:ℝ)] with R hV heps hR
  intro q hq hqr
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hLam, hLam1, _, _⟩ := nativeTriad_phase_bottom q hq hqr
  let eps := Real.exp (-(gam*R))
  let t := 1-q.re + (4/3 : ℝ)*eps
  have ht0 : 0 < t := add_pos_of_nonneg_of_pos hLam (by positivity)
  have ht : t ≤ 3/5 := by
    have he : eps < 3/40 := heps
    dsimp [t]
    linarith only [hLam1, he]
  obtain ⟨N, v, hN, hv, ray⟩ := hV
  obtain ⟨w, hw, wRay⟩ := actual_nativePhase_frame_from_pi hd Ω A meas bound sep hA ma ab
    R hR0 q hq hqr eps v hv ray
  have hu := native_unitPhaseTag_norm (-(q^3)) (by simp [hq])
  obtain ⟨P, hP, hMask, hLower⟩ := actual_frame_measured_log_lower hd (unitPhaseTag (-(q^3)))
    hu S Ω A meas bound sep hA ma ab R hR0 w hw t ht0 (ht.trans (by norm_num)) wRay
  obtain ⟨Q, _, hMaskQ, hUpQ⟩ := hUpper R hR q hq hqr
  have hSame : commonMaskedExcess P = commonMaskedExcess Q :=
    same_phase_excess P Q (fun U => (hMask U (Finset.subset_univ U)).2.trans
      (hMaskQ U (Finset.subset_univ U)).2.symm)
  have hEnv : 0 ≤ nativePhaseEnvelope R (1-q.re) := by
    let b := max (Real.exp (-R)) (1-q.re)
    have hb : 0 < b := (Real.exp_pos _).trans_le (le_max_left _ _)
    have hb1 : b ≤ 1 := max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR0.le))
      (hLam1.trans (by norm_num))
    change 0 ≤ 1 - Real.log b
    linarith only [Real.log_nonpos hb.le hb1]
  have hScalar : cPsi * nativePhaseEnvelope R (1-q.re) ≤ t-1-Real.log t := by
    have hCut : 1-q.re + (4/3 : ℝ)*Real.exp (-gam*R) ≤ 3/5 := by
      simpa only [t, eps, neg_mul] using ht
    simpa only [t, eps, neg_mul] using hPsi R _ hR0.le hLam hLam1 hCut
  have hPow : 0 ≤ R^(D+2) := pow_nonneg hR0.le _
  refine ⟨P, hP, hMask, ?_, ?_⟩
  · calc
      (cf*cPsi) * R^(D+2) * nativePhaseEnvelope R (1-q.re)
          = (cf*R^(D+2)) * (cPsi*nativePhaseEnvelope R (1-q.re)) := by ring
      _ ≤ (N:ℝ) * (t-1-Real.log t) :=
        mul_le_mul hN hScalar (mul_nonneg hcPsi.le hEnv) (by positivity)
      _ ≤ _ := hLower
  · have hK_R : 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R = K*R^(D+2) := by
      unfold K physicalTraceBudget
      rw [div_pow, one_div, inv_pow]
      ring
    have hEnvUpper := nativePhaseEnvelope_rate_upper (C := cExp) hR0.le hLam
      (hLam1.trans (by norm_num))
    rw [hSame]
    calc
      commonMaskedExcess Q ≤ 4 * nativePhaseEnvelope (cExp*R) (1-q.re) * (K*R^(D+2)) := by
        rw [neg_mul] at hUpQ
        change commonMaskedExcess Q ≤ 4 * nativePhaseEnvelope (cExp*R) (1-q.re) *
          (2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R) at hUpQ
        simpa only [hK_R] using hUpQ
      _ ≤ 4 * (max cExp 1 * nativePhaseEnvelope R (1-q.re)) * (K*R^(D+2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEnvUpper (by norm_num))
          (mul_nonneg hK hPow)
      _ = (4*K) * (max cExp 1 * R^(D+2) * nativePhaseEnvelope R (1-q.re)) := by ring
      _ ≤ (4*K+1) * (max cExp 1 * R^(D+2) * nativePhaseEnvelope R (1-q.re)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_right _ _)) hPow) hEnv)
      _ = _ := by dsimp [C]; ring

end C182FiniteTag
