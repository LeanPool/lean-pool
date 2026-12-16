/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact-open representatives of the attained penalized minimum. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal

theorem sc_tight_penalty_lipschitz {φ : ℝ → ℝ} {K : ℝ}
    (hd : ∀ s, DifferentiableAt ℝ φ s) (hK : ∀ s, |deriv φ s| ≤ K) (s t : ℝ) :
    |φ s - φ t| ≤ K * |s - t| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd u)
      (fun u _ => by simpa only [Real.norm_eq_abs] using hK u)
      convex_univ (mem_univ t) (mem_univ s)

private theorem sc_tight_coord_dist (z z' : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i - z' i| ≤ dist z z' := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (z - z') i

private theorem sc_tight_lipschitz_minimum (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (K : ℝ≥0) (hLip : ∀ l s t, |φ l s - φ l t| ≤ (K : ℝ) * |s - t|)
    (hmin : ∀ z, ∃ (i k : ℤ) (m : ℝ), b.penaltyPair μ 0 N φ ω z i k = (m : EReal) ∧
      b.penalized μ 0 N φ ω z = (m : EReal)) :
    LipschitzWith (2 * K) (fun z => (b.penalized μ 0 N φ ω z).toReal) := by
  have honedir (z z' : EuclideanSpace ℝ (Fin 2)) :
      (b.penalized μ 0 N φ ω z).toReal - (b.penalized μ 0 N φ ω z').toReal ≤
        (2 * (K : ℝ)) * dist z z' := by
    obtain ⟨i, k, m', hp', hm'⟩ := hmin z'
    obtain ⟨_, _, m, _, hm⟩ := hmin z
    let r := b.reduced μ (vtx 0 i) (vtx N k) (stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal
    have hu := b.sc_tight_penalized_le_pair μ N φ ω z i k
    rw [hm, b.sc_tight_penaltyPair_eq μ N hN, EReal.coe_le_coe_iff] at hu
    change m ≤ r + _ at hu
    rw [b.sc_tight_penaltyPair_eq μ N hN, EReal.coe_eq_coe_iff] at hp'
    change r + _ = m' at hp'
    have hcomp (l : Fin 2) (s : ℝ) :
        φ l (s - z l) - φ l (s - z' l) ≤ (K : ℝ) * dist z z' := by
      have hh := hLip l (s - z l) (s - z' l)
      rw [show s - z l - (s - z' l) = z' l - z l by ring] at hh
      rw [abs_sub_comm (z' l) (z l)] at hh
      exact (le_abs_self _).trans (hh.trans
        (mul_le_mul_of_nonneg_left (sc_tight_coord_dist z z' l) K.coe_nonneg))
    rw [hm, hm', EReal.toReal_coe, EReal.toReal_coe]
    linarith only [hu, hp', hcomp 0 (b.startHeight μ i), hcomp 1 (b.endHeight μ N k)]
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, abs_le]
  have h := honedir z' z
  rw [dist_comm z' z] at h
  exact ⟨by linarith only [h], honedir z z'⟩

theorem ScStripFrame.sc_tight_exists_representative (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (K : ℝ≥0)
    (hLip : ∀ l s t, |φ l s - φ l t| ≤ (K : ℝ) * |s - t|)
    (hφ : ∀ l s, |s| / 2 ≤ φ l s)
    (P : Measure (Config 1)) [IsFiniteMeasure P] (F : Measure ℝ≥0) (hP : IsIIDWeights P F)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (Z : Config 1 → ℝ) (hZ : Integrable Z P) (G : Set (Config 1))
    (hG : MeasurableSet G) (hae : ∀ᵐ ω ∂P, ω ∈ G)
    (hfree : ∀ ω ∈ G, ∀ i k, -Z ω - (|b.startHeight μ i| + |b.endHeight μ N k|) / 4 ≤
      b.freeKernel μ 0 N ω i k) :
    ∃ U : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ),
      Measurable U ∧ (∀ ω, LipschitzWith (2 * K) (U ω : _ → ℝ)) ∧
      (∀ ω ∈ G, ∀ z, b.penalized μ 0 N φ ω z = (U ω z : EReal) ∧
        ∃ i k, b.penaltyPair μ 0 N φ ω z i k = (U ω z : EReal)) ∧
      ∀ z, Integrable (fun ω => U ω z) P := by
  classical
  have hm (ω : Config 1) (hω : ω ∈ G) (z : EuclideanSpace ℝ (Fin 2)) :=
    b.sc_tight_exists_minimum μ N hN φ ω z (Z ω) (hfree ω hω) hφ
  have hlip (ω : Config 1) (hω : ω ∈ G) :=
    sc_tight_lipschitz_minimum b μ N hN φ ω K hLip (hm ω hω)
  let U (ω : Config 1) : C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    if hω : ω ∈ G then ⟨fun z => (b.penalized μ 0 N φ ω z).toReal, (hlip ω hω).continuous⟩
    else ContinuousMap.const _ 0
  have hUeval (z : EuclideanSpace ℝ (Fin 2)) :
      (fun ω => U ω z) = G.indicator (fun ω => (b.penalized μ 0 N φ ω z).toReal) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [U, hω]
  have hUmeas : Measurable U := ContinuousMap.measurable_iff_eval.mpr fun z => by
    rw [hUeval]
    exact (b.sc_tight_measurable_penalized μ N hN φ z).ereal_toReal.indicator hG
  have hU (ω : Config 1) (hω : ω ∈ G) (z : EuclideanSpace ℝ (Fin 2)) :
      b.penalized μ 0 N φ ω z = (U ω z : EReal) ∧
        ∃ i k, b.penaltyPair μ 0 N φ ω z i k = (U ω z : EReal) := by
    obtain ⟨i, k, m, hp, hcost⟩ := hm ω hω z
    have he : U ω z = m := by
      simp only [U, dite_eq_left hω, ContinuousMap.coe_mk, hcost, EReal.toReal_coe]
    exact ⟨he ▸ hcost, i, k, he ▸ hp⟩
  refine ⟨U, hUmeas, fun ω => ?_, hU, fun z => ?_⟩
  · by_cases hω : ω ∈ G
    · simpa only [U, dite_eq_left hω, ContinuousMap.coe_mk] using hlip ω hω
    · have hconst : U ω = ContinuousMap.const (EuclideanSpace ℝ (Fin 2)) 0 := by
        simp only [U, dite_eq_right hω]
      rw [hconst]
      exact LipschitzWith.const' (0 : ℝ)
  · let lower (ω : Config 1) := -Z ω - (|z 0| + |z 1|) / 2
    let upper (ω : Config 1) :=
      b.reduced μ (vtx 0 0) (vtx N 0) (stripTime 0 N ω (vtx 0 0) (vtx N 0)).toReal +
        (φ 0 (b.startHeight μ 0 - z 0) + φ 1 (b.endHeight μ N 0 - z 1))
    have hi₀ : Integrable lower P := hZ.neg.sub (integrable_const _)
    have hi₁ : Integrable upper P := by
      exact (((pow_integrable_stripTime_toReal F hF P hP hN 0 0).sub
        (integrable_const _)).div_const _).add (integrable_const _)
    apply (hi₀.abs.add hi₁.abs).mono' (((ContinuousMap.measurable_eval z).comp
      hUmeas).aestronglyMeasurable)
    filter_upwards [hae] with ω hω
    obtain ⟨hu, i, k, hp⟩ := hU ω hω z
    have hlo := b.sc_tight_pair_lower μ N φ ω z (hfree ω hω)
      (a := 1 / 2) (fun l s => by linarith only [hφ l s]) (by norm_num) i k
    rw [hp, EReal.coe_le_coe_iff] at hlo
    have hlow : lower ω ≤ U ω z := by
      dsimp only [lower]
      have hmass := add_nonneg (abs_nonneg (b.startHeight μ i)) (abs_nonneg (b.endHeight μ N k))
      linarith only [hlo, hmass]
    have hup := b.sc_tight_penalized_le_pair μ N φ ω z 0 0
    rw [hu, b.sc_tight_penaltyPair_eq μ N hN, EReal.coe_le_coe_iff] at hup
    change U ω z ≤ upper ω at hup
    change ‖U ω z‖ ≤ |lower ω| + |upper ω|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hlow, neg_abs_le (lower ω), abs_nonneg (upper ω)],
      by linarith only [hup, le_abs_self (upper ω), abs_nonneg (lower ω)]⟩

end FPPLattice
