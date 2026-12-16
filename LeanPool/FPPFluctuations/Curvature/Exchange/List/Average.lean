/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.List.Tail
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Selection of a single spaced list by averaging its failure mass and an additional cost
(pl:5134–5137). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem uniformOn_blockPick_average_indicator {B J : ℕ}
    (T : Set (Fin J → Fin B)) :
    uniformOn univ T =
      (∑ s : Fin J → Fin B, T.indicator (1 : (Fin J → Fin B) → ℝ≥0∞) s) /
        (B : ℝ≥0∞) ^ J := by
  classical
  let S : Finset (Fin J → Fin B) := Finset.univ.filter (· ∈ T)
  have hS : (S : Set (Fin J → Fin B)) = T := by ext s; simp [S]
  rw [uniformOn_univ, ← hS, Measure.count_apply_finset, Fintype.card_pi_const,
    Fintype.card_fin, Nat.cast_pow]
  simp only [Set.indicator, Pi.one_apply, Finset.sum_boole]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun s _ => by simp [S])

private theorem lintegral_blockPick_average {B J : ℕ} (m : Measure Ω)
    (f : (Fin J → Fin B) → Ω → ℝ≥0∞) (hf : ∀ s, Measurable (f s)) :
    (∫⁻ x, (∑ s, f s x) / (B : ℝ≥0∞) ^ J ∂m) =
      (∑ s, ∫⁻ x, f s x ∂m) / (B : ℝ≥0∞) ^ J := by
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul, lintegral_finsetSum _ (fun s _ => hf s)]
  exact Finset.measurable_sum _ fun s _ => hf s

private theorem measurableSet_blockPick_hits {B J : ℕ} (s : Fin J → Fin B)
    (Fail : Ω → Finset ℕ) (hFail : ∀ i, MeasurableSet {x | i ∈ Fail x}) :
    MeasurableSet
      {x | (J : ℝ) / 2 ≤ ((Finset.univ.filter fun j => blockPick B s j ∈ Fail x).card : ℝ)} := by
  have hm : Measurable Fail := measurable_finset_iff.mpr fun i => measurableSet_setOfPred.mp (hFail
    i)
  apply measurableSet_le measurable_const
  exact (measurable_of_countable
    (fun F : Finset ℕ => ((Finset.univ.filter fun j => blockPick B s j ∈ F).card : ℝ))).comp hm

private theorem lintegral_blockPick_failureProb_le {B J : ℕ} (m : Measure Ω)
    (U : Set Ω) (hU : MeasurableSet U) (E : (Fin J → Fin B) → Set Ω)
    (hE : ∀ s, MeasurableSet (E s)) (q : ℝ≥0∞)
    (htail : ∀ x ∈ U, uniformOn univ {s | x ∈ E s} ≤ q) :
    (∑ s, m (E s)) / (B : ℝ≥0∞) ^ J ≤ m Uᶜ + q * m univ := by
  let f (s : Fin J → Fin B) (x : Ω) : ℝ≥0∞ := (E s).indicator 1 x
  have hf (s : Fin J → Fin B) : Measurable (f s) :=
    measurable_const.indicator (hE s)
  let p (x : Ω) := (∑ s, f s x) / (B : ℝ≥0∞) ^ J
  have hp (x : Ω) : p x = uniformOn univ {s | x ∈ E s} := by
    simpa only [p, f, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq] using
      (uniformOn_blockPick_average_indicator {s : Fin J → Fin B | x ∈ E s}).symm
  have hInt : (∫⁻ x, p x ∂m) = (∑ s, m (E s)) / (B : ℝ≥0∞) ^ J := by
    rw [lintegral_blockPick_average m f hf]
    simp_rw [f, lintegral_indicator_one (hE _)]
  rw [← hInt, ← lintegral_add_compl p hU]
  calc
    (∫⁻ x in U, p x ∂m) + ∫⁻ x in Uᶜ, p x ∂m ≤
        (∫⁻ _ in U, q ∂m) + ∫⁻ _ in Uᶜ, (1 : ℝ≥0∞) ∂m := by
      apply add_le_add
      · apply lintegral_mono_ae
        exact (ae_restrict_iff' hU).mpr (ae_of_all _ fun x hx => (hp x).trans_le (htail x hx))
      · apply lintegral_mono
        intro x
        rw [hp]
        exact prob_le_one
    _ ≤ _ := by
      simp only [setLIntegral_const, one_mul, add_comm (m Uᶜ)]
      have hmass : m U ≤ m univ := measure_mono (subset_univ U)
      gcongr

/-- Averaging over lists (pl:5136): with the constants of `exists_uniformOn_blockPick_hits_le`,
some list is good for all but `m(Uᶜ) + C e^{-cJ} m(Ω)` of the mass. -/
theorem exists_blockPick_measure_hits_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (B J : ℕ) [NeZero B] (m : Measure Ω) [IsFiniteMeasure m]
      (U : Set Ω) (Fail : Ω → Finset ℕ), MeasurableSet U →
      (∀ i, MeasurableSet {x | i ∈ Fail x}) →
      (∀ x ∈ U, ((Fail x).card : ℝ) ≤ (B : ℝ) * (J + 1) / 5) →
      ∀ g : (Fin J → Fin B) → Ω → ℝ≥0∞, (∀ s, Measurable (g s)) →
      ∃ s : Fin J → Fin B,
        m {x | (J : ℝ) / 2 ≤ ((Finset.univ.filter fun j => blockPick B s j ∈ Fail x).card : ℝ)} +
            ∫⁻ x, g s x ∂m ≤
          m Uᶜ + ENNReal.ofReal (C * Real.exp (-c * J)) * m Set.univ +
            ∫⁻ x, (∑ s', g s' x) / (B : ℝ≥0∞) ^ J ∂m := by
  obtain ⟨c, C, hc, hC, htail⟩ := exists_uniformOn_blockPick_hits_le
  refine ⟨c, C, hc, hC, ?_⟩
  intro B J _ m _ U Fail hU hFail hsparse g hg
  let E (s : Fin J → Fin B) : Set Ω :=
    {x | (J : ℝ) / 2 ≤ ((Finset.univ.filter fun j => blockPick B s j ∈ Fail x).card : ℝ)}
  let q := ENNReal.ofReal (C * Real.exp (-c * J))
  let N := (B : ℝ≥0∞) ^ J
  let rhs := m Uᶜ + q * m univ + ∫⁻ x, (∑ s, g s x) / N ∂m
  have hfailMean : (∑ s, m (E s)) / N ≤ m Uᶜ + q * m univ :=
    lintegral_blockPick_failureProb_le m U hU E
      (fun s => measurableSet_blockPick_hits s Fail hFail) q
      (fun x hx => htail B J (Fail x) (hsparse x hx))
  have hcostMean : (∑ s, ∫⁻ x, g s x ∂m) / N = ∫⁻ x, (∑ s, g s x) / N ∂m :=
    (lintegral_blockPick_average m g hg).symm
  have hMean : (∑ s, (m (E s) + ∫⁻ x, g s x ∂m)) / N ≤ rhs := by
    rw [Finset.sum_add_distrib, ENNReal.add_div, hcostMean]
    exact add_le_add hfailMean le_rfl
  have hN0 : N ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne B)
  have hNtop : N ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top B)
  have hSum := (ENNReal.div_le_iff' hN0 hNtop).mp hMean
  have hConst : (∑ _s : Fin J → Fin B, rhs) = N * rhs := by
    simp [Finset.sum_const, nsmul_eq_mul, N]
  rw [← hConst] at hSum
  obtain ⟨s, _, hs⟩ := ENNReal.exists_le_of_sum_le Finset.univ_nonempty hSum
  exact ⟨s, hs⟩

end FPPCurvature
