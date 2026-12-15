/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseNoLine
import all LeanPool.C182DirectionalRank.PhaseNoLine
import all LeanPool.C182DirectionalRank.PhaseNoLineTags
import all LeanPool.C182DirectionalRank.PhaseTraceUpper
import LeanPool.C182DirectionalRank.U22V.VisibleGramFloor
import Mathlib.Tactic

/-! Bounds on proper-mask excess used in the signed three-pocket contrast. -/

@[expose] public section
noncomputable section

open MeasureTheory ContinuousLinearMap C182TriadOp U22V
open C182Joint (Config)
open scoped InnerProductSpace CStarAlgebra ComplexOrder ENNReal

namespace C182FiniteTag

private theorem actual_measured_independent_tags_ceiling
    {d m k : ℕ} (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (ind : LinearIndependent ℂ (fun i : S => u i.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧ commonMaskedHole P U =
          ∑' n, (-1 : ℝ)^n * modeCoefficient u U Ω A R n) ∧
        0 ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C * R^d := by
  classical
  obtain ⟨a, ha, hEnergy⟩ := independent_complex_tag_floor (fun i : S => u i.val) ind
  let beta := min a 1
  have hBeta : 0 < beta := lt_min ha zero_lt_one
  have hBeta1 : beta ≤ 1 := min_le_right _ _
  let K := 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A 1
  have hK : 0 ≤ K := by unfold K physicalTraceBudget; positivity
  have hFactor : 0 ≤ 4*(1-Real.log beta) := by linarith only [Real.log_nonpos hBeta.le hBeta1]
  refine ⟨4*(1-Real.log beta)*K, mul_nonneg hFactor hK, ?_⟩
  intro R hR
  let B := actualNormalizedB u unit S Ω A bound hA R
  have hB : IsSelfAdjoint B :=
    phase_model_selfAdjoint hd u unit S Ω A meas bound sep hA ma ab R hR
  have form : ∀ f, beta*‖f‖^2 ≤ (⟪f, B f⟫_ℂ).re := by
    intro f
    have lin (c : S → ℂ) :
        beta * (∑ i : S, ‖c i‖^2) ≤ ∑ s : Fin k, ‖∑ i : S, u i.val s*c i‖^2 := by
      have ht := hEnergy c
      rw [EuclideanSpace.norm_sq_eq] at ht
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
      have hs (s : Fin k) :
          (∑ i : S, c i • u i.val : EuclideanSpace ℂ (Fin k)) s =
            ∑ i : S, u i.val s * c i := by
        classical
        let eval := ((LinearMap.proj s).comp (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).toLinearMap)
        change eval (∑ i : S, c i • u i.val) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        change c i * u i.val s = u i.val s * c i
        exact mul_comm _ _
      simpa only [hs] using ht
    have h := actualNormalizedB_form_le_of_scalar_synthesis_le hd u u unit unit S Ω A meas bound
      sep hA ma ab R hR (-beta) 2 (fun c => by linarith only [lin c]) f
    change (⟪f,B f⟫_ℂ).re ≤ -beta*‖f‖^2 + 2*(⟪f,B f⟫_ℂ).re at h
    linarith only [h]
  obtain ⟨P, hP, hMasks, hlo, hUp⟩ := actual_measured_bounds_of_spectral_floor hd u unit S Ω A
    meas bound sep hA ma ab R hR beta hBeta hBeta1 hB (spectral_floor_of_form hB form)
  have hK_R : 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R = K*R^d := by
    unfold K physicalTraceBudget
    rw [div_pow, one_div, inv_pow]
    ring
  refine ⟨P, hP, hMasks, hlo, ?_⟩
  rw [hK_R, ← mul_assoc] at hUp
  exact hUp

/-- A proper subset has a radius-independent tag floor. Its measured
excess is bounded by order R^d even when read from a full triad witness at
an arbitrary phase. -/
theorem actual_proper_phase_excess_ceiling
    {d : ℕ} (hd : 0 < d)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (S : Finset (Fin 3)) (hS : S ≠ Finset.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ (z : ℂ), ‖z‖ = 1 →
      ∀ P : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3)))),
        (∀ U : Finset (Fin 3), commonMaskedHole P U =
          ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) →
        0 ≤ nativePhaseExcessOn P S ∧ nativePhaseExcessOn P S ≤ C * R^d := by
  classical
  have hm : ∃ i : Fin 3, i ∉ S := by
    by_contra h
    push Not at h
    exact hS (Finset.eq_univ_of_forall h)
  obtain ⟨i, hi⟩ := hm
  have ind := pi_tag_independent_of_missing (fun j : S => j.val)
    Subtype.val_injective ⟨i, fun j h => hi (h ▸ j.property)⟩
  obtain ⟨C, hC, hLocal⟩ := actual_measured_independent_tags_ceiling hd (unitPhaseTag (-1))
    (native_unitPhaseTag_norm (-1) (by simp)) S Ω A meas bound sep hA ma ab ind
  refine ⟨C, hC, ?_⟩
  intro R hR z hz P hp
  obtain ⟨Q, _, hq, hq0, hqUpper⟩ := hLocal R hR
  have hEq (U : Finset (Fin 3)) (hU : U ⊆ S) : commonMaskedHole P U = commonMaskedHole Q U := by
    have hn : U ≠ Finset.univ := fun he => hS (Finset.eq_univ_of_forall fun x => hU (he ▸
        Finset.mem_univ x))
    rw [hp U, (hq U hU).2]
    apply tsum_congr
    intro n
    rw [modeCoefficient_unitPhase_proper U hn z (-1) hz (by simp) Ω A R n]
  have same : nativePhaseExcessOn P S = commonMaskedExcess Q := by
    unfold nativePhaseExcessOn commonMaskedExcess
    rw [hEq S (Finset.Subset.refl _)]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    exact hEq {i} (Finset.singleton_subset_iff.mpr hi)
  rw [same]
  exact ⟨hq0, hqUpper⟩

end C182FiniteTag
