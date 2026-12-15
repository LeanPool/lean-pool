/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Explore.Search
public import LeanPool.FPPFluctuations.Shift.Explore.Rule
import LeanPool.FPPFluctuations.Strip.Metric

/-! Realized search histories rank unexplored cells by their original first arrival. -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory

namespace FPPFluctuations.Shift

open Strip

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Order the cells by a fixed natural number encoding, visiting source A before B in a tie. -/
def explorationRank {I : Type*} [Encodable I] (p : I × Bool) : ℕ :=
  2 * Encodable.encode p.1 + (!p.2).toNat

theorem explorationRank_injective {I : Type*} [Encodable I] :
    Function.Injective (explorationRank (I := I)) := by
  rintro ⟨i, l⟩ ⟨j, r⟩ h
  cases l <;> cases r
  · have hh : 2 * Encodable.encode i + 1 = 2 * Encodable.encode j + 1 := h
    have he : Encodable.encode i = Encodable.encode j := by omega
    exact Prod.ext (Encodable.encode_injective he) rfl
  · have hh : 2 * Encodable.encode i + 1 = 2 * Encodable.encode j + 0 := h
    omega
  · have hh : 2 * Encodable.encode i + 0 = 2 * Encodable.encode j + 1 := h
    omega
  · have hh : 2 * Encodable.encode i + 0 = 2 * Encodable.encode j + 0 := h
    have he : Encodable.encode i = Encodable.encode j := by omega
    exact Prod.ext (Encodable.encode_injective he) rfl

theorem exploration_searchScore_aemeasurable (X : Setting.{u} 1)
    (A : Array.SquareArray X.toNoiseModel) {m M n : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 0 ≤ n) (d : A.Ξ)
    (a b c : ℝ) (k : ℕ) (prev : Fin k → ExplorationIndex n) (p : ExplorationIndex n × Bool) :
    AEMeasurable (fun v => explorationScore M (explorationDensity X A M d prev v) a b c p)
      (Measure.infinitePi fun _ : Fin k => A.ν) := by
  exact (exploration_cellTime_aemeasurable _ (explorationDensity_measurable X A M d prev)
    (explorationDensity_bounds X A hm hX d prev) _ (pt_zero_mem_strip hn _)
    p.1.property).add aemeasurable_const

/-- Pull every fixed-history version equality back to the product law of the old array. -/
theorem exploration_ae_score_versions {Ξ I : Type*}
    [MeasurableSpace Ξ] [Countable I]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (R : Explore.ReadingRule I Ξ)
    (scores version : ExplorationScores I Ξ)
    (he : ∀ k prev p, (fun v => version k prev v p) =ᵐ[Measure.infinitePi fun _ : Fin k => ν]
      fun v => scores k prev v p) :
    ∀ᵐ W ∂(Measure.infinitePi fun _ : I => ν), ∀ k prev p,
      version k prev (Explore.readPrefix R W k) p = scores k prev (Explore.readPrefix R W k) p := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun prev => ae_all_iff.mpr fun p => ?_
  exact (exploration_measurePreserving_readPrefix ν R k).quasiMeasurePreserving.ae (he k prev p)

theorem explorationStep_original_min (X : Setting.{u} 1)
    (A : Array.SquareArray X.toNoiseModel) {m M n : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 0 ≤ n) {d : A.Ξ} (hd : d ∈ A.goodCell)
    (a b c : ℝ) [Infinite (ExplorationIndex n)] (rank : ExplorationIndex n × Bool → ℕ)
    (hr : Function.Injective rank) (version : ExplorationScores (ExplorationIndex n) A.Ξ)
    (ξ : ℤ × ℤ → A.Ξ) (hg : ∀ i, ξ i ∈ A.goodCell) (k : ℕ) (v : Fin k → A.Ξ)
    (hv : v = fun j : Fin k => ξ (explorationPrev rank hr version k v j).val)
    (he : ∀ p, version k (explorationPrev rank hr version k v) v p =
      explorationScore M (explorationDensity X A M d (explorationPrev rank hr version k v) v) a b c
        p)
    (q : ExplorationIndex n × Bool) (hq : q.1 ∉ range (explorationPrev rank hr version k v)) :
    explorationScore M (X.ρ (A.glue ξ)) a b c (explorationStep rank hr version k v) ≤
      explorationScore M (X.ρ (A.glue ξ)) a b c q := by
  let prev := explorationPrev rank hr version k v
  let σ := explorationDensity X A M d prev v
  let ρ := X.ρ (A.glue ξ)
  have hσ := explorationDensity_bounds X A hm hX d prev v
  have hρ : DensityBounds m M ρ :=
    ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
      fun x => (hX _ x).1, fun x => (hX _ x).2⟩
  have hag : ∀ x ∈ strip n, x ∉ explorationUnseen prev → ρ x = σ x := by
    intro x hx hx'
    have h := explorationDensity_eq_off X A M hd prev ξ hg x hx hx'
    change ρ x = explorationDensity X A M d prev (fun j => ξ (prev j)) x at h
    rw [← hv] at h
    exact h
  have hup : ∀ x ∈ strip n, ρ x ≤ σ x := by
    intro x hx
    by_cases h : x ∈ explorationUnseen prev
    · simpa only [σ, explorationDensity, ite_eq_left h] using (hX (A.glue ξ) x).2
    · exact (hag x hx h).le
  apply exploration_original_min hρ hσ hn a b c prev hup hag _ _ q hq
  intro r hrf
  have hfin (t : ℝ) : {p | p.1 ∉ range prev ∧ version k prev v p ≤ t}.Finite :=
    (explorationScore_finite hσ hn a b c t).subset fun p hp => by
      have hvp : version k prev v p ≤ t := hp.2
      change explorationScore M σ a b c p ≤ t
      exact (he p) ▸ hvp
  have hmin := explorationPick_min_of_finite rank hr (fun p => p.1 ∉ range prev)
    (exploration_exists_fresh prev) (version k prev v) hfin r hrf
  rw [← he, ← he, explorationStep_eq]
  exact hmin

end FPPFluctuations.Shift
