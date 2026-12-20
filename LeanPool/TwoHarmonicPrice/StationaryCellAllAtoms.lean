/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryFreeBrownianCell

/-! All generators of the Appendix B epigraph have actual stationary
midpoint-Markov cell sequences at the same prescribed positive mobilities. -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.StationaryExp

/-- Requires stationary cells with exact mobility and prescribed normalized moment and energy
limits. -/
def CellSequence (m : ℕ → ℝ) (v : FrontierTriple) : Prop :=
  ∃ L : ℝ,
    ∃ _hL : Fact (0 < L),
      ∃ (ρ : ℕ → ℝ → ℝ) (ε b : ℕ → ℝ) (d : ℕ → AddCircle L →ᵇ ℝ) (lo : ℕ → ℝ) (lp :
        ∀ k, 0 < lo k) (dl : ∀ k x, lo k ≤ d k x),
        (∀ k,
            ContDiff ℝ ∞ (ρ k) ∧
              Periodic (ρ k) L ∧
                (∫ t in 0..L, ρ k t) = L ∧
                  0 < ε k ∧
                    ε k < m k ∧
                      (∀ x : ℝ, d k (x : AddCircle L) = ρ k x) ∧
                        (∀ t,
                            0 < ρ k t ∧
                              (Cell.tiltedCellMobility (ρ k t) (m k - ε k) (ε k)).PosDef) ∧
                          SmoothCell.visibleMean L (m k - ε k) (ε k) (ρ k) = m k) ∧
          (∀ k,
              let law :=
                nativeUpperCellTimeChangedTrajectoryLaw L (d k) (lp k) (dl k) (b k)
                  (m k - ε k) (ε k)
              TorusLiftedStationary (upperCellPeriod L) law ∧
                ∀ h,
                  TorusPathMarkovAtMidpoint (upperCellPeriod L)
                    (torusDurationLaw (upperCellPeriod L) law h)) ∧
            Tendsto
                (fun k => SmoothCell.coefficientEntropy L (m k - ε k) (ε k) (b k) (ρ k) / m k)
                atTop (𝓝 v.2.2) ∧
              ∀ n : ℕ,
                n = 1 ∨ n = 2 →
                  Tendsto
                    (fun k =>
                      (1 -
                          nativeStationaryCorrelation L (d k) (lp k) (dl k) (b k) (m k - ε k)
                            (ε k) (n : ℤ)) /
                        m k)
                    atTop (𝓝 (if n = 1 then v.1 else v.2.1))

variable {m : ℕ → ℝ} (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0))
include hm hm0

theorem excursion_sequence {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) :
    CellSequence m (frontierMoment 1 L u, frontierMoment 2 L u, frontierEnergy L u) := by
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨ρ, e, d, lo, lp, dl, hc, hs, hE, hC⟩ :=
    stationary_exact_mean_cell_frontier (L := L) hu hm hm0
  refine
    ⟨L, ‹Fact (0 < L)›, ρ, e, (fun k => Cell.drift (m k - e k) L u), d, lo, lp, dl, ?_, ?_,
      hE, ?_⟩
  · intro k
    obtain ⟨a, b, c, h, h', _, j, l, t⟩ := hc k
    exact ⟨a, b, c, h, h', j, l, t⟩
  · intro k
    obtain ⟨_, _, _, he, hlt, _⟩ := hc k
    exact
      ⟨hs k,
        nativeUpperCellTimeChangedTrajectoryLaw_midpointMarkov L (d k) (lp k) (dl k) _
          (sub_pos.mpr hlt) he⟩
  · rintro n (rfl | rfl)
    · exact hC 1 (Or.inl rfl)
    · exact hC 2 (Or.inr rfl)

theorem brownian_sequence : CellSequence m (1, 4, 0) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine
    ⟨1, ‹Fact (0 < (1 : ℝ))›, (fun _ _ => 1), (fun k => m k / 2), (fun _ => 0),
      (fun _ => unitDensity 1), (fun _ => 1), fun _ => zero_lt_one, fun _ _ => le_rfl, ?_, ?_,
      ?_, ?_⟩
  · intro k
    have h := hm k
    refine
      ⟨contDiff_const, fun _ => rfl, by simp, half_pos h, half_lt_self h, fun _ => rfl,
        fun _ =>
        ⟨zero_lt_one,
          Cell.tiltedCellMobility_posDef zero_lt_one (sub_pos.mpr (half_lt_self h))
            (half_pos h)⟩,
        ?_⟩
    rw [SmoothCell.visibleMean_eq zero_lt_one (fun _ _ => zero_lt_one), sub_add_cancel]
  · intro k
    exact
      ⟨nativeUpperCellTimeChangedTrajectoryLaw_stationary 1 (unitDensity 1) zero_lt_one
          (fun _ => le_rfl) _ _ _,
        nativeUpperCellTimeChangedTrajectoryLaw_midpointMarkov 1 (unitDensity 1) zero_lt_one
          (fun _ => le_rfl) _ (sub_pos.mpr (half_lt_self (hm k))) (half_pos (hm k))⟩
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [SmoothCell.coefficientEntropy_eq zero_lt_one (sub_pos.mpr (half_lt_self (hm k)))
        (half_pos (hm k)) (fun _ _ => zero_lt_one)]
    simp
  · intro n hn
    have h := stationary_brownian_limit 1 hm hm0 n
    have e (x : ℝ) : x - x / 2 = x / 2 := by ring
    simp_rw [e]
    rcases hn with rfl | rfl <;> norm_num at h ⊢ <;> exact h

theorem stationary_all_frontier_atoms (g : FrontierGenerator) :
    CellSequence m (frontierVector g) := by
  cases g with
  | excursion L u hL _ hu => exact excursion_sequence hm hm0 hL hu
  | brownian => exact brownian_sequence hm hm0
  |
    null =>
    have h := excursion_sequence hm hm0 (show 0 < 2 * Real.pi by positivity) (le_refl (0 : ℝ))
    have h₁ : frontierMoment 1 (2 * Real.pi) 0 = 0 := by simp [frontierMoment]
    have h₂ : frontierMoment 2 (2 * Real.pi) 0 = 0 := by
      norm_num [frontierMoment, Real.cos_two_mul]
    rw [h₁, h₂, show frontierEnergy (2 * Real.pi) 0 = 0 by simp [frontierEnergy]] at h
    exact h

end C201.AppendixB.StationaryExp
