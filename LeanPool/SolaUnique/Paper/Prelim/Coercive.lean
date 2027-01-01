/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
public import LeanPool.SolaUnique.Paper.Prelim.Coercive.FluxContinuity

/-! # Prelim: Coercive -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:coercive`: growth implies coercivity with a constant uniform
in the dimension, open set, and field, and strong flux continuity on finite-volume subsets. -/
theorem lem_coercive (p : ℝ) (hp : 2 < p)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {n : ℕ} (hpn : p < n) (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Q a → SatisfiesGrowth Q p hp hpn ν Λ hν hνΛ a →
          (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
            ν / 2 * len z ^ p - C₀ ≤ dot (a x z) z) ∧
          (∀ (r : ℝ), p - 1 ≤ r →
            ∀ (D : Set (Fin n → ℝ)), D ⊆ Q → NullMeasurableSet D volume → volume D < ⊤ →
              ∀ (ξj : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (ξ : (Fin n → ℝ) → (Fin n → ℝ)),
                let μ := volume.restrict D
                let V (u : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :=
                  WithLp.toLp 2 (u x)
                let A (u : (Fin n → ℝ) → (Fin n → ℝ)) := V (fun x => a x (u x))
                (∀ j, MemLp (V (ξj j)) (ENNReal.ofReal r) μ) →
                MemLp (V ξ) (ENNReal.ofReal r) μ →
                Tendsto (fun j => eLpNorm (V (ξj j) - V ξ) (ENNReal.ofReal r) μ) atTop (𝓝 0) →
                (∀ j, MemLp (A (ξj j)) (ENNReal.ofReal (r / (p - 1))) μ) ∧
                MemLp (A ξ) (ENNReal.ofReal (r / (p - 1))) μ ∧
                Tendsto (fun j => eLpNorm (A (ξj j) - A ξ) (ENNReal.ofReal (r / (p - 1))) μ)
                  atTop (𝓝 0)) := by
  obtain ⟨C₀, hC₀, hLower⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
  refine ⟨C₀, hC₀, ?_⟩
  intro n hpn Q a ha hgrowth
  refine ⟨hLower hpn Q a ha hgrowth, ?_⟩
  intro r hr D hD hDm hDfin ξj ξ
  exact lem_coercive.flux_continuity p hp hpn ν Λ hν hνΛ Q a ha hgrowth
    r hr D hD hDm hDfin ξj ξ

end PLaplace.Paper

end
