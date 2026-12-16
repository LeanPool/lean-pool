/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Transfer from estimates for data at every integer length to estimates uniform over a box. -/

public section

open Filter
open scoped ENNReal Topology

namespace FPPLattice

/-- Fill the lengths outside an extracted sequence by any admissible data with
vanishing width ratio. The resulting estimate is uniform over the original box. -/
theorem int_pin_eventually_uniform_of_full_sequence {α β : Type*}
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (box : ℕ → β → Prop) (data : ℕ → β → α) (fill : ℕ → α)
    (good : ℕ → α → Prop) (ratio : ℕ → α → ℝ) (bad : ℕ → α → ℝ≥0∞)
    (hfill : ∀ᶠ n in atTop, good n (fill n))
    (hfillRatio : Tendsto (fun n => ratio n (fill n)) atTop (𝓝 0))
    (hgood : ∀ᶠ j in atTop, ∀ b, box j b → good (N j) (data j b))
    (hratio : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ b, box j b →
      |ratio (N j) (data j b)| < δ)
    (hfull : ∀ d : ℕ → α, (∀ᶠ n in atTop, good n (d n)) →
      Tendsto (fun n => ratio n (d n)) atTop (𝓝 0) →
      Tendsto (fun n => bad n (d n)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ b, box j b → bad (N j) (data j b) ≤ ε := by
  classical
  by_contra he
  have hf : ∃ᶠ j in atTop, ∃ b, box j b ∧ ε < bad (N j) (data j b) := by
    intro hh
    apply he
    filter_upwards [hh] with j hj b hb
    exact le_of_not_gt fun h => hj ⟨b, hb, h⟩
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ, hψ, hmono⟩ :=
    strictMono_subseq_of_tendsto_atTop (hN.comp hφ.tendsto_atTop)
  let J := φ ∘ ψ
  let L := N ∘ J
  have hL : StrictMono L := hmono
  have hJ : Tendsto J atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  choose b hb hb' using fun k => hbad (ψ k)
  let d : ℕ → α := Function.extend L (fun k => data (J k) (b k)) fill
  have hd (k : ℕ) : d (L k) = data (J k) (b k) := hL.injective.extend_apply _ _ _
  have hx {Q : ℕ → α → Prop} (hq : ∀ᶠ n in atTop, Q n (fill n))
      (hs : ∀ᶠ k in atTop, Q (L k) (data (J k) (b k))) : ∀ᶠ n in atTop, Q n (d n) := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp hs
    filter_upwards [hq, eventually_ge_atTop (L K)] with n hqn hn
    by_cases hw : ∃ k, L k = n
    · obtain ⟨k, rfl⟩ := hw
      rw [hd]
      exact hK k (hL.le_iff_le.mp hn)
    · rw [show d n = fill n from Function.extend_apply' _ _ _ hw]
      exact hqn
  have hdgood : ∀ᶠ n in atTop, good n (d n) := hx hfill (by
    filter_upwards [hJ.eventually hgood] with k hk
    exact hk (b k) (hb k))
  have hdratio : Tendsto (fun n => ratio n (d n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hh := Metric.tendsto_nhds.mp hfillRatio δ hδ
    simp only [Real.dist_eq, sub_zero] at hh ⊢
    exact hx (Q := fun n x => |ratio n x| < δ) hh (by
      filter_upwards [hJ.eventually (hratio δ hδ)] with k hk
      exact hk (b k) (hb k))
  have hlimit := (hfull d hdgood hdratio).comp hL.tendsto_atTop
  have hle := hlimit.eventually_lt_const hε
  obtain ⟨k, hk⟩ := hle.exists
  change bad (L k) (d (L k)) < ε at hk
  rw [hd] at hk
  exact (not_lt_of_ge hk.le) (hb' k)

end FPPLattice
