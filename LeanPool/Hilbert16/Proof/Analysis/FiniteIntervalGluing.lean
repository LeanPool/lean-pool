/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Basic

/-! # Joining integral curves on two adjacent closed intervals

Source: §2.4, lines 269–280, expanding the concatenation of corner and regular passages.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace Hilbert16

/-- Matching integral curves on adjacent closed intervals glue, including their seam.

Source: §2.4, lines 269–280. DAG: G11B_FiniteIntervalGluing.
Proof: select the first curve at times at most b, and the second afterwards. At b,
their within derivatives have the same value because their states match. The union
of the two derivative domains is the whole interval. Away from b, the selected
curve agrees locally with the glued curve, so its within derivative transfers.
Only non-strict endpoint inequalities are needed, including degenerate intervals.
-/
theorem finiteIntervalGluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (α β : ℝ → E)
    (hα : IsIntegralCurveOn α v (Icc a b)) (hβ : IsIntegralCurveOn β v (Icc b c))
    (hjoin : α b = β b) :
    ∃ γ : ℝ → E, IsIntegralCurveOn γ v (Icc a c) ∧
      EqOn γ α (Icc a b) ∧ EqOn γ β (Icc b c) := by
  let γ : ℝ → E := fun t ↦ if t ≤ b then α t else β t
  have hleft : EqOn γ α (Icc a b) := fun t ht ↦ ite_eq_left ht.2
  have hright : EqOn γ β (Icc b c) := by
    intro t ht
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst t
      exact (ite_eq_left le_rfl).trans hjoin
    · exact ite_eq_right h
  refine ⟨γ, ?_, hleft, hright⟩
  intro t ht
  rcases lt_trichotomy t b with hlt | hequal | hgt
  · have heq : γ =ᶠ[𝓝 t] α :=
      (eventually_lt_nhds hlt).mono (fun x hx ↦ ite_eq_left hx.le)
    have hmem : Icc a b ∈ 𝓝[Icc a c] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)]
        with x hx hxb
      exact ⟨hx.1, hxb⟩
    have hd := (hα t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
    exact (hd.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
      heq.self_of_nhds).congr_deriv (by rw [heq.self_of_nhds])
  · subst t
    have hl := (hα b ⟨hab, le_rfl⟩).congr_of_mem (fun x hx ↦ hleft hx) ⟨hab, le_rfl⟩
    have hr := (hβ b ⟨le_rfl, hbc⟩).congr_of_mem (fun x hx ↦ hright hx) ⟨le_rfl, hbc⟩
    rw [← hleft ⟨hab, le_rfl⟩] at hl
    rw [← hright ⟨le_rfl, hbc⟩] at hr
    simpa only [Icc_union_Icc_eq_Icc hab hbc] using hl.union hr
  · have heq : γ =ᶠ[𝓝 t] β :=
      (eventually_gt_nhds hgt).mono (fun x hx ↦ ite_eq_right (not_le.mpr hx))
    have hmem : Icc b c ∈ 𝓝[Icc a c] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hgt)]
        with x hx hxb
      exact ⟨hxb, hx.2⟩
    have hd := (hβ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
    exact (hd.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
      heq.self_of_nhds).congr_deriv (by rw [heq.self_of_nhds])

end Hilbert16
