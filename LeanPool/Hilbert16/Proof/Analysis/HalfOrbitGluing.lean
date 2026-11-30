/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Basic

/-! # Gluing two halves of a real orbit -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace Hilbert16

/-- Glue a backward solution and a finite solution at a common endpoint, retaining
both closed pieces. Source: §2.3 lines 232–250 of the source paper, the branch
continuation step expanded in G05_ConnectionBranchesOnIsolatedSection.

Proof: use the first curve through the joining time and the second afterwards.
Away from the join the selected curve agrees locally with the glued curve. At the
join the two one-sided derivatives coincide, since both are the vector field at
the common value. Their union is the derivative within the whole half-line.
No uniqueness or extension across either outer endpoint is required.
DAG node: G05_HalfOrbitGluing. -/
theorem halfOrbitGluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (a b : ℝ) (hab : a ≤ b) (α β : ℝ → E)
    (hα : IsIntegralCurveOn α v (Iic a)) (hβ : IsIntegralCurveOn β v (Icc a b))
    (hjoin : α a = β a) :
    ∃ γ : ℝ → E, IsIntegralCurveOn γ v (Iic b) ∧
      EqOn γ α (Iic a) ∧ EqOn γ β (Icc a b) := by
  let γ : ℝ → E := fun t ↦ if t ≤ a then α t else β t
  have hleft : EqOn γ α (Iic a) := fun t ht ↦ ite_eq_left ht
  have hright : EqOn γ β (Icc a b) := by
    intro t ht
    by_cases h : t ≤ a
    · have : t = a := le_antisymm h ht.1
      subst t
      exact (ite_eq_left le_rfl).trans hjoin
    · exact ite_eq_right h
  refine ⟨γ, ?_, hleft, hright⟩
  intro t ht
  rcases lt_trichotomy t a with hlt | hequal | hgt
  · have heq : γ =ᶠ[𝓝 t] α :=
      (eventually_lt_nhds hlt).mono (fun x hx ↦ hleft hx.le)
    have hd := ((hα t hlt.le).hasDerivAt (Iic_mem_nhds hlt)).congr_of_eventuallyEq heq
    exact hd.hasDerivWithinAt.congr_deriv (by rw [heq.self_of_nhds])
  · subst t
    have hl := (hα a self_mem_Iic).congr_of_mem (fun x hx ↦ hleft hx) self_mem_Iic
    have hr := (hβ a ⟨le_rfl, hab⟩).congr_of_mem (fun x hx ↦ hright hx) ⟨le_rfl, hab⟩
    rw [← hleft (show a ∈ Iic a from self_mem_Iic)] at hl
    rw [← hright ⟨le_rfl, hab⟩] at hr
    simpa only [Iic_union_Icc_eq_Iic hab] using hl.union hr
  · have heq : γ =ᶠ[𝓝 t] β :=
      (eventually_gt_nhds hgt).mono (fun x hx ↦ ite_eq_right (not_le.mpr hx))
    have hmem : Icc a b ∈ 𝓝[Iic b] t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hgt)) self_mem_nhdsWithin
    have hd := (hβ t ⟨hgt.le, ht⟩).mono_of_mem_nhdsWithin hmem
    have hg := hd.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds
    exact hg.congr_deriv (by rw [heq.self_of_nhds])

end Hilbert16
