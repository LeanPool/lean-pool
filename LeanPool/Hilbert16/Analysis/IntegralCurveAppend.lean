/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Convert

/-!
# Pasting finitely many closed autonomous integral curves

Source: manuscript §2.4, lines 269–280, expanded gluing argument. Closed-interval
ODE hypotheses already supply both one-sided derivatives at each seam. Their values
agree because the field and the endpoint agree, so uniqueness is not needed here.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- Paste two finite autonomous trajectories with a common endpoint.
Source: §2.4, finite passage gluing. Use the first path up to its final time and
the translated second path afterwards. Congruence gives the ODE on each closed
piece; union of the within-derivatives gives it at the seam. Away from the seam,
the other closed piece is locally absent. The result records both closed pieces.
-/
theorem integralCurve_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : ℝ → E)
    (hf : IsIntegralCurveOn f (fun _ ↦ X) (Icc 0 a))
    (hg : IsIntegralCurveOn g (fun _ ↦ X) (Icc 0 b)) (hmatch : f a = g 0) :
    ∃ q : ℝ → E, IsIntegralCurveOn q (fun _ ↦ X) (Icc 0 (a + b)) ∧
      (∀ t ∈ Icc 0 a, q t = f t) ∧
      (∀ t ∈ Icc 0 b, q (a + t) = g t) := by
  let q : ℝ → E := fun t ↦ if t ≤ a then f t else g (t - a)
  have hleft : ∀ t ∈ Icc 0 a, q t = f t := by
    intro t ht
    simp [q, ht.2]
  have hright : ∀ t ∈ Icc a (a + b), q t = g (t - a) := by
    intro t ht
    by_cases h : t ≤ a
    · have : t = a := le_antisymm h ht.1
      subst t
      simp [q, hmatch]
    · simp [q, h]
  have hfl : IsIntegralCurveOn q (fun _ ↦ X) (Icc 0 a) := by
    intro t ht
    rw [hleft t ht]
    exact (hf t ht).congr_of_mem hleft ht
  have hgr : IsIntegralCurveOn q (fun _ ↦ X) (Icc a (a + b)) := by
    intro t ht
    have ht' : t - a ∈ Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := (hg (t - a) ht').scomp t
      ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
      (show MapsTo (fun t : ℝ ↦ t - a) (Icc a (a + b)) (Icc 0 b) by
        intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hright t ht]
    exact (by convert hd using 1 <;> simp [Function.comp_def] :
      HasDerivWithinAt (fun t ↦ g (t - a)) (X (g (t - a))) (Icc a (a + b)) t
      ).congr_of_mem hright ht
  refine ⟨q, ?_, hleft, ?_⟩
  · intro t ht
    rcases lt_trichotomy t a with h | h | h
    · have htl : t ∈ Icc 0 a := ⟨ht.1, h.le⟩
      apply (hfl t htl).mono_of_mem_nhdsWithin
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h), self_mem_nhdsWithin] with
        u hu hu'
      exact ⟨hu'.1, hu.le⟩
    · subst t
      have hd := (hfl a ⟨ha, le_rfl⟩).union (hgr a ⟨le_rfl, by linarith⟩)
      simpa only [Icc_union_Icc_eq_Icc ha (show a ≤ a + b by linarith)] using hd
    · apply (hgr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h),
        self_mem_nhdsWithin] with u hu hu'
      exact ⟨hu.le, hu'.2⟩
  · intro t ht
    simpa using hright (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Hilbert16
