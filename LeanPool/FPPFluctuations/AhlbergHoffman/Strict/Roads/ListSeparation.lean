/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.List
public import Mathlib.Topology.Separation.Basic

/-! # Separation of the finite-list records -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

theorem continuous_list_headD {α : Type*} [TopologicalSpace α] (a₀ : α) :
    Continuous (fun l : List α => l.headD a₀) := by
  apply continuous_iff_continuousAt.2
  apply List.tendsto_nhds
  · exact tendsto_pure_nhds _ _
  · intro l a _
    exact tendsto_fst

theorem list_t1Space {α : Type*} [TopologicalSpace α] [T1Space α] : T1Space (List α) := by
  have hlen : Continuous (List.length : List α → ℕ) :=
    continuous_iff_continuousAt.2 List.continuousAt_length
  apply t1Space_iff_specializes_imp_eq.2
  intro l m h
  induction l generalizing m with
  | nil =>
    have hh := (h.map hlen).eq
    have hm : m = [] := List.eq_nil_of_length_eq_zero hh.symm
    exact hm.symm
  | cons a l ih =>
    cases m with
    | nil =>
      have hh := (h.map hlen).eq
      simp only [List.length_cons, List.length_nil] at hh
      omega
    | cons b m =>
      have hh : a = b := (h.map (continuous_list_headD a)).eq
      subst b
      congr 1
      apply ih
      exact h.map (List.continuous_eraseIdx (n := 0))

end AhlbergHoffman.Strict.Roads
