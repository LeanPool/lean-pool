/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumCounterterms
public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumGaugeClassification

/-! # Kind sequences of total order four -/

@[expose] public section

namespace QED.GradedProof.SE2

open QED.WickModel QED.TwoLoop.Enumeration

variable {N : ℕ}

/-! ### The kind sequences of order four -/

theorem filter_order_eq_four_zero :
    (Finset.univ : Finset (Fin 0 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) = ∅ := by decide +kernel

theorem filter_order_eq_four_one :
    (Finset.univ : Finset (Fin 1 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) = ∅ := by decide +kernel

theorem filter_order_eq_four_two :
    (Finset.univ : Finset (Fin 2 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) = [kindsGC, kindsCg, kindsFf, kindsFp, kindsPf,
        kindsPp].toFinset := by
  decide +kernel

theorem filter_order_eq_four_three :
    (Finset.univ : Finset (Fin 3 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) =
      [kindsGgf, kindsGgp, kindsGfg, kindsGpg, kindsFgg, kindsPgg].toFinset := by
  decide +kernel

theorem filter_order_eq_four_four :
    (Finset.univ : Finset (Fin 4 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) = {kindsGggg} := by decide +kernel

/-- A kind sequence of total order `4` has at most four vertices. -/
theorem le_four_of_sum_order {κ : Fin N → Wick.VertexKind} (h : ∑ t, (κ t).order = 4) :
    N ≤ 4 :=
  h ▸ le_sum_order κ

/-- The kind sequences of two vertices and total order `4`. -/
theorem mem_two {κ : Fin 2 → Wick.VertexKind} (h : ∑ t, (κ t).order = 4) :
    κ = kindsGC ∨ κ = kindsCg ∨ κ = kindsFf ∨ κ = kindsFp ∨ κ = kindsPf ∨ κ = kindsPp := by
  have hm : κ ∈ (Finset.univ : Finset (Fin 2 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [filter_order_eq_four_two] at hm
  simpa using hm

/-- The kind sequences of three vertices and total order `4`. -/
theorem mem_three {κ : Fin 3 → Wick.VertexKind} (h : ∑ t, (κ t).order = 4) :
    κ = kindsGgf ∨ κ = kindsGgp ∨ κ = kindsGfg ∨ κ = kindsGpg ∨ κ = kindsFgg ∨ κ = kindsPgg := by
  have hm : κ ∈ (Finset.univ : Finset (Fin 3 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [filter_order_eq_four_three] at hm
  simpa using hm

/-- The kind sequence of four vertices and total order `4`. -/
theorem eq_four {κ : Fin 4 → Wick.VertexKind} (h : ∑ t, (κ t).order = 4) : κ = kindsGggg := by
  have hm : κ ∈ (Finset.univ : Finset (Fin 4 → Wick.VertexKind)).filter
      (fun κ => ∑ t, (κ t).order = 4) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [filter_order_eq_four_four] at hm
  simpa using hm

/-- No kind sequence of at most one vertex has total order `4`. -/
theorem not_le_one {κ : Fin N → Wick.VertexKind} (hN : N ≤ 1) : ∑ t, (κ t).order ≠ 4 := by
  intro h
  obtain _ | _ | N := N
  · have hm : κ ∈ (Finset.univ : Finset (Fin 0 → Wick.VertexKind)).filter
        (fun κ => ∑ t, (κ t).order = 4) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [filter_order_eq_four_zero] at hm
    simp at hm
  · have hm : κ ∈ (Finset.univ : Finset (Fin 1 → Wick.VertexKind)).filter
        (fun κ => ∑ t, (κ t).order = 4) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [filter_order_eq_four_one] at hm
    simp at hm
  · omega

end QED.GradedProof.SE2

end
