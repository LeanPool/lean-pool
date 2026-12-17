/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicWeightedParity
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Cubic Weighted Rows -/

@[expose] public section

namespace U1.Chi.Descent
open Module Finset
noncomputable section

/-- At most k fixed rooted coordinate rows suffice for any k prescribed weighted
residues. Each row kills at least one of the two selected pivots. The rows are
chosen before any high coordinates, so counting applications may reuse them over
the whole parity fiber even when the original coefficients are arbitrary. -/
theorem weighted_low_rows {I : Type*} [Fintype I] (v : I → RF) {a b : I} (ha : v a = 1)
    (hb : v b ∉ Sq) :
    ∃ k ≤ Fintype.card I,
      ∃ row : Fin k → I → RF,
        (∀ j, row j a = 0 ∨ row j b = 0) ∧
          (∀ (g : I → RF) (t : Finset I),
            (∑ i ∈ t, (squareIso (g i) : RF) * v i) = 0 ↔
              ∀ j, (∑ i ∈ t, g i * row j i) = 0) :=
  by
  classical
  let S := Set.range v
  let W := Submodule.span Sq S
  let : Fintype ↥S := (Set.finite_range v).fintype
  let : Module.Finite Sq W := Module.Finite.span_of_finite _ (Set.finite_range v)
  let w (i : I) : W := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have wab : w a ≠ w b := by
    intro eq
    have e : v a = v b := congrArg Subtype.val eq
    exact hb (e ▸ ha ▸ Sq.one_mem)
  have wa : w a ≠ 0 := by
    intro eq
    have e : v a = 0 := congrArg Subtype.val eq
    exact one_ne_zero (ha.symm.trans e)
  have ind : LinearIndepOn Sq id ({w a, w b} : Set W) :=
    by
    apply (linearIndepOn_pair_iff id wab wa).mpr
    intro c eq
    have e : (c : RF) * v a = v b := congrArg Subtype.val eq
    rw [ha, mul_one] at e
    exact hb (e ▸ c.property)
  let B := Basis.extend ind
  let E := B.indexEquiv (Module.finBasis Sq W)
  let j₀ : ind.extend (Set.subset_univ _) := ⟨w a, Basis.subset_extend ind (by simp)⟩
  let j₁ : ind.extend (Set.subset_univ _) := ⟨w b, Basis.subset_extend ind (by simp)⟩
  have ne : j₀ ≠ j₁ := fun e => wab (congrArg Subtype.val e)
  have ea : B j₀ = w a := Basis.extend_apply_self ind _
  have eb : B j₁ = w b := Basis.extend_apply_self ind _
  let row (j : Fin (Module.finrank Sq W)) (i : I) := squareIso.symm (B.coord (E.symm j) (w i))
  refine ⟨_, ?_, row, ?_, ?_⟩
  · refine (finrank_span_le_card S).trans ?_
    rw [Set.toFinset_card]
    apply Fintype.card_le_of_surjective (fun i : I => (⟨v i, Set.mem_range_self i⟩ : S))
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · intro j
    by_cases h : j₀ = E.symm j
    · right
      have hj : j₁ ≠ E.symm j := h ▸ ne.symm
      simp [row, ← eb, Basis.coord_apply, hj]
    · left
      simp [row, ← ea, Basis.coord_apply, h]
  · intro g t
    let vec := ∑ i ∈ t, squareIso (g i) • w i
    have emb : W.subtype vec = ∑ i ∈ t, (squareIso (g i) : RF) * v i :=
      by
      simp only [vec, map_sum, map_smul, Submodule.subtype_apply]
      rfl
    have coeff (j : Fin (finrank Sq W)) :
      squareIso.symm (B.coord (E.symm j) vec) = ∑ i ∈ t, g i * row j i := by
      simp [vec, row, smul_eq_mul]
    constructor
    · intro hs j
      have ev : vec = 0 := W.subtype_injective (by rw [emb, hs, map_zero])
      rw [← coeff, ev, map_zero, map_zero]
    · intro hs
      have zv : vec = 0 := by
        apply B.repr.injective
        apply Finsupp.ext
        intro j
        have h := coeff (E j)
        rw [hs, E.symm_apply_apply, ← map_zero squareIso.symm] at h
        have h' := squareIso.symm.injective h
        simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using h'
      rw [← emb, zv, map_zero]

end
end U1.Chi.Descent
