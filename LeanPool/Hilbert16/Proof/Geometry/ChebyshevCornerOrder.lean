/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Ring

/-!
# Increasing order of the exact Chebyshev corner abscissas

Source: §2.1, Lemma `lem:geom` (3), lines 186–191, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G01E_ChebyshevCornerOrder`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData

/-- The two tips and all upper abscissas form a strictly increasing list of the
required length. Source: §2.1, lines 186–191.

The injective upper array gives a finite set of cardinality `(2s)²=4s²`.
Its elements lie in `(-1,1)`, whereas the two tips lie outside `[-1,1]`.
Adjoining the tips increases cardinality by two. The finite-set order embedding
enumerates the result in increasing order. Its first and last entries are the
tips because all other entries lie strictly between them. -/
theorem exists_orderedCornerAbscissas (s : ℕ) (c : AlgebraicCorners s) :
    ∃ x : Fin (4 * s ^ 2 + 2) → ℝ,
      StrictMono x ∧ x ⟨0, by omega⟩ = -c.halfWidth ∧
      x ⟨4 * s ^ 2 + 1, by omega⟩ = c.halfWidth ∧
      range x = {-c.halfWidth, c.halfWidth} ∪
        range (fun jk : Fin (2 * s) × Fin (2 * s) ↦ c.upperX jk.1 jk.2) := by
  classical
  let U : Finset ℝ := Finset.univ.image
    (fun jk : Fin (2 * s) × Fin (2 * s) ↦ c.upperX jk.1 jk.2)
  have hU (y : ℝ) : y ∈ U ↔ ∃ j k, c.upperX j k = y := by
    simp [U]
  have hloc (y : ℝ) (hy : y ∈ U) : y ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨j, k, rfl⟩ := (hU y).mp hy
    exact c.upperX_location j k
  have hcard : U.card = 4 * s ^ 2 := by
    rw [Finset.card_image_of_injective _ c.upper_abscissas_distinct]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hb := c.halfWidth_gt_one
  have hnotR : c.halfWidth ∉ U := fun h ↦ (not_lt_of_ge hb.le) (hloc _ h).2
  have hnotL : -c.halfWidth ∉ U := by
    intro h
    have hh := (hloc _ h).1
    linarith
  have hne : -c.halfWidth ≠ c.halfWidth := by linarith
  let S : Finset ℝ := insert (-c.halfWidth) (insert c.halfWidth U)
  have hS : S.card = 4 * s ^ 2 + 2 := by
    simp [S, Finset.card_insert_of_notMem, hnotL, hnotR, hne, hcard]
  let x := S.orderEmbOfFin hS
  have hrange : range x = {-c.halfWidth, c.halfWidth} ∪
      range (fun jk : Fin (2 * s) × Fin (2 * s) ↦ c.upperX jk.1 jk.2) := by
    rw [Finset.range_orderEmbOfFin]
    ext y
    simp [S, U, or_assoc]
  have hbounds (i : Fin (4 * s ^ 2 + 2)) :
      -c.halfWidth ≤ x i ∧ x i ≤ c.halfWidth := by
    have hi := S.orderEmbOfFin_mem hS i
    simp only [S, Finset.mem_insert] at hi
    rcases hi with hi | hi | hi
    · change x i = -c.halfWidth at hi
      rw [hi]
      constructor <;> linarith
    · change x i = c.halfWidth at hi
      rw [hi]
      constructor <;> linarith
    · have h := hloc _ hi
      constructor <;> linarith [h.1, h.2]
  refine ⟨x, x.strictMono, ?_, ?_, hrange⟩
  · apply le_antisymm _ (hbounds _).1
    have hm : -c.halfWidth ∈ range x := by rw [hrange]; simp
    obtain ⟨i, hi⟩ := hm
    rw [← hi]
    exact x.monotone (Fin.zero_le i)
  · apply le_antisymm (hbounds _).2
    have hm : c.halfWidth ∈ range x := by rw [hrange]; simp
    obtain ⟨i, hi⟩ := hm
    rw [← hi]
    apply x.monotone
    change i.val ≤ 4 * s ^ 2 + 1
    omega

end Hilbert16.ChebyshevGeometry
