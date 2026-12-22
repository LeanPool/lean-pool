/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.LocalCharge
public import LeanPool.KalaiD5.Counting.LocalPolar
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Small signatures of four-polytopes

Write `u = charge X`, `v = vertexSurplus X`, `e = facetSurplus X`, `z = flagDefect X` and
`g = toricG2 X`, and `deg w = Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}`.
* `PolytopeSet.signature_of_charge_eq_zero` (clause (a)): for a four-polytope with `u = 0` and
  `v ≤ 5`, `z = 0` and `(v, e, g)` is `(0, 0, 0)`, `(3, 1, 0)` or `(4, 1, 1)`. From
  `g = v - 3 e + z + u`, `3 e + g ≤ v + 4 u`, `4 g ≤ 2 u + v² - 3 v`,
  `0 ≤ z`, `0 ≤ g`; the case `(5, 1, 2)` is removed by counting pairs of facets meeting in a ridge:
  `f_0 = 10`, `f_3 = 6`
  and `f_1 = 2 f_0 = 20` give `f_2 = 16 > C(6, 2)` by Euler's relation.
* `PolytopeSet.ncard_extremePoints_of_charge_eq_zero` (clause (d)): a simple four-polytope has
  five or at least eight vertices.
* `PolytopeSet.signature_of_charge_eq_one` (clause (b)): at `u = 1`, `v ≤ 3`: `e = 1`, `g = 0` and
  `(v, z)` is `(1, 1)` or `(2, 0)`. `PolytopeSet.signature_of_charge_eq_one_of_nine` (clause (c)):
  at `u = 1`, `v = 4`: `e = 2`, `z = 1`, `g = 0`. Both use `z ≤ 1` at `u = 1`
  (`flagDefect_le_one_of_charge_eq_one`, from the edge-defect bounds) with the same inequalities as
  (a).
* `PolytopeSet.six_vertex_nonsimple`: a four-polytope with six vertices has at
  least two vertices of degree `≠ 4`, and if exactly two they are adjacent. The degrees lie in
  `{4, 5}` (`finrank_le_natCard_edges_mem`, `natCard_edges_mem_add_one_le`), the number of
  vertices of degree `5` is even (`sum_natCard_edges_mem`) and positive (clause (d)), and a vertex
  of degree `5 = f_0 - 1` is adjacent to all others (`natCard_edges_mem_add_one_eq_iff`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Clause (a) -/

/-- The four cases of clause (a) before the ridge-pair count: `(v, e, g) = (5, 1, 2)` is still
listed. -/
private theorem signature_of_charge_eq_zero_aux (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) (h10 : vertexSurplus X ≤ 5) :
    flagDefect X = 0 ∧
      (vertexSurplus X = 0 ∧ facetSurplus X = 0 ∧ toricG2 X = 0 ∨
        vertexSurplus X = 3 ∧ facetSurplus X = 1 ∧ toricG2 X = 0 ∨
        vertexSurplus X = 4 ∧ facetSurplus X = 1 ∧ toricG2 X = 1 ∨
        vertexSurplus X = 5 ∧ facetSurplus X = 1 ∧ toricG2 X = 2) := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hc := hX.toricG2_le_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  have hz := hX.flagDefect_nonneg h4
  have he := hX.facetSurplus_nonneg h4
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hv := hX.vertexSurplus_nonneg h4
  simp only [charge, vertexSurplus, facetSurplus] at hu hid hc hb h10 hv he ⊢
  -- `3 e + g ≤ v + 4 u` and `g = v - 3 e + z + u` give `z ≤ 0` at `u = 0`
  have hz0 : flagDefect X = 0 := by nlinarith
  refine ⟨hz0, ?_⟩
  set v : ℤ := ((extremePoints ℝ X).ncard : ℤ) - 5 with hvdef
  set e : ℤ := (Nat.card {G : Face X // G.rank = 4} : ℤ) - 5 with hedef
  have hg' : toricG2 X = v - 3 * e := by rw [hid, hz0]; linarith
  have hb' : 4 * (v - 3 * e) ≤ v ^ 2 - 3 * v := by rw [← hg']; linarith
  have hv5 : v ≤ 5 := by linarith
  have hv0 : 0 ≤ v := by linarith
  have he0 : 0 ≤ e := by linarith
  have hge : 0 ≤ v - 3 * e := hg' ▸ hg
  interval_cases v <;> omega

/-- A four-polytope with charge `0` and at most ten vertices has
flag defect `0` and signature `(v, e, g)` one of `(0, 0, 0)`, `(3, 1, 0)`, `(4, 1, 1)`. The case
`(5, 1, 2)` has `f_0 = 10`, `f_3 = 6`, `f_1 = 20` and so `f_2 = 16` ridges, more than the
`C(6, 2) = 15` pairs of facets. -/
theorem signature_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) (h10 : vertexSurplus X ≤ 5) :
    flagDefect X = 0 ∧
      (vertexSurplus X = 0 ∧ facetSurplus X = 0 ∧ toricG2 X = 0 ∨
        vertexSurplus X = 3 ∧ facetSurplus X = 1 ∧ toricG2 X = 0 ∨
        vertexSurplus X = 4 ∧ facetSurplus X = 1 ∧ toricG2 X = 1) := by
  obtain ⟨hz, h | h | h | ⟨hv, he, hg⟩⟩ := hX.signature_of_charge_eq_zero_aux h4 hu h10
  · exact ⟨hz, Or.inl h⟩
  · exact ⟨hz, Or.inr (Or.inl h)⟩
  · exact ⟨hz, Or.inr (Or.inr h)⟩
  · exfalso
    have hE := hX.euler_four h4
    have hr := hX.natCard_ridges_le_choose (k := 2) h4
    rw [hX.natCard_rank_eq_one] at hE
    simp only [charge, vertexSurplus, facetSurplus] at hu hv he
    have hf3 : Nat.card {G : Face X // G.rank = 4} = 6 := by omega
    rw [hf3] at hr hE
    have : Nat.card {G : Face X // G.rank = 3} ≤ 15 := by simpa [Nat.choose] using hr
    omega

/-! ### Clause (d) -/

/-- A simple four-polytope (charge `0`) has five or at least eight
vertices. -/
theorem ncard_extremePoints_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) :
    (extremePoints ℝ X).ncard = 5 ∨ 8 ≤ (extremePoints ℝ X).ncard := by
  by_cases h8 : 8 ≤ (extremePoints ℝ X).ncard
  · exact Or.inr h8
  have h10 : vertexSurplus X ≤ 5 := by simp only [vertexSurplus]; omega
  obtain ⟨-, h⟩ := hX.signature_of_charge_eq_zero h4 hu h10
  simp only [vertexSurplus] at h
  left
  omega

/-! ### Clauses (b) and (c): charge one -/

/-- A four-polytope with charge `1` and at most eight vertices has
`e = 1`, `g = 0`, and `(v, z)` is `(1, 1)` or `(2, 0)`. Inputs: `g = v - 3 e + z + u`,
`3 e + g ≤ v + 4 u`, `4 g ≤ 2 u + v² - 3 v`, `0 ≤ z ≤ 1`. -/
theorem signature_of_charge_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 1) (h8 : vertexSurplus X ≤ 3) :
    facetSurplus X = 1 ∧ toricG2 X = 0 ∧
      (vertexSurplus X = 1 ∧ flagDefect X = 1 ∨ vertexSurplus X = 2 ∧ flagDefect X = 0) := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hc := hX.toricG2_le_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  have hz := hX.flagDefect_nonneg h4
  have hz1 := hX.flagDefect_le_one_of_charge_eq_one h4 hu
  have he := hX.facetSurplus_nonneg h4
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hv := hX.vertexSurplus_nonneg h4
  have hc' : 3 * facetSurplus X + toricG2 X ≤ vertexSurplus X + 4 * charge X := by
    simp only [charge, vertexSurplus, facetSurplus] at hc ⊢
    omega
  rw [hu] at hid hc' hb
  generalize vertexSurplus X = v at *
  generalize facetSurplus X = e at *
  generalize flagDefect X = z at *
  generalize toricG2 X = g at *
  interval_cases v <;> omega

/-- A four-polytope with charge `1` and nine vertices has `e = 2`,
`z = 1` and `g = 0`. Inputs as in (b); at `v = 4`, `3 e = 5 + z - g ≤ 6` and `4 g ≤ 6`. -/
theorem signature_of_charge_eq_one_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 1) (h9 : vertexSurplus X = 4) :
    facetSurplus X = 2 ∧ flagDefect X = 1 ∧ toricG2 X = 0 := by
  have hid := hX.toricG2_eq_of_finrank_eq_four h4
  have hc := hX.toricG2_le_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  have hz := hX.flagDefect_nonneg h4
  have hz1 := hX.flagDefect_le_one_of_charge_eq_one h4 hu
  have he := hX.facetSurplus_nonneg h4
  have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  have hc' : 3 * facetSurplus X + toricG2 X ≤ vertexSurplus X + 4 * charge X := by
    simp only [charge, vertexSurplus, facetSurplus] at hc ⊢
    omega
  rw [hu, h9] at hid hc' hb
  generalize facetSurplus X = e at *
  generalize flagDefect X = z at *
  generalize toricG2 X = g at *
  norm_num at hb
  omega

/-! ### Six vertices -/

/-- In a four-polytope with six vertices every vertex has degree `4` or `5`. -/
private theorem degree_eq_four_or_five (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h6 : (extremePoints ℝ X).ncard = 6) {w : E}
    (hw : w ∈ extremePoints ℝ X) :
    Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 ∨
      Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 5 := by
  have h1 := hX.finrank_le_natCard_edges_mem hw
  have h2 := hX.natCard_edges_mem_add_one_le hw
  rw [h4] at h1
  omega

/-- A four-polytope with six vertices has at least two vertices of degree
`≠ 4`, and if the vertices of degree `≠ 4` are exactly `a ≠ b`, then `[a, b]` is an edge. -/
theorem six_vertex_nonsimple (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h6 : (extremePoints ℝ X).ncard = 6) :
    2 ≤ {w ∈ extremePoints ℝ X |
        Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} ≠ 4}.ncard ∧
      ∀ a b : E, {w ∈ extremePoints ℝ X |
          Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} ≠ 4} = {a, b} →
        a ≠ b → IsEdge X a b := by
  classical
  set N : Set E := {w ∈ extremePoints ℝ X |
    Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} ≠ 4} with hN
  set V := hX.extremePoints_finite.toFinset with hV
  have hVcard : V.card = 6 := by
    rw [← h6, Set.ncard_eq_toFinset_card _ hX.extremePoints_finite]
  -- the number of vertices of degree `5` is `2 f_1 - 24`
  have hNcard : N.ncard + 24 = 2 * Nat.card {K : Face X // K.rank = 2} := by
    have hNe : N = ↑(V.filter fun w ↦
        Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} ≠ 4) := by
      ext w
      simp [hN, hV]
    have hdeg : ∀ w ∈ V, Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
        4 + if Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} ≠ 4 then 1 else 0 :=
      fun w hw ↦ by
        have := hX.degree_eq_four_or_five h4 h6 (hX.extremePoints_finite.mem_toFinset.1 hw)
        split_ifs <;> omega
    have hsum := hX.sum_natCard_edges_mem
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, Finset.sum_const, hVcard,
      ← Finset.card_filter] at hsum
    rw [hNe, Set.ncard_coe_finset]
    simp only [smul_eq_mul] at hsum
    omega
  -- not all degrees are `4`: otherwise the polytope is simple with six vertices
  have hpos : 0 < N.ncard := by
    by_contra hzero
    have hN0 : N.ncard = 0 := by omega
    have hu : charge X = 0 := by
      simp only [charge]
      omega
    rcases hX.ncard_extremePoints_of_charge_eq_zero h4 hu with h | h <;> omega
  refine ⟨by omega, fun a b hab hne ↦ ?_⟩
  have haN : a ∈ N := by rw [hab]; simp
  have hbN : b ∈ N := by rw [hab]; simp
  have hbV : b ∈ extremePoints ℝ X := hbN.1
  have hdeg5 : Nat.card {G : Face X // G.rank = 2 ∧ a ∈ (G : Set E)} + 1 =
      (extremePoints ℝ X).ncard := by
    have := hX.degree_eq_four_or_five h4 h6 haN.1
    have h' := haN.2
    omega
  exact (hX.natCard_edges_mem_add_one_eq_iff haN.1).1 hdeg5 b hbV hne.symm

end PolytopeSet

end KalaiD5
