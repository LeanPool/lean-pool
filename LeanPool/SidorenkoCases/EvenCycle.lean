/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic.Positivity

/-! Every closed walk gives a cycle homomorphism. The largest adjacency eigenvalue
controls the average degree and contributes to every even trace moment. -/

@[expose] public section

namespace SidorenkoCases.EC

open Finset SimpleGraph TauCeti.DenseGraphLimits Matrix

/-- Read a closed walk of length at least three as a homomorphism out of the cycle graph. -/
def cycleHomOfWalk {W : Type} {G : SimpleGraph W} {r : W} {n : ℕ}
    (p : G.Walk r r) (hp : p.length = n + 3) : cycleGraph (n + 3) →g G where
  toFun i := p.getVert i.val
  map_rel' := by
    have step (i : Fin (n + 3)) : G.Adj (p.getVert i.val) (p.getVert (i + 1).val) := by
      have h := p.adj_getVert_succ (i := i.val) (by rw [hp]; exact i.isLt)
      by_cases hi : i.val + 1 < n + 3
      · simpa [Fin.val_add_one_of_lt' hi] using h
      · have he : i.val + 1 = n + 3 := by omega
        have hz : (i + 1).val = 0 := by rw [Fin.val_add, Fin.val_one, he, Nat.mod_self]
        rw [hz, Walk.getVert_zero]
        rwa [he.trans hp.symm, Walk.getVert_length] at h
    intro i j h
    rcases cycleGraph_adj.mp h with h | h
    · rw [sub_eq_iff_eq_add'] at h
      subst i
      exact (step j).symm
    · rw [sub_eq_iff_eq_add'] at h
      subst j
      exact step i

theorem trace_le_cycle_count {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (n : ℕ) :
    (G.adjMatrix ℝ ^ (n + 3)).trace ≤
      Nat.card (cycleGraph (n + 3) →g G) := by
  classical
  let F (x : Σ r : W, {p : G.Walk r r // p.length = n + 3}) :=
    cycleHomOfWalk x.2.val x.2.property
  have inj : Function.Injective F := by
    rintro ⟨r, p, hp⟩ ⟨s, q, hq⟩ h
    have he (i : Fin (n + 3)) : p.getVert i.val = q.getVert i.val :=
      congrArg (fun f : cycleGraph (n + 3) →g G => f i) h
    have hrs : r = s := by simpa using he 0
    subst s
    have hw : p = q := by
      apply Walk.ext_getVert_le_length (hp.trans hq.symm)
      intro k hk
      by_cases hlt : k < n + 3
      · exact he ⟨k, hlt⟩
      · have heq : k = p.length := by omega
        rw [heq, Walk.getVert_length, hp, ← hq, Walk.getVert_length]
    subst q
    rfl
  have hc := Fintype.card_le_of_injective F inj
  rw [Fintype.card_sigma] at hc
  simp only [Matrix.trace, Matrix.diag_apply, G.adjMatrix_pow_apply_eq_card_walk]
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hc

theorem cycle_edge_count (n : ℕ) : (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- For a real symmetric matrix of nonnegative total mass, the even trace moment
bounds the corresponding power of the mean row sum. -/
theorem mean_pow_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (hsum : 0 ≤ ∑ i, ∑ j, M i j) (k : ℕ) :
    ((∑ i, ∑ j, M i j) / (Fintype.card ι : ℝ)) ^ (2 * k) ≤ (M ^ (2 * k)).trace := by
  let d := hM.eigenvalues
  let U := hM.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hspec : M = C (diagonal d) := hM.spectral_theorem
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ d univ_nonempty
  have hdiag : (d j • (1 : Matrix ι ι ℝ) - diagonal d).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => by simpa [d] using sub_nonneg.mpr (hj i (mem_univ i))
  have hpsd : (d j • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
    have he : C (d j • (1 : Matrix ι ι ℝ) - diagonal d) =
        d j • (1 : Matrix ι ι ℝ) - M := by rw [map_sub, map_smul, map_one, ← hspec]
    rw [← he]
    exact hdiag.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
  have hbound := hpsd.dotProduct_mulVec_nonneg (1 : ι → ℝ)
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (∑ i : ι, ∑ j : ι, M i j) / (Fintype.card ι : ℝ) ≤ d j := by
    rw [div_le_iff₀ hcard]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, star_one, one_mul, mul_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbound
    linarith
  have hsum_nonneg : 0 ≤ (∑ i : ι, ∑ j : ι, M i j) / (Fintype.card ι : ℝ) :=
    div_nonneg hsum hcard.le
  calc ((∑ i : ι, ∑ j : ι, M i j) / (Fintype.card ι : ℝ)) ^ (2 * k)
      ≤ d j ^ (2 * k) := pow_le_pow_left₀ hsum_nonneg havg _
    _ ≤ ∑ i : ι, d i ^ (2 * k) := Finset.single_le_sum
        (f := fun i => d i ^ (2 * k)) (fun i _ => (even_two_mul k).pow_nonneg _) (mem_univ j)
    _ = (M ^ (2 * k)).trace := by
        rw [hspec, ← map_pow, diagonal_pow]
        simp [C, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]

theorem degree_mean_pow_le_trace {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) :
    ((Fintype.card G.Dart : ℝ) / Fintype.card W) ^ (2 * k) ≤
      (G.adjMatrix ℝ ^ (2 * k)).trace := by
  have hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hsum : (Fintype.card G.Dart : ℝ) = ∑ i, ∑ j, G.adjMatrix ℝ i j := by
    rw [G.natCast_card_dart_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one]
  exact hsum ▸ mean_pow_le_trace (G.adjMatrix ℝ) hA (by rw [← hsum]; positivity) k

theorem proved (k : ℕ) (hk : 2 ≤ k)
    {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    homDensityFin (completeGraph (Fin 2)) G ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      homDensityFin (cycleGraph (2 * k)) G := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 3 := ⟨2 * k - 3, by omega⟩
  have ht := trace_le_cycle_count G n
  rw [← hn] at ht
  have he : (cycleGraph (2 * k)).edgeFinset.card = 2 * k := by
    rw [hn, cycle_edge_count]
  have hd : Nat.card (completeGraph (Fin 2) →g G) = Fintype.card G.Dart := by
    rw [completeGraph_eq_top, G.card_top_fin_two_hom, G.dart_card_eq_twice_card_edges]
  rw [he, homDensityFin_def, homDensityFin_def, hd, Fintype.card_fin, Fintype.card_fin]
  have hp : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sq, ← div_div, div_pow, div_le_div_iff_of_pos_right (pow_pos hp _)]
  exact (degree_mean_pow_le_trace G k).trans ht

end SidorenkoCases.EC
