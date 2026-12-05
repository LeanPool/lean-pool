/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! DRE9 (9.2)-(9.4): connected rank-one ratio propagation and clock fixing.
The physical rank-one representation is explicit; it is not proved here.
Competitors need not satisfy a separate generic-rate assumption. -/

@[expose] public section

open Matrix
namespace CXS6106n.RankOneClocks
noncomputable section
variable {V : Type*}

theorem rank_one_ratio (γ qi qj : ℝ) (hd : γ * qi ≠ 0) :
    (γ * qj) / (γ * qi) = qj / qi := by
  exact mul_div_mul_left qj qi (mul_ne_zero_iff.mp hd).1

theorem edge_scale (γ γ' qi qj qi' qj' : ℝ)
    (hqi : qi ≠ 0) (hqj : qj ≠ 0) (hqi' : qi' ≠ 0)
    (hd : γ * qi ≠ 0) (hdiag : γ * qi = γ' * qi')
    (hedge : γ * qj = γ' * qj') : qi' / qi = qj' / qj := by
  have hd' : γ' * qi' ≠ 0 := hdiag ▸ hd
  have hratio : qj / qi = qj' / qi' := by
    rw [← rank_one_ratio γ qi qj hd, ← rank_one_ratio γ' qi' qj' hd', hdiag, hedge]
  have hcross := (div_eq_div_iff hqi hqi').mp hratio
  apply (div_eq_div_iff hqi hqj).mpr
  nlinarith [hcross]

theorem equal_along_walk (G : SimpleGraph V) (f : V → ℝ)
    (he : ∀ i j, G.Adj i j → f i = f j) {i j : V} (w : G.Walk i j) : f i = f j := by
  induction w with
  | nil => rfl
  | cons h w ih => exact (he _ _ h).trans ih

/-- The same measured root diagonals and hidden-edge entries fix q up to a
single scale. Every nonzero diagonal hypothesis concerns the shared data. -/
theorem partial_rank_one_proportional (G : SimpleGraph V) (root : V)
    (hconn : ∀ i j, G.Reachable i j)
    (γ γ' q q' : V → ℝ)
    (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i)
    (hd : ∀ i, γ i * q i ≠ 0)
    (hdiag : ∀ i, γ i * q i = γ' i * q' i)
    (hedge : ∀ i j, G.Adj i j → γ i * q j = γ' i * q' j) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, q' i = c * q i := by
  let c := q' root / q root
  have he : ∀ i j, G.Adj i j → q' i / q i = q' j / q j := by
    intro i j hij
    exact edge_scale (γ i) (γ' i) (q i) (q j) (q' i) (q' j)
      (ne_of_gt (hq i)) (ne_of_gt (hq j)) (ne_of_gt (hq' i))
      (hd i) (hdiag i) (hedge i j hij)
  refine ⟨c, div_pos (hq' root) (hq root), ?_⟩
  intro i
  obtain ⟨w⟩ := hconn i root
  have hi := equal_along_walk G (fun j => q' j / q j) he w
  exact (div_eq_iff (ne_of_gt (hq i))).mp hi

/-- Multiplication by the common precision matrix transports the same scale
to z=qᵀK. Normalizing a positive anchor clock to one fixes that scale. -/
theorem normalized_clock_unique [Fintype V]
    (K : Matrix V V ℝ) (q q' : V → ℝ) (c : ℝ)
    (hscale : ∀ i, q' i = c * q i) (root : V)
    (hz : (q ᵥ* K) root = 1) (hz' : (q' ᵥ* K) root = 1) :
    c = 1 ∧ q' = q ∧ q' ᵥ* K = q ᵥ* K := by
  have he : q' ᵥ* K = fun j => c * (q ᵥ* K) j := by
    ext j
    simp only [Matrix.vecMul, dotProduct, hscale, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hc : c = 1 := by
    have hh := congrFun he root
    rw [hz,hz',mul_one] at hh
    exact hh.symm
  have hqq : q' = q := by
    ext i
    simpa [hc] using hscale i
  exact ⟨hc,hqq,congrArg (fun x => x ᵥ* K) hqq⟩

end
end CXS6106n.RankOneClocks
