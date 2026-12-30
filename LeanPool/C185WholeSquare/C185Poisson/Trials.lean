/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Distance
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Counted independent trials

Coefficient formulas for independent letter trials and their count histograms.
-/

@[expose] public section

noncomputable section
open Finset AddMonoidAlgebra
open scoped Topology NNReal
namespace C185Poisson
variable {ι : Type*} [Fintype ι]

/-- The observed rare-label increment; `none` represents all ordinary blocks. -/
def inc : Option ι → (ι → ℕ)
  | none => 0
  | some a => by classical exact fun i => if a = i then 1 else 0

/-- The trial weight for a reported label, or the residual mass for an ordinary outcome. -/
def wt (p : ι → ℝ) : Option ι → ℝ := Option.elim' (1 - q p) p

/-- Counts each reported label along the ordered trial word and ignores ordinary outcomes. -/
def hist {n : ℕ} (w : Fin n → Option ι) : ι → ℕ := ∑ j, inc (w j)

/-- The histogram mass obtained by summing independent trial weights over all matching ordered
words. -/
def trials (n : ℕ) (p : ι → ℝ) (k : ι → ℕ) : ℝ := by
  classical
  exact ∑ w : Fin n → Option ι, if hist w = k then ∏ j, wt p (w j) else 0

private def linearLaw (p : ι → ℝ) : AddMonoidAlgebra ℝ (ι → ℕ) :=
  ∑ a : Option ι, single (inc a) (wt p a)

private theorem ordered_expansion (n : ℕ) (p : ι → ℝ) (k : ι → ℕ) :
    ((linearLaw p)^n).coeff k = trials n p k := by
  classical
  rw [linearLaw, sum_pow']
  simp only [Fintype.piFinset_univ, prod_single, coeff_sum, coeff_single,
    FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply, trials, hist]
  apply sum_congr rfl
  intro w _
  simp [eq_comm]

private theorem index_sum (k : ι → ℕ) : ∑ i, k i • inc (some i) = k := by
  classical
  ext j
  simp [Finset.sum_apply, inc, mul_ite]

private theorem degree_expansion (n : ℕ) (p : ι → ℝ) (k : ι → ℕ) :
    ((linearLaw p)^n).coeff k = occ n p k := by
  classical
  let rare : AddMonoidAlgebra ℝ (ι → ℕ) := ∑ i, single (inc (some i)) (p i)
  have he : linearLaw p = rare + single 0 (1-q p) := by
    simp [linearLaw, Fintype.sum_option, wt, rare, inc, add_comm]
  rw [he, add_pow, coeff_sum, sum_apply]
  have hpoly (j : ℕ) : (rare^j * single (0 : ι → ℕ) (1-q p)^(n-j) * (n.choose j) :
      AddMonoidAlgebra ℝ (ι → ℕ)).coeff k =
    if total k = j then (n.choose j : ℝ) * (Nat.multinomial univ k : ℝ) *
        (∏ i, p i ^ k i) * (1-q p)^(n-j) else 0 := by
    dsimp [rare]
    rw [sum_pow_eq_sum_piAntidiag, sum_mul, sum_mul, coeff_sum, sum_apply]
    simp_rw [single_pow, prod_single, index_sum, AddMonoidAlgebra.natCast_def,
      single_mul_single, zero_add, smul_zero, add_zero, coeff_single, Finsupp.single_apply]
    have hx (x : ι → ℕ) : x ∈ piAntidiag (univ : Finset ι) j ↔ total x = j := by simp [total]
    by_cases hj : total k = j
    · rw [ite_eq_left hj, sum_eq_single k]
      · simp; ring
      · intro b hb hne
        have hne' : k ≠ b := Ne.symm hne
        simp [hne']
      · exact fun h => (h ((hx _).mpr hj)).elim
    · rw [ite_eq_right hj]; apply sum_eq_zero; intro x hx'
      have : x ≠ k := by rintro rfl; exact hj ((hx _).mp hx')
      have hne : k ≠ x := Ne.symm this
      simp [hne]
  simp_rw [hpoly]
  by_cases hk : total k ≤ n
  · rw [sum_eq_single (total k)]
    · simp [occ]
    · intro j hj h; simp [Ne.symm h]
    · simp [hk]
  · rw [sum_eq_zero, occ, Nat.choose_eq_zero_of_lt (by omega : n < total k)]
    · simp
    · intro j hj
      have h : total k ≠ j := by have := mem_range.mp hj; omega
      simp [h]

/-- Pushing the product weights of the ordered block labels through their observed
histogram gives the multinomial occupancy formula, with no independence premise hidden in it. -/
theorem trials_eq_occ (n : ℕ) (p : ι → ℝ) : trials n p = occ n p := by
  funext k
  exact (ordered_expansion n p k).symm.trans (degree_expansion n p k)

open Filter in
theorem ordered_blocks_poisson_tv {b : ℕ → ℕ} {p : ℕ → ι → ℝ} {r : ι → ℝ≥0}
    (hb : Tendsto b atTop atTop) (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ t, q (p t) ≤ 1)
    (hr : ∀ i, Tendsto (fun t => (b t : ℝ) * p t i) atTop (𝓝 (r i : ℝ))) :
    Tendsto (fun t => tv (trials (b t) (p t)) (pois r)) atTop (𝓝 0) := by
  simpa only [trials_eq_occ] using independent_blocks_poisson_tv hb hp hq hr

end C185Poisson
