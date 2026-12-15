/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Duality at a strictly feasible point

Let `A` be a system in finitely many variables with finitely many inequality constraints, no
equality constraints, and a point `a` at which every inequality constraint is positive.

* **Duality at a strictly feasible point**
  (`SoS.Derives.of_forall_nonneg_pseudoExpectation_of_pos`): if `𝔼 g ≥ 0` for every degree-`d`
  pseudo-expectation `𝔼` satisfying `A` and `deg g ≤ d`, then `g ≥ 0` from `A` in degree `d`,
  with at most `|A.ineq|` hypotheses in each term of the proof, of some size.

**Proof.** Duality (`SoS.Derives.of_forall_nonneg_pseudoExpectation`) with `L₀` the uniform
distribution on a grid `a + t {0, 1, …, d}^σ` (`SoS.PseudoExpectation.uniform`), with `t > 0` so
small that every inequality constraint is positive on it. A polynomial of degree at most `d` that
vanishes on the grid is zero (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`, the
combinatorial Nullstellensatz), so `L₀(p²) > 0` for every nonzero such `p`, and whitening gives
`L₀`-orthonormal bases `B_k` of the polynomials of degree at most `k`
(`SoS.Duality.exists_orthonormal_finset`). Every product `q_S = ∏_{p ∈ S} p` of inequality
constraints is at least some `c > 0` on the grid, so
`L₀((∑_b x_b b)² q_S) ≥ c L₀((∑_b x_b b)²) = c ∑_b x_b²`: the margin, with `τ = c`. With no
equality constraints every derived equality is `0` (`κ = 0`).

## References

* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [M. Marshall, *Optimization of polynomial functions*][Mar03]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Duality.Interior

/-- Some grid `∏ᵢ Tᵢ` with `|Tᵢ| = d + 1` contains `a` and has every inequality constraint of `A`
positive at each of its points, if they are finitely many and positive at `a`. -/
private theorem exists_grid [Fintype σ] [DecidableEq σ] {A : System σ} (hA : A.ineq.Finite)
    {a : σ → ℝ} (ha : ∀ p ∈ A.ineq, 0 < eval a p) (d : ℕ) :
    ∃ T : σ → Finset ℝ, (∀ i, (T i).card = d + 1) ∧ a ∈ Fintype.piFinset T ∧
      ∀ y ∈ Fintype.piFinset T, ∀ p ∈ A.ineq, 0 < eval y p := by
  have hU : IsOpen (⋂ p ∈ A.ineq, {y : σ → ℝ | 0 < eval y p}) :=
    hA.isOpen_biInter fun p _ ↦ isOpen_lt continuous_const (continuous_eval p)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU a (Set.mem_iInter₂.2 ha)
  set t := r / (d + 1)
  have ht : 0 < t := by positivity
  refine ⟨fun i ↦ (range (d + 1)).image fun k : ℕ ↦ a i + t * k, fun i ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · rw [card_image_of_injective _ fun k l hkl ↦ ?_, card_range]
    exact_mod_cast mul_left_cancel₀ ht.ne' (add_left_cancel hkl)
  · simp only [Fintype.mem_piFinset, mem_image, mem_range]
    exact fun i ↦ ⟨0, by omega, by simp⟩
  · refine Set.mem_iInter₂.1 (hball ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    obtain ⟨k, hk, hki⟩ := mem_image.1 (Fintype.mem_piFinset.1 hy i)
    rw [← hki, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have : (k : ℝ) < d + 1 := by exact_mod_cast mem_range.1 hk
    calc t * k < t * (d + 1) := mul_lt_mul_of_pos_left this ht
      _ = r := div_mul_cancel₀ r (by positivity)

/-- `𝔼(p²) > 0` for every nonzero polynomial `p` of degree at most `d`, under the average `𝔼` over
a grid with more than `d` values in each coordinate. -/
private theorem uniform_mul_self_pos [Fintype σ] [DecidableEq σ] {T : σ → Finset ℝ}
    [Nonempty (Fintype.piFinset T)] {d ℓ : ℕ} (hT : ∀ i, d < (T i).card)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) (hp0 : p ≠ 0) :
    0 < PseudoExpectation.uniform ℓ (fun z : Fintype.piFinset T ↦ (z : σ → ℝ)) (p * p) := by
  rw [PseudoExpectation.uniform_apply]
  have hnn : ∀ z : Fintype.piFinset T, 0 ≤ eval (z : σ → ℝ) (p * p) := fun z ↦ by
    rw [eval_mul]
    exact mul_self_nonneg _
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
    ((sum_nonneg fun z _ ↦ hnn z).lt_of_ne fun h0 ↦ hp0 ?_)
  refine eq_zero_of_eval_zero_at_prod_finset p T
    (fun i ↦ ((degreeOf_le_totalDegree p i).trans hp).trans_lt (hT i)) fun x hx ↦ ?_
  have := (sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn z).1 h0.symm ⟨x, Fintype.mem_piFinset.2 hx⟩
    (mem_univ _)
  rwa [eval_mul, mul_self_eq_zero] at this

/-- Finitely many products of constraints of `A`, each positive at finitely many points, have a
common lower bound `c > 0` there. -/
private theorem exists_le_prod {A : System σ} (hA : A.ineq.Finite) {G : Finset (σ → ℝ)}
    (hG : G.Nonempty) (hpos : ∀ y ∈ G, ∀ p ∈ A.ineq, 0 < eval y p) :
    ∃ c, 0 < c ∧ ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∀ y ∈ G, c ≤ ∏ p ∈ S, eval y p := by
  classical
  obtain ⟨⟨S₀, y₀⟩, h₀, hmin⟩ := exists_min_image (hA.toFinset.powerset ×ˢ G)
    (fun x ↦ ∏ p ∈ x.1, eval x.2 p) ((powerset_nonempty _).product hG)
  obtain ⟨hS₀, hy₀⟩ := mem_product.1 h₀
  refine ⟨_, prod_pos fun p hp ↦ hpos y₀ hy₀ p (hA.mem_toFinset.1 (mem_powerset.1 hS₀ hp)),
    fun S hS y hy ↦ hmin (S, y) (mem_product.2 ⟨mem_powerset.2 fun p hp ↦ ?_, hy⟩)⟩
  exact hA.mem_toFinset.2 (hS hp)

/-- `c 𝔼(f²) ≤ 𝔼(f² q)` for the average `𝔼` over points where `q ≥ c`. -/
private theorem mul_uniform_le {α : Type*} [Fintype α] [Nonempty α] {ℓ : ℕ} {y : α → σ → ℝ}
    {c : ℝ} {q : MvPolynomial σ ℝ} (hq : ∀ z, c ≤ eval (y z) q) (f : MvPolynomial σ ℝ) :
    c * PseudoExpectation.uniform ℓ y (f ^ 2) ≤ PseudoExpectation.uniform ℓ y (f ^ 2 * q) := by
  rw [PseudoExpectation.uniform_apply, PseudoExpectation.uniform_apply, mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) (by positivity)
  have h2 : 0 ≤ eval (y z) (f ^ 2) := by
    rw [eval_pow]
    positivity
  rw [eval_mul]
  nlinarith [hq z]

end Duality.Interior

variable [Finite σ]

open Duality.Interior in
/-- **Duality at a strictly feasible point**: let `A` be a system with finitely many inequality
constraints, no equality constraints, and a point `a` at which every inequality constraint is
positive. If `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation satisfying `A` and `deg g ≤ d`, then
`g ≥ 0` from `A`, in degree `d`, with at most `|A.ineq|` hypotheses in each term of the proof.

Known; the case of [Mar03, Theorem 3.1(2)] whose generators are the products of the constraints, in
even degree (there modulo the ideal of the polynomials that vanish on the set, which is `{0}` when
the set has nonempty interior [Mar03, §3]), and without products of constraints [Lau09, Theorem 6.1]
(no duality gap, and attainment, when the set has nonempty interior); here also in odd degree. -/
theorem Derives.of_forall_nonneg_pseudoExpectation_of_pos {A : System σ} (hA : A.ineq.Finite)
    (heq : A.eq = ∅) {a : σ → ℝ} (ha : ∀ p ∈ A.ineq, 0 < eval a p) {d : ℕ}
    {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation σ d, E.Satisfies A → 0 ≤ E g) :
    ∃ Z, Derives A d hA.toFinset.card Z g := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨T, hT, haT, hpos⟩ := exists_grid hA ha d
  have : Nonempty (Fintype.piFinset T) := ⟨⟨a, haT⟩⟩
  set L₀ := PseudoExpectation.uniform d fun z : Fintype.piFinset T ↦ (z : σ → ℝ)
  obtain ⟨c, hc, hcS⟩ := exists_le_prod hA ⟨a, haT⟩ hpos
  choose B hBdeg hBorth hBspan using fun k ↦
    Duality.exists_orthonormal_finset L₀.toLinearMap (k := min k d) fun p hp hp0 ↦
      uniform_mul_self_pos (fun i ↦ by rw [hT i]; omega) (hp.trans (min_le_right k d)) hp0
  refine ⟨_, of_forall_nonneg_pseudoExpectation hA (q := hA.toFinset.card) (B := B)
    (β := ∑ k ∈ range (d + 1), ∑ b ∈ B k, coeffNorm1 b) (κ := 0)
    (N := ∑ k ∈ range (d + 1), ((B k).card : ℝ)) (P := ∏ p ∈ hA.toFinset, max 1 (coeffNorm1 p))
    (τ := c) ?_ ?_ ?_ le_rfl ?_ L₀ ?_ hc ?_ ?_ ?_ hg h⟩
  · intro k hk b hb
    refine ⟨(hBdeg k b hb).trans (min_le_left k d),
      (single_le_sum (f := coeffNorm1) (fun _ _ ↦ coeffNorm1_nonneg _) hb).trans
        (single_le_sum (f := fun k ↦ ∑ b ∈ B k, coeffNorm1 b)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ coeffNorm1_nonneg _) (mem_range.2 (by omega)))⟩
  · intro k hk
    exact single_le_sum (f := fun k ↦ ((B k).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (mem_range.2 (by omega))
  · intro k hk p hp
    obtain ⟨x, hx⟩ := hBspan k p (le_min hp (by omega))
    refine ⟨x, 0, ?_⟩
    rw [← hx, sub_self]
    exact DerivesEq.zero A k le_rfl
  · rintro e ⟨Z, ic, rfl, -, -⟩
    have hic : ic.terms = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ by
      simpa [heq] using ic.mem_eq t ht
    have hv : ic.value = 0 := by simp [IdealCertificate.value, hic]
    rw [hv, zero_mul]
    exact DerivesEq.zero A d le_rfl
  · exact PseudoExpectation.satisfies_uniform (fun z p hp ↦ (hpos z z.property p hp).le)
      fun _ h hh ↦ by simp [heq] at hh
  · intro S hS _ x
    have := mul_uniform_le (ℓ := d) (c := c) (q := ∏ p ∈ S, p)
      (fun z : Fintype.piFinset T ↦ by rw [eval_prod]; exact hcS S hS z z.property)
      (∑ b ∈ B ((d - ∑ p ∈ S, p.totalDegree) / 2), C (x b) * b)
    rwa [← PseudoExpectation.coe_toLinearMap, hBorth] at this
  · intro S hS _
    exact card_le_card fun p hp ↦ hA.mem_toFinset.2 (hS hp)
  · intro S hS _
    calc ∏ p ∈ S, coeffNorm1 p ≤ ∏ p ∈ S, max 1 (coeffNorm1 p) :=
          prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _) fun _ _ ↦ le_max_right _ _
      _ ≤ ∏ p ∈ hA.toFinset, max 1 (coeffNorm1 p) :=
          prod_le_prod_of_subset_of_one_le₀ (fun p hp ↦ hA.mem_toFinset.2 (hS hp))
            (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) fun _ _ _ ↦ le_max_left _ _

end SoS
