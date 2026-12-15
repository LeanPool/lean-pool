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

public import LeanPool.SumOfSquares.Soundness
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Completeness

/-!
# Duality on the cube

For Boolean variables `xᵢ = X i`, `i : τ`, `n = |τ|`:

* **Duality on the cube** (`SoS.Derives.boolean_of_forall_nonneg_pseudoExpectation`): if
  `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation `𝔼` satisfying `xᵢ² = xᵢ`
  (`SoS.booleanSystem univ id`) and `deg g ≤ d`, then `g ≥ 0` from these equalities in degree
  `d`, with no hypotheses in any term of the proof, and size
  `(2d + (1 + 2d) 9^{⌊d/2⌋} N) ‖g‖₁`, `N = ∑_{j ≤ ⌊d/2⌋} binom(n, j)`.

**Proof.** Duality (`SoS.Derives.of_forall_nonneg_pseudoExpectation`) with `B_k` the characters
`χ_S = ∏_{i ∈ S} (1 - 2 xᵢ)`, `|S| ≤ k` (`SoS.Cube.chiPoly`), of degree `|S|` and
`‖χ_S‖₁ ≤ 3^{|S|}`, and `L₀` the uniform distribution on `{0, 1}^τ`
(`SoS.PseudoExpectation.uniform` on the points `SoS.Cube.point`), for which the characters are
orthonormal (`τ = 1`). A
polynomial `p` of degree at most `k` agrees on the cube with `∑_S p̂(S) χ_S`, with `p̂(S) = 0`
for `|S| > k`, so their difference is a derived equality of degree `k`
(`SoS.DerivesEq.sub_multilinearPart`); a derived equality `e` vanishes on the cube, so it has one
of size `2 deg e ‖e‖₁` (`κ = 2d`); and `L₀(g) ≤ ‖g‖₁`.

## References

* [M. Marshall, *Optimization of polynomial functions*][Mar03]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [R. O'Donnell, *SOS is not obviously automatizable, even approximately*][ODo17]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {τ : Type*} [Fintype τ]

namespace Duality.Boolean

variable [DecidableEq τ]

omit [Fintype τ] [DecidableEq τ] in
/-- The characters `S ↦ χ_S`, as an embedding. -/
noncomputable def chiEmb [Finite τ] : Finset τ ↪ MvPolynomial τ ℝ :=
  ⟨Cube.chiPoly, Cube.chiPoly_injective⟩

omit [DecidableEq τ] in
/-- The sets of size at most `k`. -/
def levels (k : ℕ) : Finset (Finset τ) := {S | S.card ≤ k}

omit [DecidableEq τ] in
theorem mem_levels {k : ℕ} {S : Finset τ} : S ∈ levels k ↔ S.card ≤ k := by
  simp [levels]

omit [DecidableEq τ] in
theorem card_levels_le (k : ℕ) :
    (levels k : Finset (Finset τ)).card ≤ ∑ j ∈ range (k + 1), (Fintype.card τ).choose j :=
  (card_filter_card_le k).le

/-- **Orthonormality of characters**: `L₀((∑_S x_S χ_S)²) = ∑_S x_S²` for the uniform
distribution `L₀` on `{0, 1}^τ`. -/
theorem uniform_sq_sum (d : ℕ) (F : Finset (Finset τ)) (x : MvPolynomial τ ℝ → ℝ) :
    PseudoExpectation.uniform d Cube.point ((∑ b ∈ F.map chiEmb, C (x b) * b) ^ 2) =
      ∑ b ∈ F.map chiEmb, x b ^ 2 := by
  simp only [sum_map, PseudoExpectation.uniform_apply, eval_pow, map_sum, eval_mul, eval_C, chiEmb,
    Function.Embedding.coeFn_mk, Cube.eval_chiPoly, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  have e : ∑ a : τ → Bool, (∑ S ∈ F, x (Cube.chiPoly S) * Cube.chi S a) ^ 2 =
      ∑ S ∈ F, ∑ T ∈ F, x (Cube.chiPoly S) * x (Cube.chiPoly T) *
        ∑ a, Cube.chi S a * Cube.chi T a := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun T _ ↦ sum_congr rfl fun a _ ↦ by ring
  rw [e, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  simp only [Cube.sum_chi_mul_chi, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left hS]
  field_simp

omit [DecidableEq τ] in
/-- **Fourier expansion**: a polynomial `p` of degree at most `k` agrees on `{0, 1}^τ` with
`∑_{|S| ≤ k} p̂(S) χ_S`, so their difference is a derived equality in degree `k`. -/
theorem exists_derivesEq_sub_sum {k : ℕ} {p : MvPolynomial τ ℝ} (hp : p.totalDegree ≤ k) :
    ∃ x : MvPolynomial τ ℝ → ℝ, ∃ Z, DerivesEq (booleanSystem univ id) k Z
      (p - ∑ b ∈ (levels k).map chiEmb, C (x b) * b) := by
  classical
  refine ⟨fun b ↦ (∑ a, eval (Cube.point a) p * eval (Cube.point a) b) / 2 ^ Fintype.card τ, _,
    Cube.derivesEq_of_eval_point_eq_zero ?_ fun a ↦ ?_⟩
  · refine (totalDegree_sub_le_of_le hp (totalDegree_finsetSum_le fun b hb ↦ ?_)).trans
      (max_self k).le
    obtain ⟨S, hS, rfl⟩ := mem_map.1 hb
    exact (totalDegree_C_mul_le _ _).trans ((Cube.totalDegree_chiPoly_le S).trans
      (mem_levels.1 hS))
  · simp only [sum_map, chiEmb, Function.Embedding.coeFn_mk, eval_sub, map_sum, eval_mul, eval_C,
      Cube.eval_chiPoly]
    rw [sub_eq_zero]
    conv_lhs => rw [← Cube.sum_fourierCoeff_mul_chi (fun a ↦ eval (Cube.point a) p) a]
    simp only [Cube.fourierCoeff]
    refine (sum_subset (subset_univ _) fun S _ hS ↦ ?_).symm
    rw [mem_levels, not_le] at hS
    rw [Cube.sum_eval_mul_chi_eq_zero p (hp.trans_lt hS), zero_div, zero_mul]

end Duality.Boolean

namespace Derives

open Duality.Boolean in
/-- **Duality on the cube**: if `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation satisfying
`xᵢ² = xᵢ` and `deg g ≤ d`, then `g ≥ 0` from these equalities, in degree `d` and size
`(2d + (1 + 2d) 9^{⌊d/2⌋} N) ‖g‖₁`, `N = ∑_{j ≤ ⌊d/2⌋} binom(n, j)`.

Extends [Mar03, Theorem 3.1] (on `{xᵢ² = xᵢ}` and on `{xᵢ² = 1}`) and [Lau09, Lemma 6.6] (on `{xᵢ² =
xᵢ}`), which give no duality gap, with no size bound: an explicit size, by the trace bound as in
[ODo17, §4] (there on `{xᵢ² = 1}`). -/
theorem boolean_of_forall_nonneg_pseudoExpectation {d : ℕ} {g : MvPolynomial τ ℝ}
    (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation τ d, E.Satisfies (booleanSystem univ id) → 0 ≤ E g) :
    Derives (booleanSystem univ id) d 0
      ((2 * d + (1 + 2 * d) * 9 ^ (d / 2) *
        ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ)) * coeffNorm1 g) g := by
  classical
  have hempty : ∀ S : Finset (MvPolynomial τ ℝ),
      (S : Set (MvPolynomial τ ℝ)) ⊆ (booleanSystem univ id).ineq → S = ∅ := fun S hS ↦ by
    rwa [ineq_booleanSystem, Set.subset_empty_iff, coe_eq_empty] at hS
  have hB : ∀ k, 2 * k ≤ d → ∀ b ∈ (levels k).map (chiEmb (τ := τ)),
      b.totalDegree ≤ k ∧ coeffNorm1 b ≤ (3 : ℝ) ^ (d / 2) := fun k hk b hb ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_map.1 hb
    have hSk := mem_levels.1 hS
    exact ⟨(Cube.totalDegree_chiPoly_le S).trans hSk, (Cube.coeffNorm1_chiPoly_le S).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  have hN : ∀ k, 2 * k ≤ d → (((levels k).map (chiEmb (τ := τ))).card : ℝ) ≤
      ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ) := fun k hk ↦ by
    rw [card_map]
    calc ((levels k : Finset (Finset τ)).card : ℝ)
        ≤ ∑ j ∈ range (k + 1), ((Fintype.card τ).choose j : ℝ) := by
          exact_mod_cast card_levels_le k
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ ↦ by positivity
  have hideal : ∀ e : MvPolynomial τ ℝ, (∃ Z, DerivesEq (booleanSystem univ id) d Z e) →
      DerivesEq (booleanSystem univ id) d (2 * d * coeffNorm1 e) e := fun e ⟨_, he⟩ ↦
    Cube.derivesEq_of_eval_point_eq_zero he.totalDegree_le fun a ↦
      DerivesEq.eval_eq_zero (fun _ hh ↦ Cube.eval_point_eq_zero_of_mem a hh) he
  have hmargin : ∀ S : Finset (MvPolynomial τ ℝ),
      (S : Set (MvPolynomial τ ℝ)) ⊆ (booleanSystem univ id).ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∀ x : MvPolynomial τ ℝ → ℝ,
        1 * ∑ b ∈ (levels ((d - ∑ p ∈ S, p.totalDegree) / 2)).map chiEmb, x b ^ 2 ≤
          PseudoExpectation.uniform d Cube.point
            ((∑ b ∈ (levels ((d - ∑ p ∈ S, p.totalDegree) / 2)).map chiEmb,
            C (x b) * b) ^ 2 * ∏ p ∈ S, p) := fun S hS _ x ↦ by
    rw [hempty S hS, sum_empty, prod_empty, Nat.sub_zero, mul_one, one_mul]
    exact (uniform_sq_sum d _ x).ge
  have key := of_forall_nonneg_pseudoExpectation (q := 0) (P := 1) (τ := 1) (by simp) hB hN
    (fun k _ p hp ↦ exists_derivesEq_sub_sum hp) (by positivity) hideal
    (PseudoExpectation.uniform d Cube.point) (PseudoExpectation.satisfies_uniform (by simp)
      fun a _ hh ↦ Cube.eval_point_eq_zero_of_mem a hh) one_pos hmargin
    (fun S hS _ ↦ by simp [hempty S hS]) (fun S hS _ ↦ by simp [hempty S hS]) hg h
  refine key.mono_size ?_
  set N := ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ)
  have h9 : ((3 : ℝ) ^ (d / 2)) ^ 2 = 9 ^ (d / 2) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h9, mul_one, div_one]
  calc _ ≤ 2 * d * coeffNorm1 g + (1 + 2 * d) * 9 ^ (d / 2) * N * coeffNorm1 g := by
        gcongr
        exact PseudoExpectation.uniform_le_coeffNorm1 (fun a i ↦ by
          rcases Cube.point_mem a i with h | h <;> simp [h]) g
    _ = _ := by ring

end Derives

end SoS
