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

public import LeanPool.SumOfSquares.CubeReduction
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Boolean
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube

/-!
# Duality on the `±1` cube

For variables `xᵢ = X i`, `i : τ`, `n = |τ|`:

* **Duality on the `±1` cube** (`SoS.Derives.cube_of_forall_nonneg_pseudoExpectation`): if
  `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation `𝔼` satisfying `xᵢ² = 1`
  (`SoS.cubeSystem τ`) and `deg g ≤ d`, then `g ≥ 0` from these equalities in degree `d`, with no
  hypotheses in any term of the proof, and size `(d + (1 + d) N) ‖g‖₁`,
  `N = ∑_{j ≤ ⌊d/2⌋} binom(n, j)`.
* By the reduction modulo `xᵢ² = 1` (`SoS.DerivesEq.sub_cubeReduce`, in
  `SumOfSquares.CubeReduction`), a polynomial `e` of degree at most `k` that vanishes on `{±1}^τ`
  is a derived equality in degree `k` and size `k ‖e‖₁`
  (`SoS.Duality.CubePM.derivesEq_of_eval_eq_zero`).
  The uniform distribution on `{±1}^τ` (`SoS.PseudoExpectation.uniform` on the points
  `SoS.Duality.CubePM.point`) is a pseudo-expectation of every degree satisfying `xᵢ² = 1`.

**Proof.** Duality (`SoS.Derives.of_forall_nonneg_pseudoExpectation`) with `B_k` the monomials
`x_S = ∏_{i ∈ S} xᵢ`, `|S| ≤ k` (`‖x_S‖₁ = 1`), and `L₀` the uniform distribution on
`{±1}^τ`, for which they are orthonormal (`τ = 1`). A polynomial of degree at most `k` equals its
reduction, a combination of the `x_S` with `|S| ≤ k`, up to a derived equality of degree `k`, by
`x^{a+2} - x^a = x^a (x² - 1)`. A derived equality `e` vanishes on the cube, so its reduction,
multilinear, is `0`, and `e` has one of size at most `d ‖e‖₁` (`κ = d`); and `L₀(g) ≤ ‖g‖₁`.

## References

* [M. Marshall, *Optimization of polynomial functions*][Mar03]
* [R. O'Donnell, *SOS is not obviously automatizable, even approximately*][ODo17]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {τ : Type*}

namespace Duality.CubePM

/-! ### Polynomials that vanish on `{±1}^τ` -/

/-- The equalities `xᵢ² = 1` hold at every point of `{±1}^τ`. -/
theorem eval_eq_zero_of_mem {x : τ → ℝ} (hx : ∀ i, x i ^ 2 = 1) :
    ∀ h ∈ (cubeSystem τ).eq, eval x h = 0 := by
  rintro _ ⟨i, rfl⟩
  simp [hx i]

/-- The reduction modulo `xᵢ² = 1` has degree at most `1` in every variable. -/
private theorem degreeOf_cubeReduce_lt (p : MvPolynomial τ ℝ) (i : τ) :
    (cubeReduce p).degreeOf i < 2 := by
  classical
  refine (degreeOf_lt_iff (by norm_num)).2 fun m' hm' ↦ ?_
  obtain ⟨m, -, hm⟩ := mem_biUnion.1 (support_sum hm')
  rw [mem_singleton.1 (support_monomial_subset hm), parityExp_apply]
  exact Nat.mod_lt _ two_pos

/-- A polynomial of degree at most `k` that vanishes on `{±1}^τ` is a derived equality from
`xᵢ² = 1`, in degree `k` and size `k ‖e‖₁`. -/
theorem derivesEq_of_eval_eq_zero [Finite τ] {e : MvPolynomial τ ℝ} {k : ℕ}
    (hk : e.totalDegree ≤ k) (he : ∀ x : τ → ℝ, (∀ i, x i ^ 2 = 1) → eval x e = 0) :
    DerivesEq (cubeSystem τ) k (k * coeffNorm1 e) e := by
  have h0 : cubeReduce e = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ {-1, 1})
      (fun i ↦ (degreeOf_cubeReduce_lt e i).trans_eq (card_pair (by norm_num)).symm) fun x hx ↦ ?_
    have hx' : ∀ i, x i ^ 2 = 1 := fun i ↦ by
      rcases mem_insert.1 (hx i) with h | h
      · rw [h]
        norm_num
      · rw [mem_singleton.1 h, one_pow]
    have h2 := (DerivesEq.sub_cubeReduce e).eval_eq_zero (eval_eq_zero_of_mem hx')
    rwa [eval_sub, he x hx', zero_sub, neg_eq_zero] at h2
  refine ((DerivesEq.sub_cubeReduce e).mono hk ?_).congr (by rw [h0, sub_zero])
  gcongr

/-! ### The monomials `x_S` -/

/-- The monomials `S ↦ x_S = ∏_{i ∈ S} xᵢ`, as an embedding. -/
noncomputable def monomialEmb : Finset τ ↪ MvPolynomial τ ℝ :=
  ⟨fun S ↦ ∏ i ∈ S, X i, fun S T h ↦ Finsupp.sum_single_one_injective <|
    monomial_left_injective (R := ℝ) one_ne_zero <|
      (prod_X_eq_monomial S fun i ↦ i).symm.trans (h.trans (prod_X_eq_monomial T fun i ↦ i))⟩

@[simp] theorem monomialEmb_apply (S : Finset τ) :
    monomialEmb S = ∏ i ∈ S, (X i : MvPolynomial τ ℝ) :=
  rfl

/-- A reduced monomial is a multiple of some `x_S`. -/
theorem monomial_parityExp (m : τ →₀ ℕ) (c : ℝ) :
    monomial (parityExp m) c = C c * monomialEmb (parityExp m).support := by
  classical
  have e : (∑ i ∈ (parityExp m).support, Finsupp.single i 1 : τ →₀ ℕ) = parityExp m := by
    ext i
    simp only [Finsupp.finset_sum_single_one_apply, Finsupp.mem_support_iff, parityExp_apply]
    split_ifs <;> omega
  rw [monomialEmb_apply, prod_X_eq_monomial _ fun i ↦ i, e, C_mul_monomial, mul_one]

private theorem card_support_parityExp_le (m : τ →₀ ℕ) :
    (parityExp m).support.card ≤ m.degree :=
  calc (parityExp m).support.card ≤ m.support.card := card_le_card Finsupp.support_mapRange
    _ = ∑ _i ∈ m.support, 1 := card_eq_sum_ones _
    _ ≤ ∑ i ∈ m.support, m i :=
        sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    _ = m.degree := rfl

/-- The point `(sgn aᵢ)ᵢ` of `{±1}^τ`. -/
def point (a : τ → Bool) : τ → ℝ := fun i ↦ Cube.sgn (a i)

theorem eval_point_monomialEmb (S : Finset τ) (a : τ → Bool) :
    eval (point a) (monomialEmb S) = Cube.chi S a := by
  simp [point, Cube.chi]

variable [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
open Duality.Boolean (levels mem_levels) in
/-- A polynomial `p` of degree at most `k` is a combination of the monomials `x_S`, `|S| ≤ k`,
up to a derived equality in degree `k`: its reduction. -/
theorem exists_derivesEq_sub_sum {k : ℕ} {p : MvPolynomial τ ℝ} (hp : p.totalDegree ≤ k) :
    ∃ x : MvPolynomial τ ℝ → ℝ, ∃ Z, DerivesEq (cubeSystem τ) k Z
      (p - ∑ b ∈ (levels k).map monomialEmb, C (x b) * b) := by
  classical
  set g : (τ →₀ ℕ) → MvPolynomial τ ℝ := fun m ↦ monomialEmb (parityExp m).support
  have hg : ∀ m ∈ p.support, g m ∈ (levels k).map monomialEmb := fun m hm ↦
    mem_map_of_mem _ (mem_levels.2 ((card_support_parityExp_le m).trans
      ((le_totalDegree hm).trans hp)))
  refine ⟨fun b ↦ ∑ m ∈ p.support with g m = b, p.coeff m, _,
    ((DerivesEq.sub_cubeReduce p).mono_degree hp).congr ?_⟩
  rw [cubeReduce, ← sum_fiberwise_of_maps_to hg]
  congr 1
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [monomial_parityExp, ← (mem_filter.1 hm).2]

/-! ### The uniform distribution on `{±1}^τ` -/

/-- **Orthonormality of monomials**: `L₀((∑_S c_S x_S)²) = ∑_S c_S²` for the uniform
distribution `L₀` on `{±1}^τ`. -/
theorem uniform_sq_sum (d : ℕ) (F : Finset (Finset τ)) (x : MvPolynomial τ ℝ → ℝ) :
    PseudoExpectation.uniform d point ((∑ b ∈ F.map monomialEmb, C (x b) * b) ^ 2) =
      ∑ b ∈ F.map monomialEmb, x b ^ 2 := by
  simp only [sum_map, PseudoExpectation.uniform_apply, eval_pow, map_sum, eval_mul, eval_C,
    eval_point_monomialEmb, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have e : ∑ a : τ → Bool, (∑ S ∈ F, x (monomialEmb S) * Cube.chi S a) ^ 2 =
      ∑ S ∈ F, ∑ T ∈ F, x (monomialEmb S) * x (monomialEmb T) *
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

end Duality.CubePM

namespace Derives

variable [Fintype τ]

open Duality.CubePM in
open Duality.Boolean (levels mem_levels card_levels_le) in
/-- **Duality on the `±1` cube**: if `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation
satisfying `xᵢ² = 1` and `deg g ≤ d`, then `g ≥ 0` from these equalities, in degree `d` and size
`(d + (1 + d) N) ‖g‖₁`, `N = ∑_{j ≤ ⌊d/2⌋} binom(n, j)`.

Extends [Mar03, Theorem 3.1] (on `{xᵢ² = xᵢ}` and on `{xᵢ² = 1}`) and [Lau09, Lemma 6.6] (on `{xᵢ² =
xᵢ}`), which give no duality gap, with no size bound: an explicit size, by the trace bound as in
[ODo17, §4] (there on `{xᵢ² = 1}`). -/
theorem cube_of_forall_nonneg_pseudoExpectation {d : ℕ} {g : MvPolynomial τ ℝ}
    (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation τ d, E.Satisfies (cubeSystem τ) → 0 ≤ E g) :
    Derives (cubeSystem τ) d 0
      ((d + (1 + d) * ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ)) *
        coeffNorm1 g) g := by
  classical
  have hempty : ∀ S : Finset (MvPolynomial τ ℝ),
      (S : Set (MvPolynomial τ ℝ)) ⊆ (cubeSystem τ).ineq → S = ∅ := fun S hS ↦ by
    rwa [show (cubeSystem τ).ineq = ∅ from rfl, Set.subset_empty_iff, coe_eq_empty] at hS
  have hB : ∀ k, 2 * k ≤ d → ∀ b ∈ (levels k).map (monomialEmb (τ := τ)),
      b.totalDegree ≤ k ∧ coeffNorm1 b ≤ 1 := fun k _ b hb ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_map.1 hb
    rw [monomialEmb_apply]
    exact ⟨(totalDegree_prod_X_le S fun i ↦ i).trans (mem_levels.1 hS),
      (coeffNorm1_prod_X S fun i ↦ i).le⟩
  have hN : ∀ k, 2 * k ≤ d → (((levels k).map (monomialEmb (τ := τ))).card : ℝ) ≤
      ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ) := fun k hk ↦ by
    rw [card_map]
    calc ((levels k : Finset (Finset τ)).card : ℝ)
        ≤ ∑ j ∈ range (k + 1), ((Fintype.card τ).choose j : ℝ) := by
          exact_mod_cast card_levels_le k
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ ↦ by positivity
  have hideal : ∀ e : MvPolynomial τ ℝ, (∃ Z, DerivesEq (cubeSystem τ) d Z e) →
      DerivesEq (cubeSystem τ) d (d * coeffNorm1 e) e := fun e ⟨_, he⟩ ↦
    derivesEq_of_eval_eq_zero he.totalDegree_le fun x hx ↦
      he.eval_eq_zero (eval_eq_zero_of_mem hx)
  have hmargin : ∀ S : Finset (MvPolynomial τ ℝ),
      (S : Set (MvPolynomial τ ℝ)) ⊆ (cubeSystem τ).ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∀ x : MvPolynomial τ ℝ → ℝ,
        1 * ∑ b ∈ (levels ((d - ∑ p ∈ S, p.totalDegree) / 2)).map monomialEmb, x b ^ 2 ≤
          PseudoExpectation.uniform d point
            ((∑ b ∈ (levels ((d - ∑ p ∈ S, p.totalDegree) / 2)).map monomialEmb,
            C (x b) * b) ^ 2 * ∏ p ∈ S, p) := fun S hS _ x ↦ by
    rw [hempty S hS, sum_empty, prod_empty, Nat.sub_zero, mul_one, one_mul]
    exact (uniform_sq_sum d _ x).ge
  have key := of_forall_nonneg_pseudoExpectation (q := 0) (P := 1) (τ := 1)
    (by simp [cubeSystem]) hB hN (fun k _ p hp ↦ exists_derivesEq_sub_sum hp) (by positivity)
    hideal (PseudoExpectation.uniform d point)
    (PseudoExpectation.satisfies_uniform (by simp [cubeSystem])
      fun a ↦ eval_eq_zero_of_mem fun i ↦ Cube.sgn_sq (a i)) one_pos hmargin
    (fun S hS _ ↦ by simp [hempty S hS]) (fun S hS _ ↦ by simp [hempty S hS]) hg h
  refine key.mono_size ?_
  set N := ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ)
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hg0 := coeffNorm1_nonneg g
  rw [one_pow, mul_one, mul_one, div_one]
  calc _ ≤ d * coeffNorm1 g + (1 + d) * N * coeffNorm1 g := by
        gcongr
        exact PseudoExpectation.uniform_le_coeffNorm1 (fun a i ↦ by
          unfold point Cube.sgn
          split_ifs <;> norm_num) g
    _ = _ := by ring

end Derives

end SoS
