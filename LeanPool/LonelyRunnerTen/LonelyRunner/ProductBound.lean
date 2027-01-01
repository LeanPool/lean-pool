/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Rounding

/-!
# T6 (Complete Weighted Rounding Lemma) and Product-Bound Assembly

This file completes the formalization of **T6** (the weighted rounding lemma on `ℝⁿ`) on top of the
abstract inner-product core in `LonelyRunner.Rounding`, and provides the product-bound assembly
lemmas bridging T6 and geometric/logarithmic bounds to the `hprod` arrow (`log ∏ v_i < B`) in
`LonelyRunner.Glue`.

## Main results

### Part 1: Weighted inner product and Euclidean isometry
* `wInner`, `wNormSq`: weighted inner product `⟨x, y⟩_q = ∑ k, x_k y_k / q_k` and squared norm.
* `weightEquiv`: linear equivalence `Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` given by
  `(Φ x)_k = x_k / √(q_k)`.
* `wInner_eq_inner`, `wNormSq_eq_norm_sq`: `Φ` is an isometry from `wInner q` to the standard
  Euclidean inner product.

### Part 2: Complete T6 (Weighted Rounding Lemma)
For any subspace `L : Submodule ℝ (Fin n → ℝ)` and positive weights `q : Fin n → ℝ`:
* `leverageScore q hq L k`: `h_k = ⟨P e_k, e_k⟩ = ‖P e_k‖²`, where `P` is the orthogonal
  projection onto `Φ(L)` in `EuclideanSpace ℝ (Fin n)`.
* `leverageScore_bounds` (T6.1): `0 ≤ h_k ∧ h_k ≤ 1`.
* `sum_leverageScore` (T6.2): `∑ k, h_k = Module.finrank ℝ L`.
* `sum_leverageScore_subset_le` (T6.3): for any `F : Finset (Fin n)`,
  `∑ k ∈ F, h_k ≤ Module.finrank ℝ (L.map (restrictToF F))`, and hence `≤ rank(V|_F)` for `L ≤ V`
  (`sum_leverageScore_subset_le_of_le`).
* `coord_rounding_bound` (T6.4): for every `y ∈ L` and `k : Fin n`,
  `|y_k| ≤ √(wNormSq q y) * √(q_k * h_k)`.
* `coord_rounding_bound_projOff`: instantiation for `y' = y - τ* v ∈ V ∩ v^⊥`.

### Part 3: Product-bound assembly helpers
* `log_prod_eq_sum_log`, `log_prod_lt_of_prod_lt_exp`, `log_prod_lt_of_coord_le`:
  logarithmic product-bound reductions feeding directly into `hprod` in `Glue.lean`.
* `prod_leverageScore_le`, `prod_leverageScore_subset_le`, `prod_weighted_leverageScore_le`:
  exact AM-GM inequalities on leverage scores using the trace identity and subset rank bound.
* `prod_abs_coord_sq_le`, `prod_abs_coord_le`, `log_prod_le_of_rounding`:
  T6-based coordinate product and log-product bounds.
-/

@[expose] public section

namespace LonelyRunner

open scoped RealInnerProductSpace BigOperators

section WeightedInner

variable {n : ℕ}

/-- Weighted inner product `⟨x, y⟩_q = ∑ k, x k * y k / q k` on `Fin n → ℝ`. -/
noncomputable def wInner (q : Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k / q k

/-- Weighted squared norm `‖x‖_q² = ⟨x, x⟩_q`. -/
noncomputable def wNormSq (q : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  wInner q x x

theorem wInner_comm (q x y : Fin n → ℝ) : wInner q x y = wInner q y x := by
  unfold wInner
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem wInner_add_right (q x y z : Fin n → ℝ) :
    wInner q x (y + z) = wInner q x y + wInner q x z := by
  unfold wInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  ring

theorem wInner_smul_right (q : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    wInner q x (c • y) = c * wInner q x y := by
  unfold wInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem wInner_sub_left (q x y z : Fin n → ℝ) :
    wInner q (x - y) z = wInner q x z - wInner q y z := by
  unfold wInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem wInner_smul_left (q : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    wInner q (c • x) y = c * wInner q x y := by
  rw [wInner_comm, wInner_smul_right, wInner_comm]

theorem wNormSq_nonneg {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (x : Fin n → ℝ) :
    0 ≤ wNormSq q x := by
  unfold wNormSq wInner
  exact Finset.sum_nonneg fun k _ => div_nonneg (mul_self_nonneg (x k)) (hq k).le

/-- Linear equivalence `Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` defined by
`(Φ x)_k = x_k / √(q_k)`, with inverse `(Φ⁻¹ z)_k = z_k * √(q_k)`. -/
noncomputable def weightEquiv (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) :
    (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k => x k / Real.sqrt (q k))
  invFun z := fun k => z.ofLp k * Real.sqrt (q k)
  map_add' x y := by
    ext k
    simp [add_div]
  map_smul' c x := by
    ext k
    simp [mul_div_assoc]
  left_inv x := by
    ext k
    have hsq : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    simp [div_mul_cancel₀ _ hsq]
  right_inv z := by
    ext k
    have hsq : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
    simp [mul_div_cancel_right₀ _ hsq]

@[simp]
theorem weightEquiv_apply (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (x : Fin n → ℝ) (k : Fin n) :
    (weightEquiv q hq x).ofLp k = x k / Real.sqrt (q k) := rfl

@[simp]
theorem weightEquiv_symm_apply (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (weightEquiv q hq).symm z k = z.ofLp k * Real.sqrt (q k) := rfl

/-- `weightEquiv` turns `wInner q` into the standard Euclidean inner product. -/
theorem wInner_eq_inner (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (x y : Fin n → ℝ) :
    wInner q x y = inner ℝ (weightEquiv q hq x) (weightEquiv q hq y) := by
  unfold wInner
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [weightEquiv_apply, RCLike.inner_apply, conj_trivial]
  have hsq : Real.sqrt (q k) * Real.sqrt (q k) = q k := Real.mul_self_sqrt (hq k).le
  calc
    x k * y k / q k = (x k * y k) / (Real.sqrt (q k) * Real.sqrt (q k)) := by rw [hsq]
    _ = y k / Real.sqrt (q k) * (x k / Real.sqrt (q k)) := by ring

/-- `wNormSq q x = ‖weightEquiv q hq x‖²`. -/
theorem wNormSq_eq_norm_sq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (x : Fin n → ℝ) :
    wNormSq q x = ‖weightEquiv q hq x‖ ^ 2 := by
  unfold wNormSq
  rw [wInner_eq_inner q hq x x, real_inner_self_eq_norm_sq]

theorem wNormSq_eq_zero_iff {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) {x : Fin n → ℝ} :
    wNormSq q x = 0 ↔ x = 0 := by
  rw [wNormSq_eq_norm_sq q hq, sq_eq_zero_iff, norm_eq_zero]
  exact (weightEquiv q hq).map_eq_zero_iff

/-- Weighted orthogonal complement `v^⊥` of a vector `v` under `wInner q`. -/
def wOrthogonal (q : Fin n → ℝ) (v : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | wInner q v x = 0}
  add_mem' {x y} hx hy := by
    change wInner q v (x + y) = 0
    rw [wInner_add_right, hx, hy, add_zero]
  zero_mem' := by
    change wInner q v 0 = 0
    unfold wInner
    simp
  smul_mem' c {x} hx := by
    change wInner q v (c • x) = 0
    rw [wInner_smul_right, hx, mul_zero]

/-- Projection of `y` off `v` in the `wInner q` inner product: `y - τ* v` where
`τ* = ⟨y, v⟩_q / ‖v‖_q²` (or `0` when `v = 0`). -/
noncomputable def wProjOff (q : Fin n → ℝ) (v y : Fin n → ℝ) : Fin n → ℝ :=
  y - (wInner q y v / wNormSq q v) • v

theorem wProjOff_mem_inf {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v y : Fin n → ℝ} (hv : v ∈ V) (hy : y ∈ V) :
    wProjOff q v y ∈ V ⊓ wOrthogonal q v := by
  refine ⟨V.sub_mem hy (V.smul_mem _ hv), ?_⟩
  change wInner q v (y - (wInner q y v / wNormSq q v) • v) = 0
  rw [wInner_comm, wInner_sub_left, wInner_smul_left]
  by_cases hv0 : v = 0
  · subst hv0
    unfold wInner
    simp
  · have hnv : wNormSq q v ≠ 0 := by
      intro h
      exact hv0 ((wNormSq_eq_zero_iff hq).mp h)
    unfold wNormSq at hnv ⊢
    rw [div_mul_cancel₀ _ hnv, sub_self]

end WeightedInner

section T6Complete

variable {n : ℕ}

/-- Inner product with the `k`-th standard basis vector `e_k` in `EuclideanSpace ℝ (Fin n)`. -/
private theorem inner_single_one (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    inner ℝ z (EuclideanSpace.single k (1 : ℝ)) = z.ofLp k := by
  rw [EuclideanSpace.inner_single_right]
  simp

private theorem norm_single_one (k : Fin n) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_single_one]
    simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

/-- Orthogonal projection of `e` onto a subspace `K` of `EuclideanSpace ℝ (Fin n)` satisfies the
hypotheses of `rounding_core`. -/
private theorem starProjection_perp (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n)) :
    ∀ z ∈ K, inner ℝ z (e - K.starProjection e) = 0 := by
  intro z hz
  have hmem : e - K.starProjection e ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal e
  exact (Submodule.mem_orthogonal K _).mp hmem z hz

/-- Expansion of the orthogonal projection onto a finite-dimensional subspace `K` in an
orthonormal basis of `K`. -/
private theorem starProjection_eq_sum_onb (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    K.starProjection v =
      ∑ j : Fin (Module.finrank ℝ K),
        inner ℝ ((stdOrthonormalBasis ℝ K j : K) : EuclideanSpace ℝ (Fin n)) v •
          ((stdOrthonormalBasis ℝ K j : K) : EuclideanSpace ℝ (Fin n)) := by
  set b := stdOrthonormalBasis ℝ K
  let pv : K := ⟨K.starProjection v, Submodule.starProjection_apply_mem K v⟩
  have hrepr : ∑ j, inner ℝ (b j) pv • b j = pv := b.sum_repr' pv
  have hval := congrArg (Subtype.val : K → EuclideanSpace ℝ (Fin n)) hrepr
  simp only [Submodule.coe_sum, SetLike.val_smul] at hval
  change (pv : EuclideanSpace ℝ (Fin n)) = _
  rw [← hval]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hcore := rounding_core K v (K.starProjection v)
    ((b j : K) : EuclideanSpace ℝ (Fin n)) (Submodule.starProjection_apply_mem K v)
    (starProjection_perp K v) (b j).property
  exact hcore.1.symm

/-- Trace identity for any subspace `K` of `EuclideanSpace ℝ (Fin n)`:
`∑ k, ⟨P_K e_k, e_k⟩ = dim K`. -/
theorem sum_inner_starProjection_single (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ k : Fin n, inner ℝ (K.starProjection (EuclideanSpace.single k (1 : ℝ)))
      (EuclideanSpace.single k (1 : ℝ)) =
      (Module.finrank ℝ K : ℝ) := by
  set b := stdOrthonormalBasis ℝ K
  have hterm : ∀ k : Fin n,
      inner ℝ (K.starProjection (EuclideanSpace.single k (1 : ℝ)))
        (EuclideanSpace.single k (1 : ℝ)) =
      ∑ j : Fin (Module.finrank ℝ K), (((b j : K) : EuclideanSpace ℝ (Fin n)).ofLp k) ^ 2 := by
    intro k
    rw [starProjection_eq_sum_onb K (EuclideanSpace.single k (1 : ℝ))]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, inner_single_one, sq]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hnorm : ∀ j : Fin (Module.finrank ℝ K),
      ∑ k : Fin n, (((b j : K) : EuclideanSpace ℝ (Fin n)).ofLp k) ^ 2 = 1 := by
    intro j
    have h1 : ‖((b j : K) : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 j
    have hsq := EuclideanSpace.norm_sq_eq ((b j : K) : EuclideanSpace ℝ (Fin n))
    rw [h1, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  simp_rw [hnorm]
  simp

/-- Coordinate restriction `x ↦ x|_F` as a linear map `(Fin n → ℝ) →ₗ[ℝ] (F → ℝ)`. -/
def restrictToF (F : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate projection onto `F` in `EuclideanSpace ℝ (Fin n)`. -/
private def coordProj (F : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun k => if k ∈ F then z.ofLp k else 0)
  map_add' x y := by
    ext k
    by_cases hk : k ∈ F <;> simp [hk]
  map_smul' c x := by
    ext k
    by_cases hk : k ∈ F <;> simp [hk]

private theorem norm_coordProj_le (F : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    ‖coordProj F z‖ ≤ ‖z‖ := by
  have hsq : ‖coordProj F z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ F
    · simp [coordProj, hk]
    · simp [coordProj, hk, sq_nonneg]
  nlinarith [norm_nonneg (coordProj F z), norm_nonneg z]

private theorem inner_coordProj_single_of_mem {F : Finset (Fin n)} {k : Fin n} (hk : k ∈ F)
    (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (coordProj F z) (EuclideanSpace.single k (1 : ℝ)) =
      inner ℝ z (EuclideanSpace.single k (1 : ℝ)) := by
  rw [inner_single_one, inner_single_one]
  simp [coordProj, hk]

/-- The image of `L` under `weightEquiv q hq` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def weightedSubspace (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  L.map (weightEquiv q hq).toLinearMap

/-- The leverage score `h_k = ⟨P e_k, e_k⟩` of coordinate `k` with respect to subspace `L` and
positive weights `q`, where `P` is the orthogonal projection onto `Φ(L)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leverageScore (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) : ℝ :=
  inner ℝ ((weightedSubspace q hq L).starProjection (EuclideanSpace.single k (1 : ℝ)))
    (EuclideanSpace.single k (1 : ℝ))

/-- Equivalently, `h_k = ‖P e_k‖²`. -/
theorem leverageScore_eq_norm_sq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    leverageScore q hq L k =
      ‖(weightedSubspace q hq L).starProjection (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
  unfold leverageScore
  set K := weightedSubspace q hq L
  set e := EuclideanSpace.single k (1 : ℝ)
  exact (rounding_core K e (K.starProjection e) (K.starProjection e)
    (Submodule.starProjection_apply_mem K e) (starProjection_perp K e)
    (Submodule.starProjection_apply_mem K e)).2.2

/-- **T6, Claim 1 (Bounds):** `0 ≤ h_k ≤ 1` for every coordinate `k`. -/
theorem leverageScore_bounds (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    0 ≤ leverageScore q hq L k ∧ leverageScore q hq L k ≤ 1 := by
  rw [leverageScore_eq_norm_sq]
  refine ⟨sq_nonneg _, ?_⟩
  set K := weightedSubspace q hq L
  set e := EuclideanSpace.single k (1 : ℝ)
  have hle : ‖K.starProjection e‖ ≤ ‖e‖ :=
    proj_norm_le K e (K.starProjection e)
      (Submodule.starProjection_apply_mem K e) (starProjection_perp K e)
  rw [norm_single_one] at hle
  nlinarith [norm_nonneg (K.starProjection e)]

theorem leverageScore_nonneg (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    0 ≤ leverageScore q hq L k :=
  (leverageScore_bounds q hq L k).1

theorem leverageScore_le_one (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (k : Fin n) :
    leverageScore q hq L k ≤ 1 :=
  (leverageScore_bounds q hq L k).2

/-- **T6, Claim 2 (Trace identity):** `∑ k, h_k = dim L`. -/
theorem sum_leverageScore (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ∑ k : Fin n, leverageScore q hq L k = (Module.finrank ℝ L : ℝ) := by
  unfold leverageScore
  rw [sum_inner_starProjection_single]
  congr 1
  exact LinearEquiv.finrank_map_eq (weightEquiv q hq) L

/-- Finrank of `Φ(L)` projected onto coordinates `F` equals the finrank of `L|_F`. -/
private theorem finrank_coordProj_weightedSubspace (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    Module.finrank ℝ ((weightedSubspace q hq L).map (coordProj F)) =
      Module.finrank ℝ (L.map (restrictToF F)) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (coordProj F).comp (weightEquiv q hq).toLinearMap
  have hmap : (weightedSubspace q hq L).map (coordProj F) = L.map f := by
    unfold weightedSubspace
    exact (Submodule.map_comp (weightEquiv q hq).toLinearMap (coordProj F) L).symm
  rw [hmap, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  have hker : LinearMap.ker (f.domRestrict L) = LinearMap.ker ((restrictToF F).domRestrict L) := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, f, LinearMap.comp_apply]
    constructor
    · intro h0
      ext ⟨k, hk⟩
      have hk0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp k) h0
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hk, ↓reduceIte,
        WithLp.ofLp_zero, Pi.zero_apply] at hk0
      change x k / Real.sqrt (q k) = 0 at hk0
      have hsq : Real.sqrt (q k) ≠ 0 := (Real.sqrt_pos.mpr (hq k)).ne'
      exact (div_eq_zero_iff.mp hk0).resolve_right hsq
    · intro h0
      ext k
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply]
      split_ifs with hk
      · have hk0 := congrFun h0 ⟨k, hk⟩
        simp only [restrictToF, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk0
        change x k / Real.sqrt (q k) = 0
        rw [hk0, zero_div]
      · rfl
  have hrf := LinearMap.finrank_range_add_finrank_ker (f.domRestrict L)
  have hrg := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict L)
  rw [hker] at hrf
  omega

/-- **T6, Claim 3 (Rank bound on any subset `F`):**
`∑_{k ∈ F} h_k ≤ rank(L|_F)`. -/
theorem sum_leverageScore_subset_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    ∑ k ∈ F, leverageScore q hq L k ≤ (Module.finrank ℝ (L.map (restrictToF F)) : ℝ) := by
  set K := weightedSubspace q hq L
  set M := K.map (coordProj F)
  have hpt : ∀ k ∈ F,
      leverageScore q hq L k ≤
        inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
          (EuclideanSpace.single k (1 : ℝ)) := by
    intro k hk
    set e := EuclideanSpace.single k (1 : ℝ)
    set p : EuclideanSpace ℝ (Fin n) := K.starProjection e
    set r : EuclideanSpace ℝ (Fin n) := M.starProjection e
    have hpM : coordProj F p ∈ M :=
      Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem K e)
    have hcoreM := rounding_core M e r (coordProj F p)
      (Submodule.starProjection_apply_mem M e) (starProjection_perp M e) hpM
    have hcoreM_r := rounding_core M e r r
      (Submodule.starProjection_apply_mem M e) (starProjection_perp M e)
      (Submodule.starProjection_apply_mem M e)
    have hle1 : ‖p‖ ^ 2 ≤ ‖p‖ * ‖r‖ := by
      calc
        ‖p‖ ^ 2 = leverageScore q hq L k := (leverageScore_eq_norm_sq q hq L k).symm
        _ = inner ℝ p e := rfl
        _ = inner ℝ (coordProj F p) e := (inner_coordProj_single_of_mem hk p).symm
        _ = inner ℝ (coordProj F p) r := hcoreM.1
        _ ≤ ‖coordProj F p‖ * ‖r‖ := real_inner_le_norm (coordProj F p) r
        _ ≤ ‖p‖ * ‖r‖ := mul_le_mul_of_nonneg_right (norm_coordProj_le F p) (norm_nonneg r)
    have hpr : ‖p‖ ≤ ‖r‖ := by
      by_contra hlt
      push Not at hlt
      have hp0 : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg r) hlt
      have hmul : ‖p‖ * ‖r‖ < ‖p‖ * ‖p‖ := mul_lt_mul_of_pos_left hlt hp0
      nlinarith [hle1, hmul]
    rw [leverageScore_eq_norm_sq, hcoreM_r.2.2]
    nlinarith [norm_nonneg p, norm_nonneg r]
  have hnonneg : ∀ k : Fin n,
      0 ≤ inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
        (EuclideanSpace.single k (1 : ℝ)) := by
    intro k
    set e := EuclideanSpace.single k (1 : ℝ)
    set r : EuclideanSpace ℝ (Fin n) := M.starProjection e
    have hcore := rounding_core M e r r
      (Submodule.starProjection_apply_mem M e) (starProjection_perp M e)
      (Submodule.starProjection_apply_mem M e)
    rw [hcore.2.2]
    exact sq_nonneg _
  calc
    ∑ k ∈ F, leverageScore q hq L k
        ≤ ∑ k ∈ F, inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
            (EuclideanSpace.single k (1 : ℝ)) :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ k : Fin n, inner ℝ (M.starProjection (EuclideanSpace.single k (1 : ℝ)))
            (EuclideanSpace.single k (1 : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg hnonneg
    _ = (Module.finrank ℝ M : ℝ) := sum_inner_starProjection_single M
    _ = (Module.finrank ℝ (L.map (restrictToF F)) : ℝ) := by
          exact_mod_cast finrank_coordProj_weightedSubspace q hq L F

/-- **T6, Claim 3 (Corollary for ambient subspace `V ≥ L`):**
`∑_{k ∈ F} h_k ≤ rank(V|_F)`. -/
theorem sum_leverageScore_subset_le_of_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) (F : Finset (Fin n)) :
    ∑ k ∈ F, leverageScore q hq L k ≤ (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) := by
  refine (sum_leverageScore_subset_le q hq L F).trans ?_
  exact_mod_cast Submodule.finrank_mono (Submodule.map_mono hLV)

/-- **T6, Claim 4 (Coordinate rounding bound):**
For every `y ∈ L` and every coordinate `k : Fin n`,
`|y k| ≤ √(wNormSq q y) * √(q k * h_k)`. -/
theorem coord_rounding_bound (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L) (k : Fin n) :
    |y k| ≤ Real.sqrt (wNormSq q y) * Real.sqrt (q k * leverageScore q hq L k) := by
  set K := weightedSubspace q hq L
  set e := EuclideanSpace.single k (1 : ℝ)
  set p : EuclideanSpace ℝ (Fin n) := K.starProjection e
  set z : EuclideanSpace ℝ (Fin n) := weightEquiv q hq y
  have hz : z ∈ K := Submodule.mem_map_of_mem hy
  have hcore := rounding_core K e p z (Submodule.starProjection_apply_mem K e)
    (starProjection_perp K e) hz
  have hinner : inner ℝ z e = y k / Real.sqrt (q k) := by
    rw [inner_single_one]
    rfl
  have hsq_pos : 0 < Real.sqrt (q k) := Real.sqrt_pos.mpr (hq k)
  have habs : |y k| / Real.sqrt (q k) ≤ ‖z‖ * ‖p‖ := by
    have h1 := hcore.2.1
    rw [hinner, abs_div, abs_of_pos hsq_pos] at h1
    exact h1
  have hmul : |y k| ≤ ‖z‖ * (Real.sqrt (q k) * ‖p‖) := by
    have h1 := (div_le_iff₀ hsq_pos).mp habs
    linarith
  have hz_eq : ‖z‖ = Real.sqrt (wNormSq q y) := by
    rw [wNormSq_eq_norm_sq q hq y, Real.sqrt_sq (norm_nonneg z)]
  have hp_eq : Real.sqrt (q k) * ‖p‖ = Real.sqrt (q k * leverageScore q hq L k) := by
    rw [leverageScore_eq_norm_sq q hq L k, Real.sqrt_mul (hq k).le, Real.sqrt_sq (norm_nonneg p)]
  rw [hz_eq, hp_eq] at hmul
  exact hmul

/-- **T6, Claim 4 (Instantiation on `V ∩ v^⊥`):**
For `y, v ∈ V`, the projected residual `y' = y - τ* v ∈ V ∩ v^⊥` satisfies the coordinate rounding
bound with leverage scores of `L = V ⊓ wOrthogonal q v`. -/
theorem coord_rounding_bound_projOff (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v y : Fin n → ℝ} (hv : v ∈ V) (hy : y ∈ V) (k : Fin n) :
    |wProjOff q v y k| ≤
      Real.sqrt (wNormSq q (wProjOff q v y)) *
        Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q v) k) :=
  coord_rounding_bound q hq (V ⊓ wOrthogonal q v) (wProjOff_mem_inf hq V hv hy) k

end T6Complete

section ProductBoundAssembly

/-- `log (∏ i, (v i : ℝ)) = ∑ i, log (v i : ℝ)` for positive natural coordinates. -/
theorem log_prod_eq_sum_log {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) :
    Real.log (∏ i : Fin K, (v i : ℝ)) = ∑ i : Fin K, Real.log (v i : ℝ) :=
  Real.log_prod fun i _ => by exact_mod_cast (hv i).ne'

/-- Direct exponential bridge to `hprod`: if `∏ v_i < exp B`, then `log (∏ v_i) < B`. -/
theorem log_prod_lt_of_prod_lt_exp {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) (B : ℝ)
    (hprod : ∏ i : Fin K, (v i : ℝ) < Real.exp B) :
    Real.log (∏ i : Fin K, (v i : ℝ)) < B := by
  have hpos : 0 < ∏ i : Fin K, (v i : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast hv i
  exact (Real.log_lt_iff_lt_exp hpos).mpr hprod

/-- Coordinatewise bridge to `hprod`: if `v_i ≤ M_i` for all `i` and `∑ log M_i < B`, then
`log (∏ v_i) < B`. -/
theorem log_prod_lt_of_coord_le {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i)
    (M : Fin K → ℝ) (hM : ∀ i, (v i : ℝ) ≤ M i) (B : ℝ)
    (hsum : ∑ i : Fin K, Real.log (M i) < B) :
    Real.log (∏ i : Fin K, (v i : ℝ)) < B := by
  rw [log_prod_eq_sum_log v hv]
  have hle : ∑ i : Fin K, Real.log (v i : ℝ) ≤ ∑ i : Fin K, Real.log (M i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Real.log_le_log (by exact_mod_cast hv i) (hM i)
  exact lt_of_le_of_lt hle hsum

/-- Elementary unweighted AM-GM on any nonempty `Finset`:
`∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card` for `f ≥ 0`. -/
theorem prod_le_avg_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hw_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹) f
    hw_nonneg hw_sum hf
  have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i ^ (s.card : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
  have hpow := pow_le_pow_left₀ hprod_nonneg hamgm s.card
  have hlhs : (∏ i ∈ s, f i ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi), inv_mul_cancel₀ hcard_ne, Real.rpow_one]
  have hrhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- **T6 Leverage AM-GM (global):**
For `0 < n`, `∏ k, h_k ≤ (dim L / n)^n`. -/
theorem prod_leverageScore_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ∏ k : Fin n, leverageScore q hq L k ≤ ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hn⟩⟩
  have h := prod_le_avg_pow (Finset.univ : Finset (Fin n)) hs (leverageScore q hq L)
    (fun k _ => leverageScore_nonneg q hq L k)
  rw [sum_leverageScore q hq L, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **T6 Leverage AM-GM (subset / flag version):**
For any nonempty `F : Finset (Fin n)`,
`∏ k ∈ F, h_k ≤ (rank(L|_F) / |F|)^|F|`. -/
theorem prod_leverageScore_subset_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) (hF : F.Nonempty) :
    ∏ k ∈ F, leverageScore q hq L k ≤
      ((Module.finrank ℝ (L.map (restrictToF F)) : ℝ) / (F.card : ℝ)) ^ F.card := by
  have h := prod_le_avg_pow F hF (leverageScore q hq L)
    (fun k _ => leverageScore_nonneg q hq L k)
  have hsum := sum_leverageScore_subset_le q hq L F
  have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have havg_nonneg : 0 ≤ (∑ k ∈ F, leverageScore q hq L k) / (F.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => leverageScore_nonneg q hq L k) hcard_pos.le
  have havg_le : (∑ k ∈ F, leverageScore q hq L k) / (F.card : ℝ) ≤
      (Module.finrank ℝ (L.map (restrictToF F)) : ℝ) / (F.card : ℝ) :=
    div_le_div_of_nonneg_right hsum hcard_pos.le
  exact h.trans (pow_le_pow_left₀ havg_nonneg havg_le F.card)

/-- **Weighted leverage AM-GM:**
`∏ k, (q_k * h_k) ≤ (∏ k, q_k) * (dim L / n)^n`. -/
theorem prod_weighted_leverageScore_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) :
    ∏ k : Fin n, (q k * leverageScore q hq L k) ≤
      (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_leverageScore_le hn q hq L)
    (Finset.prod_nonneg fun k _ => (hq k).le)

/-- **T6 Coordinate Product Bound (squared form):**
For `0 < n` and `y ∈ L`,
`(∏ k, |y k|)² ≤ (wNormSq q y)^n * (∏ k, q_k) * (dim L / n)^n`. -/
theorem prod_abs_coord_sq_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L) :
    (∏ k : Fin n, |y k|) ^ 2 ≤
      (wNormSq q y) ^ n * (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
  have hcoord : ∀ k : Fin n, |y k| ^ 2 ≤ wNormSq q y * (q k * leverageScore q hq L k) := by
    intro k
    have h1 := coord_rounding_bound q hq L hy k
    have h2 := pow_le_pow_left₀ (abs_nonneg (y k)) h1 2
    rw [mul_pow, Real.sq_sqrt (wNormSq_nonneg hq y),
      Real.sq_sqrt (mul_nonneg (hq k).le (leverageScore_nonneg q hq L k))] at h2
    exact h2
  calc
    (∏ k : Fin n, |y k|) ^ 2 = ∏ k : Fin n, |y k| ^ 2 := by rw [← Finset.prod_pow]
    _ ≤ ∏ k : Fin n, (wNormSq q y * (q k * leverageScore q hq L k)) := by
          gcongr with k _
          exact hcoord k
    _ = (wNormSq q y) ^ n * ∏ k : Fin n, (q k * leverageScore q hq L k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (wNormSq q y) ^ n * ((∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n) :=
          mul_le_mul_of_nonneg_left (prod_weighted_leverageScore_le hn q hq L)
            (pow_nonneg (wNormSq_nonneg hq y) n)
    _ = (wNormSq q y) ^ n * (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n := by
          ring

/-- **T6 Coordinate Product Bound:**
For `0 < n` and `y ∈ L`,
`∏ k, |y k| ≤ √((wNormSq q y)^n * (∏ k, q_k) * (dim L / n)^n)`. -/
theorem prod_abs_coord_le {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L) :
    ∏ k : Fin n, |y k| ≤
      Real.sqrt ((wNormSq q y) ^ n * (∏ k : Fin n, q k) *
        ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n) := by
  have hnonneg : 0 ≤ ∏ k : Fin n, |y k| := Finset.prod_nonneg fun k _ => abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (prod_abs_coord_sq_le hn q hq L hy)

/-- **T6 Log-Product Bound:**
If `y ∈ L` has coordinate lower bounds `0 < c k ≤ |y k|` for all `k` (with `0 < n`, `y ≠ 0`,
and `0 < dim L`), then
`log (∏ k, c k) ≤ (n / 2) * log (wNormSq q y) + (1 / 2) * ∑ k, log (q k)
  + (n / 2) * log (dim L / n)`. -/
theorem log_prod_le_of_rounding {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) {y : Fin n → ℝ} (hy : y ∈ L)
    (c : Fin n → ℝ) (hc_pos : ∀ k, 0 < c k) (hc_le : ∀ k, c k ≤ |y k|) :
    Real.log (∏ k : Fin n, c k) ≤
      (n : ℝ) / 2 * Real.log (wNormSq q y) +
        (1 / 2 : ℝ) * ∑ k : Fin n, Real.log (q k) +
        (n : ℝ) / 2 * Real.log ((Module.finrank ℝ L : ℝ) / (n : ℝ)) := by
  have hprod_c_pos : 0 < ∏ k : Fin n, c k := Finset.prod_pos fun k _ => hc_pos k
  have hprod_le : ∏ k : Fin n, c k ≤ ∏ k : Fin n, |y k| := by
    gcongr with k _
    · intro k _
      exact (hc_pos k).le
    · exact hc_le k
  have hsq : (∏ k : Fin n, c k) ^ 2 ≤
      (wNormSq q y) ^ n * (∏ k : Fin n, q k) * ((Module.finrank ℝ L : ℝ) / (n : ℝ)) ^ n :=
    (pow_le_pow_left₀ hprod_c_pos.le hprod_le 2).trans (prod_abs_coord_sq_le hn q hq L hy)
  have hsq_pos : 0 < (∏ k : Fin n, c k) ^ 2 := pow_pos hprod_c_pos 2
  have hq_prod_pos : 0 < ∏ k : Fin n, q k := Finset.prod_pos fun k _ => hq k
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 := hc_le ⟨0, hn⟩
    rw [hy0, Pi.zero_apply, abs_zero] at h0
    linarith [hc_pos ⟨0, hn⟩]
  have hw_pos : 0 < wNormSq q y :=
    lt_of_le_of_ne (wNormSq_nonneg hq y) (fun h => hy_ne ((wNormSq_eq_zero_iff hq).mp h.symm))
  have hdim_pos : 0 < Module.finrank ℝ L := by
    have : Nontrivial L := ⟨⟨⟨y, hy⟩, 0, fun h => hy_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hratio_pos : 0 < (Module.finrank ℝ L : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr hdim_pos) (Nat.cast_pos.mpr hn)
  have hlog := Real.log_le_log hsq_pos hsq
  rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hw_pos n) hq_prod_pos).ne'
      (pow_pos hratio_pos n).ne',
    Real.log_mul (pow_pos hw_pos n).ne' hq_prod_pos.ne',
    Real.log_pow, Real.log_pow,
    Real.log_prod fun k _ => (hq k).ne'] at hlog
  push_cast at hlog
  linarith

end ProductBoundAssembly

end LonelyRunner
