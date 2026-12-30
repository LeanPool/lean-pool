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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.OneBit
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Correlation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Tensorization of the one-bit inequality

Functions on the cube `ι → Bool` are given by their Fourier coefficients `F̂(S)`, polynomials in
some indeterminates. Revealing the coordinates in the order of `Fintype.equivFin ι`, with the
prefix sets `Dₖ` of the first `k` coordinates (`SoS.MIS.prefixSet`):

* the conditional expectation given the coordinates in `D` is
  `F_D(x) = ∑_{S ⊆ D} F̂(S) χ_S(x)` (`SoS.MIS.condExp`), with `F_∅ = F̂(∅)` and `F_univ = F`;
* the martingale difference at the `i`-th coordinate `eᵢ` is
  `δᵢ(x) = ∑_{S ⊆ Dᵢ} F̂(S ∪ {eᵢ}) χ_S(x)` (`SoS.MIS.martDiff`), a function of the earlier
  coordinates, with `F_{D_{i+1}}(x) = F_{Dᵢ}(x) + (-1)^{x_{eᵢ}} δᵢ(x)`;
* both commute with renaming the indeterminates (`SoS.MIS.condExp_rename`,
  `SoS.MIS.martDiff_rename`).

**Tensorization** (`SoS.Derives.tensorize`): if the one-bit inequality holds for `P` in degree
`k`, with at most eight hypotheses in each term of the proof, and size `Z₁`, and the values of all
`F_D` and
`G_D` are proved to lie in `[a, a + L]` (from some system `A`, in their own degree, with at most
one hypothesis in each term of the proof, and size their `‖·‖₁`), then for `q`-correlated `x, y`
`E P(F(x), G(y)) ≤ P(F̂(∅), G_hat(∅)) + C ∑ᵢ E[δᵢ^F(x)⁴ + δᵢ^G(x)⁴]`, in degree `k`, with at most
eight hypotheses in each term of the proof, and size `n Z₁`.

**Proof.** Telescoping over the coordinates: resampling the pair `(x_{eᵢ}, y_{eᵢ})`
(`SoS.Cube.sum_corrWeight_resample`), the `i`-th increment is the average over `x, y` of the
one-bit inequality at the endpoints `F_{Dᵢ}(x) ± δᵢ^F(x)` and `G_{Dᵢ}(y) ± δᵢ^G(y)`, values of
`F_{D_{i+1}}` and `G_{D_{i+1}}` (`SoS.Derives.apply`).
-/

@[expose] public section

namespace SoS

namespace MIS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*}

/-- The set of the first `k` coordinates in the order of `Fintype.equivFin ι`. -/
noncomputable def prefixSet (k : ℕ) : Finset ι :=
  univ.filter fun j ↦ (Fintype.equivFin ι j : ℕ) < k

/-- The conditional expectation `F_D(x) = ∑_{S ⊆ D} F̂(S) χ_S(x)` of the function with Fourier
coefficients `F̂`, given the coordinates in `D`. -/
noncomputable def condExp (F : Finset ι → MvPolynomial σ ℝ) (D : Finset ι) (x : ι → Bool) :
    MvPolynomial σ ℝ :=
  ∑ S ∈ D.powerset, C (Cube.chi S x) * F S

/-- The martingale difference `δᵢ(x) = ∑_{S ⊆ Dᵢ} F̂(S ∪ {eᵢ}) χ_S(x)` at the `i`-th coordinate
`eᵢ` of `Fintype.equivFin ι`. -/
noncomputable def martDiff (F : Finset ι → MvPolynomial σ ℝ) (i : Fin (Fintype.card ι))
    (x : ι → Bool) : MvPolynomial σ ℝ :=
  ∑ S ∈ (prefixSet (ι := ι) i).powerset,
    C (Cube.chi S x) * F (insert ((Fintype.equivFin ι).symm i) S)

omit [Fintype ι] [DecidableEq ι] in
theorem condExp_empty (F : Finset ι → MvPolynomial σ ℝ) (x : ι → Bool) :
    condExp F ∅ x = F ∅ := by
  simp [condExp, Cube.chi_empty]

omit [Fintype ι] [DecidableEq ι] in
theorem condExp_rename {τ : Type*} (e : σ → τ) (F : Finset ι → MvPolynomial σ ℝ)
    (D : Finset ι) (x : ι → Bool) :
    condExp (fun S ↦ rename e (F S)) D x = rename e (condExp F D x) := by
  simp [condExp, map_sum, map_mul]

theorem martDiff_rename {τ : Type*} (e : σ → τ) (F : Finset ι → MvPolynomial σ ℝ)
    (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    martDiff (fun S ↦ rename e (F S)) i x = rename e (martDiff F i x) := by
  simp [martDiff, map_sum, map_mul]

omit [DecidableEq ι] in
theorem mem_prefixSet {k : ℕ} {j : ι} :
    j ∈ prefixSet (ι := ι) k ↔ (Fintype.equivFin ι j : ℕ) < k := by
  simp [prefixSet]

omit [DecidableEq ι] in
/-- The `i`-th coordinate `eᵢ` is not among the first `i`. -/
theorem notMem_prefixSet (i : Fin (Fintype.card ι)) :
    (Fintype.equivFin ι).symm i ∉ prefixSet (ι := ι) i := by
  simp [prefixSet]

/-! ### The prefix sets -/

omit [DecidableEq ι] in
private theorem prefixSet_zero : prefixSet (ι := ι) 0 = ∅ := by
  simp [prefixSet]

omit [DecidableEq ι] in
private theorem prefixSet_card : prefixSet (ι := ι) (Fintype.card ι) = univ := by
  simp [prefixSet]

private theorem prefixSet_succ (i : Fin (Fintype.card ι)) :
    prefixSet (ι := ι) ((i : ℕ) + 1) = insert ((Fintype.equivFin ι).symm i) (prefixSet i) := by
  ext j
  simp only [prefixSet, mem_filter, mem_univ, true_and, mem_insert, Equiv.eq_symm_apply]
  rw [Fin.ext_iff]
  omega

/-! ### Revealing one coordinate -/

omit [Fintype ι] in
private theorem chi_update_of_notMem {S : Finset ι} {j : ι} (hj : j ∉ S) (x : ι → Bool) (b : Bool) :
    Cube.chi S (Function.update x j b) = Cube.chi S x :=
  prod_congr rfl fun _ hk ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hj)]

omit [Fintype ι] in
private theorem chi_insert_update {S : Finset ι} {j : ι} (hj : j ∉ S) (x : ι → Bool) (b : Bool) :
    Cube.chi (insert j S) (Function.update x j b) = Cube.sgn b * Cube.chi S x := by
  have h := chi_update_of_notMem hj x b
  unfold Cube.chi at h ⊢
  rw [prod_insert hj, Function.update_self, h]

/-- Revealing the `i`-th coordinate: `F_{D_{i+1}}(x^{eᵢ ↦ b}) = F_{Dᵢ}(x) + (-1)^b δᵢ(x)`. -/
private theorem condExp_succ_update (F : Finset ι → MvPolynomial σ ℝ) (i : Fin (Fintype.card ι))
    (x : ι → Bool) (b : Bool) :
    condExp F (prefixSet ((i : ℕ) + 1)) (Function.update x ((Fintype.equivFin ι).symm i) b) =
      condExp F (prefixSet i) x + C (Cube.sgn b) * martDiff F i x := by
  have hi := notMem_prefixSet i
  unfold condExp martDiff
  rw [prefixSet_succ, sum_powerset_insert hi, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS ↦ ?_
    rw [chi_update_of_notMem fun h ↦ hi (mem_powerset.1 hS h)]
  · refine sum_congr rfl fun S hS ↦ ?_
    rw [chi_insert_update (fun h ↦ hi (mem_powerset.1 hS h)), C_mul, mul_assoc]

/-! ### Correlated weights -/

/-- The correlated average of a sum of a function of `x` and a function of `y`. -/
private theorem sum_sum_C_corrWeight_mul (q Cst : ℝ) (u v : (ι → Bool) → MvPolynomial σ ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) * (C Cst * (u x + v y)) =
      C (Cst / 2 ^ Fintype.card ι) * ∑ x : ι → Bool, (u x + v x) := by
  have hr : ∀ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) =
      (C ((2 : ℝ) ^ Fintype.card ι)⁻¹ : MvPolynomial σ ℝ) := fun x ↦ by
    rw [← map_sum, Cube.sum_corrWeight_right]
  have hl : ∀ y : ι → Bool, ∑ x : ι → Bool, C (Cube.corrWeight q x y) =
      (C ((2 : ℝ) ^ Fintype.card ι)⁻¹ : MvPolynomial σ ℝ) := fun y ↦ by
    rw [← map_sum, Cube.sum_corrWeight_left]
  calc ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) * (C Cst * (u x + v y))
      = ∑ x : ι → Bool, (∑ y : ι → Bool, C (Cube.corrWeight q x y)) * (C Cst * u x) +
          ∑ y : ι → Bool, (∑ x : ι → Bool, C (Cube.corrWeight q x y)) * (C Cst * v y) := by
        simp_rw [sum_mul]
        rw [sum_comm (f := fun y x ↦ C (Cube.corrWeight q x y) * (C Cst * v y)),
          ← sum_add_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ ↦ by ring
    _ = C (Cst / 2 ^ Fintype.card ι) * ∑ x : ι → Bool, (u x + v x) := by
        simp_rw [hr, hl, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [div_eq_mul_inv, C_mul]
        ring

/-! ### The one-bit inequality at a pair of points -/

/-- The endpoints of the `i`-th one-bit inequality at `x, y`: the values of `F_{D_{i+1}}` and
`G_{D_{i+1}}` at `x` and `y` with the `i`-th coordinate set to `false` and to `true`. -/
private noncomputable def endpoints (F G : Finset ι → MvPolynomial σ ℝ) (i : Fin (Fintype.card ι))
    (x y : ι → Bool) : Fin 4 → MvPolynomial σ ℝ :=
  ![condExp F (prefixSet ((i : ℕ) + 1)) (Function.update x ((Fintype.equivFin ι).symm i) false),
    condExp F (prefixSet ((i : ℕ) + 1)) (Function.update x ((Fintype.equivFin ι).symm i) true),
    condExp G (prefixSet ((i : ℕ) + 1)) (Function.update y ((Fintype.equivFin ι).symm i) false),
    condExp G (prefixSet ((i : ℕ) + 1)) (Function.update y ((Fintype.equivFin ι).symm i) true)]

omit [Fintype ι] [DecidableEq ι] in
private theorem aeval_oneBitTarget_eq (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q Cst : ℝ)
    (φ : Fin 4 → MvPolynomial σ ℝ) :
    aeval φ (oneBitTarget N c a L q Cst) =
      tensor N N c a L (C (1 / 2) * (φ 0 + φ 1)) (C (1 / 2) * (φ 2 + φ 3)) +
        C Cst * ((C (1 / 2) * (φ 0 - φ 1)) ^ 4 + (C (1 / 2) * (φ 2 - φ 3)) ^ 4) -
        ∑ s : Bool, ∑ s' : Bool, C ((1 + q * Cube.sgn s * Cube.sgn s') / 4) *
          tensor N N c a L (φ (if s then 1 else 0)) (φ (if s' then 3 else 2)) := by
  simp only [oneBitTarget, map_add, map_sub, map_mul, map_pow, map_sum, map_tensor, aeval_C,
    aeval_X, algebraMap_eq]

omit [Fintype ι] [DecidableEq ι] in
private theorem half_add (u d : MvPolynomial σ ℝ) :
    C (1 / 2) * (u + C (Cube.sgn false) * d + (u + C (Cube.sgn true) * d)) = u := by
  simp only [Cube.sgn, Bool.false_eq_true, ite_false, ite_true, map_one, map_neg]
  linear_combination u * C_half_mul_two

omit [Fintype ι] [DecidableEq ι] in
private theorem half_sub (u d : MvPolynomial σ ℝ) :
    C (1 / 2) * (u + C (Cube.sgn false) * d - (u + C (Cube.sgn true) * d)) = d := by
  simp only [Cube.sgn, Bool.false_eq_true, ite_false, ite_true, map_one, map_neg]
  linear_combination d * C_half_mul_two

private theorem aeval_endpoints (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q Cst : ℝ)
    (F G : Finset ι → MvPolynomial σ ℝ) (i : Fin (Fintype.card ι)) (x y : ι → Bool) :
    aeval (endpoints F G i x y) (oneBitTarget N c a L q Cst) =
      tensor N N c a L (condExp F (prefixSet i) x) (condExp G (prefixSet i) y) +
        C Cst * (martDiff F i x ^ 4 + martDiff G i y ^ 4) -
        ∑ s : Bool, ∑ s' : Bool, C ((1 + q * Cube.sgn s * Cube.sgn s') / 4) *
          tensor N N c a L
            (condExp F (prefixSet ((i : ℕ) + 1))
              (Function.update x ((Fintype.equivFin ι).symm i) s))
            (condExp G (prefixSet ((i : ℕ) + 1))
              (Function.update y ((Fintype.equivFin ι).symm i) s')) := by
  -- Explicit rewriting throughout: closing the sums over `s, s'` by `rfl` (as `congr` would) makes
  -- the kernel compare `endpoints F G i x y (if s then 1 else 0)` with `condExp …` for a variable
  -- `s`, which fails only after unfolding `condExp`, and replaying the proof takes minutes.
  have e (k : Fin 4) : endpoints F G i x y k = ![
      condExp F (prefixSet ((i : ℕ) + 1)) (Function.update x ((Fintype.equivFin ι).symm i) false),
      condExp F (prefixSet ((i : ℕ) + 1)) (Function.update x ((Fintype.equivFin ι).symm i) true),
      condExp G (prefixSet ((i : ℕ) + 1)) (Function.update y ((Fintype.equivFin ι).symm i) false),
      condExp G (prefixSet ((i : ℕ) + 1)) (Function.update y ((Fintype.equivFin ι).symm i) true)]
        k := by
    rw [endpoints]
  rw [aeval_oneBitTarget_eq]
  simp only [e, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, condExp_succ_update, half_add, half_sub]

/-- The one-bit inequality at the endpoints `endpoints F G i x y`. -/
private theorem derives_oneBit {A : System σ} {N k : ℕ} {c : ℕ → ℕ → ℝ} {a L q Cst Z₁ : ℝ}
    (h1 : Derives (endpointBox a (a + L)) k 8 Z₁ (oneBitTarget N c a L q Cst))
    {F G : Finset ι → MvPolynomial σ ℝ}
    (hFd : ∀ D x, (condExp F D x).totalDegree ≤ 1)
    (hFn : ∀ D x, coeffNorm1 (condExp F D x) ≤ 1)
    (hFa : ∀ D x, Derives A (condExp F D x - C a).totalDegree 1
      (coeffNorm1 (condExp F D x - C a)) (condExp F D x - C a))
    (hFb : ∀ D x, Derives A (C (a + L) - condExp F D x).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp F D x)) (C (a + L) - condExp F D x))
    (hGd : ∀ D y, (condExp G D y).totalDegree ≤ 1)
    (hGn : ∀ D y, coeffNorm1 (condExp G D y) ≤ 1)
    (hGa : ∀ D y, Derives A (condExp G D y - C a).totalDegree 1
      (coeffNorm1 (condExp G D y - C a)) (condExp G D y - C a))
    (hGb : ∀ D y, Derives A (C (a + L) - condExp G D y).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp G D y)) (C (a + L) - condExp G D y))
    (i : Fin (Fintype.card ι)) (x y : ι → Bool) :
    Derives A k 8 Z₁ (aeval (endpoints F G i x y) (oneBitTarget N c a L q Cst)) := by
  set φ := endpoints F G i x y
  have hd : ∀ j, (φ j).totalDegree ≤ 1 := by
    intro j
    fin_cases j
    exacts [hFd _ _, hFd _ _, hGd _ _, hGd _ _]
  have hn : ∀ j, coeffNorm1 (φ j) ≤ 1 := by
    intro j
    fin_cases j
    exacts [hFn _ _, hFn _ _, hGn _ _, hGn _ _]
  have ha : ∀ j, Derives A (φ j - C a).totalDegree 1 (coeffNorm1 (φ j - C a)) (φ j - C a) := by
    intro j
    fin_cases j
    exacts [hFa _ _, hFa _ _, hGa _ _, hGa _ _]
  have hb : ∀ j, Derives A (C (a + L) - φ j).totalDegree 1 (coeffNorm1 (C (a + L) - φ j))
      (C (a + L) - φ j) := by
    intro j
    fin_cases j
    exacts [hFb _ _, hFb _ _, hGb _ _, hGb _ _]
  have h := h1.apply (A := A) (d := 0) (q' := 1) φ hd le_rfl hn le_rfl ?_ ?_
  · simpa only [mul_one, mul_zero, add_zero, one_pow, one_mul] using h
  · intro b hb'
    simp only [endpointBox, System.ineq_ineqs, Set.mem_union, Set.mem_range] at hb'
    rcases hb' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa only [map_sub, aeval_X, aeval_C, algebraMap_eq, add_zero, one_mul] using ha j
    · simpa only [map_sub, aeval_X, aeval_C, algebraMap_eq, add_zero, one_mul] using hb j
  · simp [endpointBox]

/-! ### One coordinate at a time -/

/-- The correlated average `E P(F_{Dₘ}(x), G_{Dₘ}(y))` after revealing `m` coordinates. -/
private noncomputable def avg (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q : ℝ)
    (F G : Finset ι → MvPolynomial σ ℝ)
    (m : ℕ) : MvPolynomial σ ℝ :=
  ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) *
    tensor N N c a L (condExp F (prefixSet m) x) (condExp G (prefixSet m) y)

private theorem avg_zero (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q : ℝ) (F G : Finset ι → MvPolynomial σ ℝ) :
    avg N c a L q F G 0 = tensor N N c a L (F ∅) (G ∅) := by
  simp only [avg, prefixSet_zero, condExp_empty]
  simp_rw [← sum_mul, ← map_sum, Cube.sum_sum_corrWeight, map_one, one_mul]

private theorem avg_card (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q : ℝ) (F G : Finset ι → MvPolynomial σ ℝ) :
    avg N c a L q F G (Fintype.card ι) = ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (Cube.corrWeight q x y) * tensor N N c a L (condExp F univ x) (condExp G univ y) := by
  simp only [avg, prefixSet_card]

/-- Resampling the `i`-th coordinate pair in the correlated average after `i + 1` steps. -/
private theorem avg_succ (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q : ℝ) (F G : Finset ι → MvPolynomial σ ℝ)
    (i : Fin (Fintype.card ι)) :
    avg N c a L q F G ((i : ℕ) + 1) = ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (Cube.corrWeight q x y) * ∑ s : Bool, ∑ s' : Bool,
        C ((1 + q * Cube.sgn s * Cube.sgn s') / 4) *
          tensor N N c a L
            (condExp F (prefixSet ((i : ℕ) + 1))
              (Function.update x ((Fintype.equivFin ι).symm i) s))
            (condExp G (prefixSet ((i : ℕ) + 1))
              (Function.update y ((Fintype.equivFin ι).symm i) s')) := by
  have h := Cube.sum_corrWeight_resample (R := MvPolynomial σ ℝ) q ((Fintype.equivFin ι).symm i)
    fun x y ↦ tensor N N c a L (condExp F (prefixSet ((i : ℕ) + 1)) x)
      (condExp G (prefixSet ((i : ℕ) + 1)) y)
  rw [avg]
  simpa only [algebraMap_eq] using h

/-- The `i`-th increment of the telescoping sum:
`E P(F_{D_{i+1}}, G_{D_{i+1}}) ≤ E P(F_{Dᵢ}, G_{Dᵢ}) + Cst 2⁻ⁿ ∑ₓ (δᵢ^F(x)⁴ + δᵢ^G(x)⁴)`. -/
private theorem derives_step {A : System σ} {N k : ℕ} {c : ℕ → ℕ → ℝ} {a L q Cst Z₁ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : Derives (endpointBox a (a + L)) k 8 Z₁ (oneBitTarget N c a L q Cst))
    {F G : Finset ι → MvPolynomial σ ℝ}
    (hFd : ∀ D x, (condExp F D x).totalDegree ≤ 1)
    (hFn : ∀ D x, coeffNorm1 (condExp F D x) ≤ 1)
    (hFa : ∀ D x, Derives A (condExp F D x - C a).totalDegree 1
      (coeffNorm1 (condExp F D x - C a)) (condExp F D x - C a))
    (hFb : ∀ D x, Derives A (C (a + L) - condExp F D x).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp F D x)) (C (a + L) - condExp F D x))
    (hGd : ∀ D y, (condExp G D y).totalDegree ≤ 1)
    (hGn : ∀ D y, coeffNorm1 (condExp G D y) ≤ 1)
    (hGa : ∀ D y, Derives A (condExp G D y - C a).totalDegree 1
      (coeffNorm1 (condExp G D y - C a)) (condExp G D y - C a))
    (hGb : ∀ D y, Derives A (C (a + L) - condExp G D y).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp G D y)) (C (a + L) - condExp G D y))
    (i : Fin (Fintype.card ι)) :
    Derives A k 8 Z₁
      (avg N c a L q F G i +
        C (Cst / 2 ^ Fintype.card ι) * ∑ x : ι → Bool, (martDiff F i x ^ 4 + martDiff G i x ^ 4) -
        avg N c a L q F G ((i : ℕ) + 1)) := by
  have h := Derives.sum univ fun x _ ↦ Derives.sum univ fun y _ ↦
    (derives_oneBit h1 hFd hFn hFa hFb hGd hGn hGa hGb i x y).C_mul
      (Cube.corrWeight_nonneg (abs_le.2 ⟨by linarith, hq1⟩) x y)
  refine (h.mono_size ?_).congr ?_
  · simp_rw [← sum_mul, Cube.sum_sum_corrWeight, one_mul, le_refl]
  · rw [avg_succ, ← sum_sum_C_corrWeight_mul q Cst (fun x ↦ martDiff F i x ^ 4)
      (fun y ↦ martDiff G i y ^ 4), avg, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [aeval_endpoints]
    ring

end MIS

namespace Derives

open MvPolynomial MIS Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*}

/-- **Tensorization** of the one-bit inequality over the coordinates of the cube. -/
theorem tensorize {A : System σ} {N k : ℕ} {c : ℕ → ℕ → ℝ} {a L q Cst Z₁ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : Derives (endpointBox a (a + L)) k 8 Z₁ (oneBitTarget N c a L q Cst))
    {F G : Finset ι → MvPolynomial σ ℝ}
    (hFd : ∀ D x, (condExp F D x).totalDegree ≤ 1)
    (hFn : ∀ D x, coeffNorm1 (condExp F D x) ≤ 1)
    (hFa : ∀ D x, Derives A (condExp F D x - C a).totalDegree 1
      (coeffNorm1 (condExp F D x - C a)) (condExp F D x - C a))
    (hFb : ∀ D x, Derives A (C (a + L) - condExp F D x).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp F D x)) (C (a + L) - condExp F D x))
    (hGd : ∀ D y, (condExp G D y).totalDegree ≤ 1)
    (hGn : ∀ D y, coeffNorm1 (condExp G D y) ≤ 1)
    (hGa : ∀ D y, Derives A (condExp G D y - C a).totalDegree 1
      (coeffNorm1 (condExp G D y - C a)) (condExp G D y - C a))
    (hGb : ∀ D y, Derives A (C (a + L) - condExp G D y).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp G D y)) (C (a + L) - condExp G D y)) :
    Derives A k 8 (Fintype.card ι * Z₁)
      (tensor N N c a L (F ∅) (G ∅) +
        C (Cst / 2 ^ Fintype.card ι) *
          ∑ i, ∑ x : ι → Bool, (martDiff F i x ^ 4 + martDiff G i x ^ 4) -
        ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) *
          tensor N N c a L (condExp F univ x) (condExp G univ y)) := by
  have h := Derives.sum univ fun i _ ↦
    derives_step hq0 hq1 h1 hFd hFn hFa hFb hGd hGn hGa hGb (Cst := Cst) i
  refine (h.mono_size (by simp)).congr ?_
  have htel : ∑ i : Fin (Fintype.card ι),
      (avg N c a L q F G i - avg N c a L q F G ((i : ℕ) + 1)) =
        avg N c a L q F G 0 -
          avg N c a L q F G (Fintype.card ι) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ avg N c a L q F G m -
      avg N c a L q F G (m + 1)), sum_range_sub']
  rw [← avg_zero, ← avg_card,
    show ∀ u v w : MvPolynomial σ ℝ, u + v - w = (u - w) + v from fun _ _ _ ↦ by ring, ← htel,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

end Derives

end SoS
