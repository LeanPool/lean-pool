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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.SmallSetExpansion

/-!
# The KKL theorem, outside a set of coordinates

For a function `f` with values `±1` on the hypercube `ι → Bool`, `n = |ι|`, given by its truth
table (the equalities `f(x)² = 1`, `SoS.cubeSystem`), with Fourier coefficients `f̂(S)`,
influences `Inf_i[f]`, and total influence `I[f]` (`SoS.Cube.coeff`, `SoS.Cube.inf`,
`SoS.Cube.totalInf`), a set `J` of coordinates, and one more indeterminate `τ`:

* **KKL outside `J`** (`SoS.Derives.kkl`): for reals `ε > 0`, `λ ≥ 0`, and `κ` with
  `[S ⊄ J] ≤ λ |S \ J| ρ^{|S|-1} + κ |S|` for every `S ⊆ ι`, where `ρ = 1/√3`,
  `{f(x)² = 1}ₓ ∪ {Inf_i[f] ≤ τ}_{i ∉ J} ⊢
    ∑_{S ⊄ J} f̂(S)² ≤ λ (3ε/4 + τ/(4ε³)) ∑_{i ∉ J} Inf_i[f] + κ I[f]`,
  in degree `4`, with at most one hypothesis in each term of the proof, and size
  `23 (λ + |κ|) n (1 + ε)⁴ 16^n / ε³`. The variables are `f(x) = X (some x)` and `τ = X none`.
  The left side is the weight of `f` outside `J`, `E[(f - E[f | x_J])²]`.

At `J = ∅` it is the **KKL theorem**, `Var[f] ≤ (λ (3ε/4 + τ/(4ε³)) + κ) I[f]` with the condition
`λ k ρ^{k-1} + κ k ≥ 1` for `1 ≤ k ≤ n`. Choices of `λ` and `κ` (the scalar conditions are
elementary, and not formalized):
* `λ = c 3^{(K-1)/2}/K` and `κ = 1/K`, for any real `K > 0` and `c = 2/(e ln 3)`, since
  `t ≤ c 3^{t/2}` for every real `t`:
  `Var[f] ≤ ((c 3^{(K-1)/2}/K)(3ε/4 + τ/(4ε³)) + 1/K) I[f]`.
* For an actual function with all influences at most `τ ≤ 3^{-12}`: `ε = τ^{1/4}`,
  `K = log₉(9/τ)`, `a = (ln 3)/2`, `λ = 3^{(K-1)/2}/(a K²)`, and `κ = (a K - 1)/(a K²)` give
  `I[f] ≥ log₉(9/τ) Var[f]`.

For every `J`, `λ = 3^{(K-1)/2}` and `κ = 1/(K + 1)`, for an integer `K ≥ 1`, give **Friedgut's
junta theorem**: `∑_{S ⊄ J} f̂(S)² ≤ 3^{(K-1)/2} (3ε/4 + τ/(4ε³)) ∑_{i ∉ J} Inf_i[f] + I[f]/(K + 1)`
(sets of size at most `K` are covered by `λ`, larger ones by `κ`). For an actual function, with
`J` the coordinates of influence more than `τ`, so `|J| ≤ I[f]/τ`, and `ε = τ^{1/4}`, the weight
outside `J` is at most `3^{(K-1)/2} τ^{1/4} I[f] + I[f]/(K + 1)`; with `K ≥ 2 I[f]/δ` and
`τ = (δ/(2 · 3^{(K-1)/2} I[f]))⁴` it is at most `δ`, so `f` agrees with the sign of
`E[f | x_J]`, a junta on `2^{O(I[f]/δ)}` coordinates, except at a `δ` fraction of the points.

**Proof**, with `ρ = 1/√3`:
* small-set expansion for the derivatives `D_i f` (`SoS.Derives.small_set_expansion`, substituting
  the values of `D_i f`, which satisfy `(D_i f)³ = D_i f` modulo `f² = 1` in degree `3`):
  `∑_{S ∋ i} ρ^{|S|-1} f̂(S)² ≤ Inf_i[f] (3ε/4 + Inf_i[f]/(4ε³))`, and
  `Inf_i[f]² ≤ τ Inf_i[f]` (the hypothesis times the sum of squares `Inf_i[f]`);
* summing over `i ∉ J`: `∑_S |S \ J| ρ^{|S|-1} f̂(S)² ≤ (3ε/4 + τ/(4ε³)) ∑_{i ∉ J} Inf_i[f]`;
* coefficientwise, `λ ∑_S |S \ J| ρ^{|S|-1} f̂(S)² + κ I[f] - ∑_{S ⊄ J} f̂(S)²` is
  `∑_S (λ |S \ J| ρ^{|S|-1} + κ |S| - [S ⊄ J]) f̂(S)²`, a sum of squares.

## References

* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*][Fri98]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODo14]
-/
@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Derives

omit [Fintype ι] [DecidableEq ι] in
/-- For `D = (a - b)/2`, `a² = b² = 1` gives `D³ = D`:
`D³ - D = ((a - 3b)(a² - 1) + (3a - b)(b² - 1))/8`, in degree `deg (D³ - D) = 3` and size
`4 ‖D³ - D‖₁`. -/
private theorem cube_sub_self {σ : Type*} {A : System σ} {a b : σ} (hab : a ≠ b)
    (ha : (X a ^ 2 - 1) ∈ A.eq) (hb : (X b ^ 2 - 1) ∈ A.eq) {D : MvPolynomial σ ℝ}
    (hDdef : D = C (1 / 2) * (X a - X b)) :
    DerivesEq A (D ^ 3 - D).totalDegree (4 * coeffNorm1 (D ^ 3 - D)) (D ^ 3 - D) := by
  classical
  have hD : D.IsHomogeneous 1 := by
    rw [hDdef]
    exact ((isHomogeneous_X ℝ a).sub (isHomogeneous_X ℝ b)).C_mul _
  have hD3 : (D ^ 3).IsHomogeneous 3 := by simpa using hD.pow 3
  have hcD : D.coeff (Finsupp.single a 1) = 1 / 2 := by
    simp [hDdef, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, hab]
  have hc : (D ^ 3 - D).coeff (Finsupp.single a 1) = -(1 / 2) := by
    rw [← lcoeff_apply, map_sub, lcoeff_apply, lcoeff_apply, hD3.coeff_eq_zero (by simp), hcD,
      zero_sub]
  have hn : 1 / 2 ≤ coeffNorm1 (D ^ 3 - D) := by
    have := abs_coeff_le_coeffNorm1 (D ^ 3 - D) (Finsupp.single a 1)
    rwa [hc, abs_neg, abs_of_pos (by norm_num)] at this
  have hdeg : 3 ≤ (D ^ 3 - D).totalDegree := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 := homogeneousComponent_eq_zero (n := 3) (D ^ 3 - D) hlt
    rw [map_sub, homogeneousComponent_eq_self hD3, homogeneousComponent_of_mem hD] at h0
    have hD0 : D ≠ 0 := fun h ↦ by simp [h] at hcD
    exact pow_ne_zero 3 hD0 (by simpa using h0)
  have hsq : ∀ c : σ, (X c ^ 2 - 1 : MvPolynomial σ ℝ).totalDegree ≤ 2 ∧
      coeffNorm1 (X c ^ 2 - 1 : MvPolynomial σ ℝ) ≤ 2 := fun c ↦
    ⟨(totalDegree_sub_le_of_le (totalDegree_X_pow c 2).le (totalDegree_one (R := ℝ)).le).trans
      (by norm_num), (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow c 2).le coeffNorm1_one.le).trans_eq
      one_add_one_eq_two⟩
  have hlin : ∀ (α β : ℝ) (c d : σ),
      (C (1 / 8) * (C α * X c - C β * X d) : MvPolynomial σ ℝ).totalDegree ≤ 1 ∧
      coeffNorm1 (C (1 / 8) * (C α * X c - C β * X d) : MvPolynomial σ ℝ) ≤
        (|α| + |β|) / 8 := fun α β c d ↦ by
    constructor
    · exact (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le_of_le
        ((totalDegree_C_mul_le _ _).trans (totalDegree_X c).le)
        ((totalDegree_C_mul_le _ _).trans (totalDegree_X d).le)).trans_eq (max_self 1))
    · rw [coeffNorm1_C_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := coeffNorm1_sub_le (C α * X c : MvPolynomial σ ℝ) (C β * X d)
      rw [coeffNorm1_C_mul, coeffNorm1_C_mul, coeffNorm1_X, coeffNorm1_X] at this
      linarith
  have h₁ := ((DerivesEq.of_mem ha (hsq a).1).mul_left
    (C (1 / 8) * (C 1 * X a - C 3 * X b))).mono (k' := 3) (by have := (hlin 1 3 a b).1; omega)
    (mul_le_mul (hlin 1 3 a b).2 (hsq a).2 (coeffNorm1_nonneg _) (by positivity))
  have h₂ := ((DerivesEq.of_mem hb (hsq b).1).mul_left
    (C (1 / 8) * (C 3 * X a - C 1 * X b))).mono (k' := 3) (by have := (hlin 3 1 a b).1; omega)
    (mul_le_mul (hlin 3 1 a b).2 (hsq b).2 (coeffNorm1_nonneg _) (by positivity))
  refine ((h₁.add h₂).mono hdeg (by norm_num; linarith)).congr ?_
  have hh : (4 : MvPolynomial σ ℝ) * C (1 / 2) ^ 3 = C (1 / 2) := by
    rw [← map_pow, ← map_ofNat C 4, ← map_mul]
    norm_num
  have h8 : (C (1 / 8) : MvPolynomial σ ℝ) = C (1 / 2) ^ 3 := by
    rw [← map_pow]
    norm_num
  rw [hDdef, h8, map_ofNat, map_one]
  linear_combination (X b - X a) * hh

/-- KKL outside `J` without the indeterminate `τ`: `{f(x)² = 1}ₓ ⊢ ∑_{S ⊄ J} f̂(S)² ≤
(λ 3ε/4) ∑_{i ∉ J} Inf_i[f] + (λ/(4ε³)) ∑_{i ∉ J} Inf_i[f]² + κ I[f]`. -/
private theorem kkl_aux (J : Finset ι) {ε lam mu : ℝ} (hε : 0 < ε) (hlam0 : 0 ≤ lam)
    (hcoef : ∀ S : Finset ι, (if S ⊆ J then 0 else 1 : ℝ) ≤
      lam * (S \ J).card * (Real.sqrt 3)⁻¹ ^ (S.card - 1) + mu * S.card) :
    Derives (cubeSystem (ι → Bool)) 4 0
      (lam * (Fintype.card ι * (4 * (5 * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3))) +
        2 ^ Fintype.card ι * (Fintype.card ι * (lam + |mu|)))
      (C (lam * (3 * ε / 4)) * ∑ i ∈ univ \ J, Cube.inf i +
        C (lam * (4 * ε ^ 3)⁻¹) * ∑ i ∈ univ \ J, Cube.inf i ^ 2 + C mu * Cube.totalInf -
        ∑ S with ¬ S ⊆ J, Cube.coeff S ^ 2) := by
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ3 : 3 * ρ ^ 2 ≤ 1 := by
    rw [hρdef, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ hs3
  set F : Finset ι → MvPolynomial (ι → Bool) ℝ := fun S ↦ C (ρ ^ (S.card - 1)) * Cube.coeff S ^ 2
  have hsse := small_set_expansion (ι := ι) hρ3 hε
  -- Small-set expansion for each derivative.
  have hD : ∀ i ∈ univ \ J, Derives (cubeSystem (ι → Bool)) 4 0
      (4 * (5 * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3))
      (Cube.inf i * (C (3 * ε / 4) + C ((4 * ε ^ 3)⁻¹) * Cube.inf i) - ∑ S with i ∈ S, F S) := by
    intro i _
    have hne : ∀ x : ι → Bool, Function.update x i false ≠ Function.update x i true :=
      fun x h ↦ by simpa using congrFun h i
    have hcube : ∀ x : ι → Bool, DerivesEq (cubeSystem (ι → Bool))
        (Cube.deriv i x ^ 3 - Cube.deriv i x).totalDegree
        (4 * coeffNorm1 (Cube.deriv i x ^ 3 - Cube.deriv i x))
        (Cube.deriv i x ^ 3 - Cube.deriv i x) := fun x ↦
      cube_sub_self (hne x) (X_sq_sub_one_mem_cubeSystem _)
        (X_sq_sub_one_mem_cubeSystem _) rfl
    have hEq : ∀ b ∈ (Cube.ternarySystem : System (ι → Bool)).eq,
        DerivesEq (cubeSystem (ι → Bool))
          ((aeval (Cube.deriv i) b).totalDegree + 0) (4 * coeffNorm1 (aeval (Cube.deriv i) b))
          (aeval (Cube.deriv i) b) := fun b hb ↦ by
      obtain ⟨x, rfl⟩ := hb
      simpa only [map_sub, map_pow, aeval_X, add_zero] using hcube x
    have h := hsse.apply (A := cubeSystem (ι → Bool)) (Cube.deriv i) (e := 1) (L := 1) (c := 4)
      (q' := 0) (Cube.totalDegree_deriv_le i) le_rfl (Cube.coeffNorm1_deriv_le i) (by norm_num)
      (fun b hb ↦ by simp at hb) hEq
    refine (h.mono (by norm_num) (by norm_num)).congr ?_
    have hW : aeval (Cube.deriv i) (∑ S : Finset ι, Cube.coeff S ^ 2) = Cube.inf i := by
      have := Cube.aeval_deriv_sum i fun _ ↦ 1
      simp only [map_one, one_mul] at this
      rw [this, Cube.inf_eq]
    have hst : aeval (Cube.deriv i) (Cube.stab ρ) = ∑ S with i ∈ S, F S := by
      rw [Cube.stab, Cube.aeval_deriv_sum]
      exact sum_congr rfl fun S hS ↦ by rw [card_erase_of_mem (mem_filter.1 hS).2]
    simp only [map_sub, map_mul, map_add, aeval_C, algebraMap_eq, hW, hst]
  have hsum := sum (univ \ J) hD
  rw [sum_const, nsmul_eq_mul] at hsum
  replace hsum := hsum.mono_size (mul_le_mul_of_nonneg_right
    (show (((univ \ J).card : ℕ) : ℝ) ≤ Fintype.card ι by exact_mod_cast card_le_univ _)
    (by positivity))
  -- The coefficients.
  set c : Finset ι → ℝ := fun S ↦
    lam * ((S \ J).card * ρ ^ (S.card - 1)) + mu * S.card - if S ⊆ J then 0 else 1
  have hc : ∀ S : Finset ι, 0 ≤ c S ∧ c S ≤ Fintype.card ι * (lam + |mu|) := by
    intro S
    have hsn : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
    have hsJ : ((S \ J).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
    have hρs : ρ ^ (S.card - 1) ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hup : c S ≤ Fintype.card ι * (lam + |mu|) := by
      have h1 : lam * ((S \ J).card * ρ ^ (S.card - 1)) ≤ lam * Fintype.card ι :=
        mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (Nat.cast_nonneg _) hρs).trans hsJ) hlam0
      have h2 : mu * S.card ≤ |mu| * Fintype.card ι :=
        (mul_le_mul_of_nonneg_right (le_abs_self mu) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hsn (abs_nonneg mu))
      have h3 : (0 : ℝ) ≤ if S ⊆ J then 0 else 1 := by split_ifs <;> norm_num
      simp only [c]
      linarith
    refine ⟨?_, hup⟩
    have h := hcoef S
    have e : lam * (((S \ J).card : ℝ) * ρ ^ (S.card - 1)) =
        lam * (S \ J).card * ρ ^ (S.card - 1) := by ring
    simp only [c]
    linarith
  have hQ := sum_C_mul_coeff_sq (cubeSystem (ι → Bool)) (k := 4) (by norm_num) 0 hc
  refine ((hsum.C_mul hlam0).add hQ).congr ?_
  -- The identity.
  have hM : ∑ i ∈ univ \ J, ∑ S with i ∈ S, F S =
      ∑ S : Finset ι, C ((S \ J).card : ℝ) * F S := by
    rw [sum_sum_filter_mem]
    refine sum_congr rfl fun S _ ↦ ?_
    have h : (univ \ J) ∩ S = S \ J := by
      ext i
      simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      tauto
    rw [h, nsmul_eq_mul, ← map_natCast C]
  have hV : ∑ S with ¬ S ⊆ J, Cube.coeff S ^ 2 =
      ∑ S : Finset ι, C (if S ⊆ J then 0 else 1) * Cube.coeff S ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  have hI := Cube.totalInf_eq (ι := ι)
  have hQ' : (∑ S : Finset ι, C (c S) * Cube.coeff S ^ 2) =
      C lam * ∑ S : Finset ι, C ((S \ J).card : ℝ) * F S + C mu * Cube.totalInf -
        ∑ S with ¬ S ⊆ J, Cube.coeff S ^ 2 := by
    rw [hV, hI, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [c, F, map_sub, map_add, map_mul]
    ring
  have hS : ∑ i ∈ univ \ J, (Cube.inf i * (C (3 * ε / 4) + C ((4 * ε ^ 3)⁻¹) * Cube.inf i) -
      ∑ S with i ∈ S, F S) = C (3 * ε / 4) * ∑ i ∈ univ \ J, Cube.inf i +
        C ((4 * ε ^ 3)⁻¹) * ∑ i ∈ univ \ J, Cube.inf i ^ 2 -
          ∑ i ∈ univ \ J, ∑ S with i ∈ S, F S := by
    rw [sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hQ', hS, hM]
  simp only [map_mul]
  ring

/-- The size of `kkl`: the sizes of its two parts add up to at most
`23 (λ + |κ|) n (1 + ε)⁴ 16^n / ε³`. -/
private theorem kkl_size_le (n : ℕ) {ε lam mu : ℝ} (hε : 0 < ε) (hlam0 : 0 ≤ lam) :
    lam * (n * (4 * (5 * (1 + ε) ^ 4 * 16 ^ n / ε ^ 3))) + 2 ^ n * (n * (lam + |mu|)) +
      n * (lam * (4 * ε ^ 3)⁻¹ * 2) ≤ 23 * (lam + |mu|) * n * (1 + ε) ^ 4 * 16 ^ n / ε ^ 3 := by
  set N : ℝ := 2 ^ n
  set m : ℝ := (n : ℝ)
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  have h16 : (16 : ℝ) ^ n = N ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hn0 : 0 ≤ m := Nat.cast_nonneg _
  set L := lam + |mu| with hLdef
  have hlamL : lam ≤ L := by linarith [abs_nonneg mu]
  have hL0 : 0 ≤ L := by positivity
  have hE : 1 ≤ (1 + ε) ^ 4 / ε ^ 3 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc ε ^ 3 ≤ (1 + ε) ^ 3 := pow_le_pow_left₀ hε.le (by linarith) 3
      _ ≤ (1 + ε) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  set E := (1 + ε) ^ 4 / ε ^ 3
  have hE' : (4 * ε ^ 3)⁻¹ ≤ E := by
    rw [show E = (1 + ε) ^ 4 * (ε ^ 3)⁻¹ by simp [E, div_eq_mul_inv], mul_inv]
    have : (1 : ℝ) ≤ (1 + ε) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [inv_pos.2 (pow_pos hε 3)]
  have hN4 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [h16, show (23 * L * m * (1 + ε) ^ 4 * N ^ 4 / ε ^ 3 : ℝ) = 23 * L * m * E * N ^ 4 by
    simp only [E]; ring, show 5 * (1 + ε) ^ 4 * N ^ 4 / ε ^ 3 = 5 * E * N ^ 4 by
    simp only [E]; ring]
  have hk1 : lam * (m * (4 * (5 * E * N ^ 4))) ≤ L * (m * (20 * E * N ^ 4)) := by
    have := mul_le_mul_of_nonneg_right hlamL
      (by positivity : (0 : ℝ) ≤ m * (4 * (5 * E * N ^ 4)))
    linarith
  have hk2 : N * (m * L) ≤ L * (m * (E * N ^ 4)) := by
    have := mul_le_mul (hN4.trans (le_mul_of_one_le_left (by positivity) hE)) le_rfl
      (by positivity : 0 ≤ m * L) (by positivity)
    linarith
  have hk3 : m * (lam * (4 * ε ^ 3)⁻¹ * 2) ≤ L * (m * (2 * E * N ^ 4)) := by
    have h := mul_le_mul hlamL (hE'.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := 4) hN1))) (by positivity) hL0
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * m)
    linarith
  have : 0 ≤ L * (m * (E * N ^ 4)) := by positivity
  linarith

/-- **The KKL theorem, outside a set `J` of coordinates**: for a function `f` with values `±1` on
the hypercube `ι → Bool`, given by its truth table `f(x) = X (some x)`, an indeterminate
`τ = X none`, and reals `ε > 0`, `λ ≥ 0`, and `κ` with `[S ⊄ J] ≤ λ |S \ J| ρ^{|S|-1} + κ |S|` for
every `S ⊆ ι`, `ρ = 1/√3`, `{f(x)² = 1}ₓ ∪ {Inf_i[f] ≤ τ}_{i ∉ J} ⊢
∑_{S ⊄ J} f̂(S)² ≤ λ (3ε/4 + τ/(4ε³)) ∑_{i ∉ J} Inf_i[f] + κ I[f]`, in degree `4`, with at most
one hypothesis in each term of the proof, and size `23 (λ + |κ|) n (1 + ε)⁴ 16^n / ε³`, `n = |ι|`.
At
`J = ∅` the left side is `Var[f]`.

Extends [OZ13, Theorem 5.3] (`J = ∅`): the weight outside any set `J`, as in Friedgut's theorem
[Fri98] (see [ODo14, Theorem 9.28]). -/
theorem kkl (J : Finset ι) {ε lam mu : ℝ} (hε : 0 < ε) (hlam0 : 0 ≤ lam)
    (hcoef : ∀ S : Finset ι, (if S ⊆ J then 0 else 1 : ℝ) ≤
      lam * (S \ J).card * (Real.sqrt 3)⁻¹ ^ (S.card - 1) + mu * S.card) :
    Derives ((cubeSystem (ι → Bool)).map (fun x ↦ X (some x)) ∪
        System.ineqs ((fun i ↦ X none - rename some (Cube.inf i)) '' ↑(univ \ J)))
      4 1 (23 * (lam + |mu|) * Fintype.card ι * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3)
      (C lam * (C (3 * ε / 4) + C ((4 * ε ^ 3)⁻¹) * X none) *
          rename some (∑ i ∈ univ \ J, Cube.inf i) + C mu * rename some Cube.totalInf -
        rename some (∑ S with ¬ S ⊆ J, Cube.coeff S ^ 2)) := by
  set A' : System (Option (ι → Bool)) :=
    (cubeSystem (ι → Bool)).map (fun x ↦ X (some x)) ∪
      System.ineqs ((fun i ↦ X none - rename some (Cube.inf i)) '' ↑(univ \ J))
  have hR : (aeval fun x : ι → Bool ↦ (X (some x) : MvPolynomial (Option (ι → Bool)) ℝ)) =
      rename some := (rename_eq_aeval some).symm
  -- The statement without `τ`, renamed.
  have h0 := (kkl_aux (ι := ι) J hε hlam0 hcoef).subst
    (fun x : ι → Bool ↦ (X (some x) : MvPolynomial (Option (ι → Bool)) ℝ)) (e := 1)
    (fun _ ↦ (totalDegree_X _).le) (L := 1) le_rfl (fun _ ↦ (coeffNorm1_X _).le)
  rw [hR] at h0
  have h1 := ((h0.of_subset (B := A') System.subset_union_left).mono_width
    (q' := 1) (by norm_num)).mono_degree (k' := 4) (by norm_num)
  -- The hypotheses `Inf_i[f] ≤ τ`, times `Inf_i[f]`.
  have hτ : ∀ i ∈ univ \ J, Derives A' 4 1 (lam * (4 * ε ^ 3)⁻¹ * 2)
      (C (lam * (4 * ε ^ 3)⁻¹) * rename some (Cube.inf i) *
        (X none - rename some (Cube.inf i))) := by
    intro i hi
    have hmem : X none - rename some (Cube.inf i) ∈ A'.ineq :=
      Set.mem_union_right _ (Set.mem_image_of_mem _ (Finset.mem_coe.2 hi))
    have hrd : (rename some (Cube.inf i) : MvPolynomial (Option (ι → Bool)) ℝ).totalDegree ≤ 2 :=
      (totalDegree_rename_le _ _).trans (Cube.totalDegree_inf_le i)
    have hrn : coeffNorm1 (rename some (Cube.inf i) : MvPolynomial (Option (ι → Bool)) ℝ) ≤ 1 := by
      rw [rename_eq_aeval]
      refine (coeffNorm1_aeval_le _ le_rfl (fun _ ↦ (coeffNorm1_X _).le) _).trans ?_
      rw [one_pow, mul_one]
      exact Cube.coeffNorm1_inf_le i
    have hhd : (X none - rename some (Cube.inf i) : MvPolynomial (Option (ι → Bool)) ℝ).totalDegree
        ≤ 2 := (totalDegree_sub_le_of_le (totalDegree_X _).le hrd).trans (by norm_num)
    have hhn : coeffNorm1 (X none - rename some (Cube.inf i) :
        MvPolynomial (Option (ι → Bool)) ℝ) ≤ 2 :=
      (coeffNorm1_sub_le_of_le (coeffNorm1_X _).le hrn).trans_eq one_add_one_eq_two
    have hsos : IsSumSq (C (lam * (4 * ε ^ 3)⁻¹) * rename some (Cube.inf i) :
        MvPolynomial (Option (ι → Bool)) ℝ) := by
      rw [rename_eq_aeval]
      exact (isSumSq_C (by positivity)).mul ((Cube.isSumSq_inf i).map (aeval _))
    have h := (of_mem (q := 1) hmem hhd).mul_left hsos
    refine (h.mono ?_ ?_).congr (by ring)
    · have := (totalDegree_C_mul_le (lam * (4 * ε ^ 3)⁻¹) _).trans hrd
      omega
    · rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) hrn) hhn (coeffNorm1_nonneg _)
        (by positivity)
  have h2 := sum (univ \ J) hτ
  rw [sum_const, nsmul_eq_mul] at h2
  replace h2 := h2.mono_size (mul_le_mul_of_nonneg_right
    (show (((univ \ J).card : ℕ) : ℝ) ≤ Fintype.card ι by exact_mod_cast card_le_univ _)
    (by positivity))
  refine ((h1.add h2).mono_size ?_).congr ?_
  · rw [one_pow, one_mul]
    exact kkl_size_le _ hε hlam0
  · -- The identity.
    have e1 : ∑ i ∈ univ \ J, C (lam * (4 * ε ^ 3)⁻¹) * rename some (Cube.inf i) *
        (X none - rename some (Cube.inf i)) = C (lam * (4 * ε ^ 3)⁻¹) * X none *
          ∑ i ∈ univ \ J, rename some (Cube.inf i) -
        C (lam * (4 * ε ^ 3)⁻¹) * ∑ i ∈ univ \ J, (rename some (Cube.inf i) :
          MvPolynomial (Option (ι → Bool)) ℝ) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [e1]
    simp only [map_add, map_sub, map_mul, map_sum, map_pow, rename_C]
    ring

end Derives

end SoS
