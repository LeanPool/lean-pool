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

public import LeanPool.SumOfSquares.GaussianComparison.Chaining
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous

/-!
# Comparison of subgaussian and Gaussian vectors

Let `W` be a random vector in `ℝ^ι` whose moment generating function satisfies
`E e^{⟨h, W⟩} ≤ e^{σ² ‖h‖² / 2}` for every `h`, and let `g` be a standard Gaussian vector.

* **The finite comparison** (`ProbabilityTheory.sum_mul_le_integral_sup'_of_mgf_le`): for `W`
  with finitely many values `w_c` of probabilities `p_c`, and any affine functions
  `a_c + ⟨b_c, ·⟩` indexed by the same `c`,
  `∑_c p_c (a_c + ⟨b_c, w_c⟩) ≤ E max_c (a_c + 384 σ ⟨b_c, g⟩)`.
* **The affine comparison** (`ProbabilityTheory.integral_sup'_le_of_mgf_le`): for any such `W`
  and finitely many affine functions, `E max_c (a_c + ⟨b_c, W⟩) ≤ E max_c (a_c + 384 σ ⟨b_c, g⟩)`.
* **The convex comparison** (`ProbabilityTheory.integral_comp_le_of_convexOn_of_mgf_le`): for any
  such `W` and any convex function `φ` with `φ(W)` and `φ(384 σ g)` integrable,
  `E φ(W) ≤ E φ(384 σ g)`.

**Proof of the finite comparison.** Let `I₁, …, I_N` be independent labels of law `p`, with
`R_c` of them equal to `c`; since `E |R_c - N p_c| ≤ √N`, some sequence `ω₀ ∈ κ^N` has
`∑_c |R_c(ω₀) - N p_c| ≤ |κ| √N`. Index a process by the rearrangements `t = ω₀ ∘ π` of `ω₀`:
`X_t = N⁻¹ ∑ⱼ ⟨b_{tⱼ}, w_{Iⱼ}⟩` and the Gaussian process `Z_t = N⁻¹ ∑ⱼ ⟨b_{tⱼ}, gⱼ⟩`.
Permutations of the `N` positions act transitively on these sequences and preserve the canonical
distance of `Z`, hence (by Sudakov–Fernique) its expected maxima, and the increments of `X` are
subgaussian for the canonical distance of `σ Z`, so `E max X ≤ 384 σ E max Z` by chaining. Every
sequence has the same intercept `N⁻¹ ∑ⱼ a_{ω₀ j}`, and splitting `g` into its `N` blocks gives
`N⁻¹ ∑ⱼ a_{ω₀ j} + 384 σ E max Z ≤ E max_c (a_c + 384 σ ⟨b_c, g⟩)`. On the other side, some
rearrangement of `ω₀` differs from `(Iⱼ)` in at most `∑_c |R_c(ω₀) - R_c|` positions, so
`E max X ≥ ∑_c p_c ⟨b_c, w_c⟩ - 4 B |κ| / √N` with `B = ∑_{c,d} |⟨b_c, w_d⟩|`. The errors of
order `1 / √N` are removed by taking `N` large. This is an elementary form, with the constant
`384`, of van Handel's subgaussian comparison theorem [vHa25, Theorem 1.1]: the process indexed by
the rearrangements of `ω₀` is Liu's lifting [Liu25, Lemma 3], and the chaining uses Fernique's
local growth inequality (`ProbabilityTheory.local_growth`).

**Proof of the affine comparison.** Let `c(W)` be the first maximizing index, `p_c` its law, and
`w_c = E[W | c(W) = c]`; by Jensen the finite vector with values `w_c` has a smaller moment
generating function, and `E max_c (a_c + ⟨b_c, W⟩) = ∑_c p_c (a_c + ⟨b_c, w_c⟩)`.

**Proof of the convex comparison.** By Hahn–Banach, `φ` is the supremum of a sequence of affine
functions `T_k ≤ φ`. The maxima `A_M = max_{k ≤ M} T_k` increase to `φ`, the affine comparison
gives `E A_M(W) ≤ E A_M(384 σ g) ≤ E φ(384 σ g)`, and `E A_M(W) → E φ(W)` by monotone
convergence.

## References

* [R. van Handel, *On the subgaussian comparison theorem*][vHa25]
* [J. Liu, *Simple and sharp generalization bounds via lifting*][Liu25]
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset Matrix

/-! ### Finite probability spaces -/

section Finite

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The measure on a finite type with weights `q`. -/
private noncomputable def weightMeasure (q : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (q x) • Measure.dirac x

private lemma weightMeasure_singleton (q : α → ℝ) (x : α) :
    weightMeasure q {x} = ENNReal.ofReal (q x) := by
  classical
  simp [weightMeasure, Set.indicator]

omit [MeasurableSingletonClass α] in
private lemma isProbabilityMeasure_weightMeasure {q : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) : IsProbabilityMeasure (weightMeasure q) := by
  constructor
  simp [weightMeasure, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hq x), hq1]

private lemma integral_weightMeasure {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (f : α → ℝ) : ∫ x, f x ∂weightMeasure q = ∑ x, q x * f x := by
  have := isProbabilityMeasure_weightMeasure hq hq1
  rw [integral_fintype .of_finite]
  simp [Measure.real, weightMeasure_singleton, ENNReal.toReal_ofReal (hq _)]

end Finite

/-! ### Independent sequences of a finite law -/

section Sequences

variable {κ : Type*} [Fintype κ] {N : ℕ}

/-- The expectation of a product of functions of independent coordinates. -/
private lemma sum_prod_mul_prod (p : κ → ℝ) (F : Fin N → κ → ℝ) :
    ∑ ω : Fin N → κ, (∏ j, p (ω j)) * ∏ j, F j (ω j) = ∏ j, ∑ c, p c * F j c := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun ω _ ↦ prod_mul_distrib.symm

private lemma sum_prod_eq_one {p : κ → ℝ} (hp1 : ∑ c, p c = 1) :
    ∑ ω : Fin N → κ, ∏ j, p (ω j) = 1 := by
  have := sum_prod_mul_prod (N := N) p fun _ _ ↦ 1
  simpa [hp1] using this

/-- The expectation of a function of one coordinate. -/
private lemma sum_prod_mul_apply {p : κ → ℝ} (hp1 : ∑ c, p c = 1) (j : Fin N) (f : κ → ℝ) :
    ∑ ω : Fin N → κ, (∏ l, p (ω l)) * f (ω j) = ∑ c, p c * f c := by
  have := sum_prod_mul_prod p fun l c ↦ if l = j then f c else 1
  simp only [prod_ite_eq', mem_univ, ite_true] at this
  rw [this, prod_eq_single_of_mem j (mem_univ j) fun l _ hl ↦ by simp [hl, hp1]]
  simp

/-- The expectation of a product of functions of two coordinates. -/
private lemma sum_prod_mul_apply_mul_apply {p : κ → ℝ} (hp1 : ∑ c, p c = 1) (j k : Fin N)
    (f g : κ → ℝ) :
    ∑ ω : Fin N → κ, (∏ l, p (ω l)) * (f (ω j) * g (ω k)) =
      if j = k then ∑ c, p c * (f c * g c) else (∑ c, p c * f c) * ∑ c, p c * g c := by
  have := sum_prod_mul_prod p fun l c ↦ (if l = j then f c else 1) * (if l = k then g c else 1)
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at this
  rw [this]
  split_ifs with hjk
  · subst hjk
    rw [prod_eq_single_of_mem j (mem_univ j) fun l _ hl ↦ by simp [hl, hp1]]
    simp
  · rw [prod_eq_mul j k hjk (fun l _ hl ↦ by simp [hl.1, hl.2, hp1]) (by simp) (by simp)]
    simp [hjk, Ne.symm hjk]

/-- The variance of the number of coordinates equal to `c` is at most `N`. -/
private lemma sum_prod_mul_sq_le {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    (ξ : κ → ℝ) (hξ0 : ∑ c, p c * ξ c = 0) (hξ1 : ∀ c, |ξ c| ≤ 1) :
    ∑ ω : Fin N → κ, (∏ j, p (ω j)) * (∑ j, ξ (ω j)) ^ 2 ≤ N := by
  have h : ∀ ω : Fin N → κ, (∏ j, p (ω j)) * (∑ j, ξ (ω j)) ^ 2 =
      ∑ j, ∑ k, (∏ l, p (ω l)) * (ξ (ω j) * ξ (ω k)) := by
    intro ω
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun j _ ↦ mul_sum _ _ _
  simp_rw [h]
  rw [sum_comm]
  simp_rw [fun j : Fin N ↦ sum_comm (s := (univ : Finset (Fin N → κ))) (t := univ)
    (f := fun ω k ↦ (∏ l, p (ω l)) * (ξ (ω j) * ξ (ω k))), sum_prod_mul_apply_mul_apply hp1,
    hξ0, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have : ∑ c, p c * (ξ c * ξ c) ≤ 1 := by
    rw [← hp1]
    refine sum_le_sum fun c _ ↦ ?_
    have : ξ c * ξ c ≤ 1 := by
      have := hξ1 c
      nlinarith [abs_mul_abs_self (ξ c), abs_nonneg (ξ c)]
    nlinarith [hp c]
  calc ∑ _j : Fin N, ∑ c, p c * (ξ c * ξ c) ≤ ∑ _j : Fin N, (1 : ℝ) := sum_le_sum fun _ _ ↦ this
    _ = N := by simp

/-- `E |R_c - N p_c| ≤ √N` for the number `R_c` of coordinates equal to `c`. -/
private lemma sum_prod_mul_abs_card_sub_le [DecidableEq κ] {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hp1 : ∑ c, p c = 1) (hN : 0 < N) (c : κ) :
    ∑ ω : Fin N → κ, (∏ j, p (ω j)) * |((univ.filter fun j ↦ ω j = c).card : ℝ) - N * p c| ≤
      √N := by
  set ξ : κ → ℝ := fun x ↦ (if x = c then 1 else 0) - p c
  have hpc : p c ≤ 1 := hp1 ▸ single_le_sum (fun d _ ↦ hp d) (mem_univ c)
  have hξ0 : ∑ x, p x * ξ x = 0 := by
    simp [ξ, mul_sub, sum_sub_distrib, ← sum_mul, hp1]
  have hξ1 : ∀ x, |ξ x| ≤ 1 := by
    intro x
    rw [abs_le]
    simp only [ξ]
    split_ifs <;> constructor <;> linarith [hp c]
  have hY : ∀ ω : Fin N → κ, ((univ.filter fun j ↦ ω j = c).card : ℝ) - N * p c =
      ∑ j, ξ (ω j) := by
    intro ω
    rw [card_filter]
    push_cast
    simp [ξ, sum_sub_distrib]
  have hs : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hpt : ∀ y : ℝ, |y| ≤ y ^ 2 / (2 * √N) + √N / 2 := by
    intro y
    have h1 : y ^ 2 / (2 * √N) + √N / 2 - |y| = (|y| - √N) ^ 2 / (2 * √N) := by
      field_simp
      rw [sub_sq, sq_abs]
      ring
    have h2 : 0 ≤ (|y| - √N) ^ 2 / (2 * √N) := by positivity
    linarith
  have hvar := sum_prod_mul_sq_le (N := N) hp hp1 ξ hξ0 hξ1
  calc ∑ ω : Fin N → κ, (∏ j, p (ω j)) * |((univ.filter fun j ↦ ω j = c).card : ℝ) - N * p c|
      ≤ ∑ ω : Fin N → κ, (∏ j, p (ω j)) * ((∑ j, ξ (ω j)) ^ 2 / (2 * √N) + √N / 2) := by
        refine sum_le_sum fun ω _ ↦ ?_
        rw [hY]
        exact mul_le_mul_of_nonneg_left (hpt _) (prod_nonneg fun j _ ↦ hp _)
    _ = (∑ ω : Fin N → κ, (∏ j, p (ω j)) * (∑ j, ξ (ω j)) ^ 2) / (2 * √N) + √N / 2 := by
        have e : ∀ ω : Fin N → κ, (∏ j, p (ω j)) * ((∑ j, ξ (ω j)) ^ 2 / (2 * √N) + √N / 2) =
            (∏ j, p (ω j)) * (∑ j, ξ (ω j)) ^ 2 / (2 * √N) + (∏ j, p (ω j)) * (√N / 2) := by
          intro ω
          ring
        simp_rw [e]
        rw [sum_add_distrib, ← sum_div, ← sum_mul, sum_prod_eq_one hp1, one_mul]
    _ ≤ N / (2 * √N) + √N / 2 := by gcongr
    _ = √N := by
        have h := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
        rw [show (N : ℝ) / (2 * √N) = √N / 2 by
          rw [div_eq_div_iff (by positivity) (by norm_num)]
          nlinarith [h]]
        ring

end Sequences

/-! ### Centering and relabelling -/

/-- A finite vector whose moment generating function is at most `e^{σ² ‖h‖² / 2}` has
`E ⟨v, W⟩ ≤ 0`. -/
private lemma sum_mul_dotProduct_le_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {p : κ → ℝ}
    (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {w : κ → ι → ℝ} {σ : ℝ}
    (hmgf : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (v : ι → ℝ) : ∑ c, p c * (v ⬝ᵥ w c) ≤ 0 := by
  set m := ∑ c, p c * (v ⬝ᵥ w c)
  set K := σ ^ 2 * (v ⬝ᵥ v) / 2
  have hK : 0 ≤ K := by
    have : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    positivity
  have hε : ∀ ε : ℝ, 0 < ε → ε * (K + 1) ≤ 1 → m ≤ 2 * ε * K := by
    intro ε hε hε1
    have h1 : 1 + ε * m ≤ Real.exp (ε ^ 2 * K) := by
      calc 1 + ε * m = ∑ c, p c * (ε * (v ⬝ᵥ w c) + 1) := by
            simp only [m, mul_add, sum_add_distrib, mul_one, hp1, mul_sum]
            ring_nf
        _ ≤ ∑ c, p c * Real.exp ((ε • v) ⬝ᵥ w c) := by
            refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hp c)
            rw [smul_dotProduct, smul_eq_mul]
            exact Real.add_one_le_exp _
        _ ≤ Real.exp (σ ^ 2 * ((ε • v) ⬝ᵥ (ε • v)) / 2) := hmgf _
        _ = Real.exp (ε ^ 2 * K) := by
            congr 1
            simp only [K, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
    have h2 : ε ^ 2 * K ≤ 1 := by nlinarith
    have h3 := Real.abs_exp_sub_one_le (x := ε ^ 2 * K) (by
      rw [abs_of_nonneg (by positivity)]
      exact h2)
    rw [abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 * K)] at h3
    have h4 : ε * m ≤ ε * (2 * ε * K) := by
      nlinarith [le_abs_self (Real.exp (ε ^ 2 * K) - 1)]
    exact le_of_mul_le_mul_left h4 hε
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := min (1 / (K + 1)) (δ / (2 * K + 1))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * (K + 1) ≤ 1 := by
    have := min_le_left (1 / (K + 1)) (δ / (2 * K + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have hε2 : ε * (2 * K + 1) ≤ δ := by
    have := min_le_right (1 / (K + 1)) (δ / (2 * K + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have := hε ε hε0 hε1
  nlinarith

/-- A finite vector whose moment generating function is at most `e^{σ² ‖h‖² / 2}` is centered:
`E ⟨v, W⟩ = 0`. -/
private lemma sum_mul_dotProduct_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {p : κ → ℝ}
    (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {w : κ → ι → ℝ} {σ : ℝ}
    (hmgf : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (v : ι → ℝ) : ∑ c, p c * (v ⬝ᵥ w c) = 0 := by
  refine le_antisymm (sum_mul_dotProduct_le_zero hp hp1 hmgf v) ?_
  have := sum_mul_dotProduct_le_zero hp hp1 hmgf (-v)
  simp only [neg_dotProduct, mul_neg, sum_neg_distrib] at this
  linarith

/-- **Relabelling**: some rearrangement of `u` differs from `v` in at most
`∑_c |#u⁻¹(c) - #v⁻¹(c)|` positions. -/
private lemma exists_perm_card_ne_le {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ}
    (u v : Fin N → κ) : ∃ π : Equiv.Perm (Fin N),
      ((univ.filter fun j ↦ u (π j) ≠ v j).card : ℝ) ≤
        ∑ c, |((univ.filter fun j ↦ u j = c).card : ℝ) - (univ.filter fun j ↦ v j = c).card| := by
  obtain ⟨π, -, hπ⟩ := exists_min_image univ
    (fun π : Equiv.Perm (Fin N) ↦ (univ.filter fun j ↦ u (π j) ≠ v j).card) univ_nonempty
  refine ⟨π, ?_⟩
  set J := univ.filter fun j ↦ u (π j) ≠ v j with hJ
  have hswap : ∀ j ∈ J, ∀ k ∈ J, u (π j) ≠ v k := by
    intro j hj k hk hjk
    have hj' : u (π j) ≠ v j := (mem_filter.1 hj).2
    have hk' : u (π k) ≠ v k := (mem_filter.1 hk).2
    have hne : j ≠ k := by
      rintro rfl
      exact hj' hjk
    have hsub : (univ.filter fun x ↦ u ((π * Equiv.swap j k) x) ≠ v x) ⊆ J.erase k := by
      intro x hx
      have hx : u (π (Equiv.swap j k x)) ≠ v x := (mem_filter.1 hx).2
      rw [mem_erase]
      by_cases hxk : x = k
      · subst hxk
        rw [Equiv.swap_apply_right] at hx
        exact absurd hjk hx
      · refine ⟨hxk, ?_⟩
        by_cases hxj : x = j
        · subst hxj
          exact hj
        · rw [Equiv.swap_apply_of_ne_of_ne hxj hxk] at hx
          exact mem_filter.2 ⟨mem_univ _, hx⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hk] at h1
    have h2 := hπ (π * Equiv.swap j k) (mem_univ _)
    have h3 : 0 < J.card := card_pos.2 ⟨k, hk⟩
    omega
  have ha : ∀ c, (univ.filter fun j ↦ u (π j) = c).card = (univ.filter fun j ↦ u j = c).card :=
    fun c ↦ card_equiv π (by simp)
  have hc : ∀ c, ((J.filter fun j ↦ u (π j) = c).card : ℝ) ≤
      |((univ.filter fun j ↦ u j = c).card : ℝ) - (univ.filter fun j ↦ v j = c).card| := by
    intro c
    by_cases hk : ∃ k ∈ J, v k = c
    · obtain ⟨k, hk, rfl⟩ := hk
      have : J.filter (fun j ↦ u (π j) = v k) = ∅ :=
        filter_eq_empty_iff.2 fun j hj ↦ hswap j hj k hk
      rw [this, card_empty, Nat.cast_zero]
      exact abs_nonneg _
    · push Not at hk
      have hdisj : Disjoint (univ.filter fun j ↦ v j = c) (J.filter fun j ↦ u (π j) = c) := by
        rw [disjoint_left]
        intro x hx hx'
        exact hk x (mem_filter.1 hx').1 (mem_filter.1 hx).2
      have hsub : (univ.filter fun j ↦ v j = c) ∪ (J.filter fun j ↦ u (π j) = c) ⊆
          univ.filter fun j ↦ u (π j) = c := by
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · have hxv := (mem_filter.1 hx).2
          have hxJ : x ∉ J := fun hxJ ↦ hk x hxJ hxv
          simp only [hJ, mem_filter, mem_univ, true_and, not_not] at hxJ
          exact mem_filter.2 ⟨mem_univ _, hxJ.trans hxv⟩
        · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, ha] at this
      have : ((univ.filter fun j ↦ v j = c).card : ℝ) + (J.filter fun j ↦ u (π j) = c).card ≤
          (univ.filter fun j ↦ u j = c).card := by exact_mod_cast this
      exact (le_abs_self _).trans' (by linarith)
  calc (J.card : ℝ) = ∑ c, ((J.filter fun j ↦ u (π j) = c).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise fun j _ ↦ mem_univ (u (π j))
    _ ≤ _ := sum_le_sum fun c _ ↦ hc c

/-! ### Gaussian facts -/

/-- A maximum over a nonempty finset is the maximum over its elements as a type. -/
private lemma sup'_eq_univ_sup' {T : Type*} (S : Finset T) [Nonempty S] (hS : S.Nonempty)
    (f : T → ℝ) : S.sup' hS f = univ.sup' univ_nonempty (fun x : S ↦ f x) :=
  le_antisymm (sup'_le _ _ fun t ht ↦ le_sup' (fun x : S ↦ f x) (mem_univ ⟨t, ht⟩))
    (sup'_le _ _ fun x _ ↦ le_sup' f x.property)

/-- A map preserving the canonical distance preserves expected maxima (by Sudakov–Fernique in
both directions). -/
private lemma expMax_map_eq {T P : Type*} [Fintype P] (φ : T → P → ℝ) (e : T ↪ T)
    (he : ∀ u v, gaussDistSq φ (e u) (e v) = gaussDistSq φ u v) (S : Finset T) :
    expMax φ (S.map e) = expMax φ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [expMax]
  have := hS.coe_sort
  simp only [expMax, hS, hS.map, ↓reduceDIte]
  simp_rw [sup'_map, sup'_eq_univ_sup' S hS]
  exact le_antisymm
    (integral_sup'_le_of_gaussDistSq_le (fun x : S ↦ φ x) (fun x : S ↦ φ (e x))
      fun i j ↦ (he i j).le)
    (integral_sup'_le_of_gaussDistSq_le (fun x : S ↦ φ (e x)) (fun x : S ↦ φ x)
      fun i j ↦ (he i j).ge)

/-! ### The processes indexed by rearrangements of a sequence -/

section Process

variable {ι κ : Type*} [Fintype ι] {N : ℕ}

/-- The orbit of a sequence `ω₀` under the permutations of the positions. -/
private noncomputable def seqOrbit [DecidableEq κ] (ω₀ : Fin N → κ) : Finset (Fin N → κ) :=
  univ.image fun π : Equiv.Perm (Fin N) ↦ ω₀ ∘ π

private lemma comp_mem_seqOrbit [DecidableEq κ] {ω₀ u : Fin N → κ} (hu : u ∈ seqOrbit ω₀)
    (τ : Equiv.Perm (Fin N)) : u ∘ τ ∈ seqOrbit ω₀ := by
  obtain ⟨π, -, rfl⟩ := mem_image.1 hu
  exact mem_image.2 ⟨τ.trans π, mem_univ _, rfl⟩

/-- Rearranging the positions of all the sequences of the orbit by `τ`. -/
private noncomputable def seqShift [DecidableEq κ] (ω₀ : Fin N → κ) (τ : Equiv.Perm (Fin N)) :
    seqOrbit ω₀ ≃ seqOrbit ω₀ where
  toFun u := ⟨u.val ∘ τ, comp_mem_seqOrbit u.property τ⟩
  invFun u := ⟨u.val ∘ τ.symm, comp_mem_seqOrbit u.property τ.symm⟩
  left_inv u := Subtype.ext (funext fun j ↦ by simp)
  right_inv u := Subtype.ext (funext fun j ↦ by simp)

/-- The vectors of the Gaussian process `σ N⁻¹ ∑ⱼ ⟨b_{t_j}, gⱼ⟩` on `ℝ^{Fin N × ι}`. -/
private noncomputable def seqVec (σ : ℝ) (b : κ → ι → ℝ) (t : Fin N → κ) : Fin N × ι → ℝ :=
  fun q ↦ σ * b (t q.1) q.2 / N

/-- The process `N⁻¹ ∑ⱼ ⟨b_{t_j}, w_{ω_j}⟩`. -/
private noncomputable def seqProc (b w : κ → ι → ℝ) (t ω : Fin N → κ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, b (t j) ⬝ᵥ w (ω j)

private lemma gaussDistSq_seqVec (σ : ℝ) (b : κ → ι → ℝ) (s t : Fin N → κ) :
    (gaussDistSq (seqVec σ b) s t : ℝ) =
      ∑ j, ∑ i, (σ * b (s j) i / N - σ * b (t j) i / N) ^ 2 :=
  Fintype.sum_prod_type fun q : Fin N × ι ↦ (seqVec σ b s q - seqVec σ b t q) ^ 2

private lemma gaussDistSq_seqVec_comp (σ : ℝ) (b : κ → ι → ℝ) (s t : Fin N → κ)
    (τ : Equiv.Perm (Fin N)) :
    gaussDistSq (seqVec σ b) (s ∘ τ) (t ∘ τ) = gaussDistSq (seqVec σ b) s t := by
  apply NNReal.eq
  rw [gaussDistSq_seqVec, gaussDistSq_seqVec]
  exact Equiv.sum_comp τ fun j ↦ ∑ i, (σ * b (s j) i / N - σ * b (t j) i / N) ^ 2

/-- The rearrangements act transitively on the orbit, preserving the canonical distance and
the expected maxima. -/
private lemma seqOrbit_transitive [DecidableEq κ] (ω₀ : Fin N → κ) (σ : ℝ) (b : κ → ι → ℝ)
    (s t : seqOrbit ω₀) : ∃ e : seqOrbit ω₀ ≃ seqOrbit ω₀, e s = t ∧
      (∀ u v, gaussDist (fun u : seqOrbit ω₀ ↦ seqVec σ b u.val) (e u) (e v) =
        gaussDist (fun u : seqOrbit ω₀ ↦ seqVec σ b u.val) u v) ∧
      ∀ S : Finset (seqOrbit ω₀),
        expMax (fun u : seqOrbit ω₀ ↦ seqVec σ b u.val) (S.map e.toEmbedding) =
          expMax (fun u : seqOrbit ω₀ ↦ seqVec σ b u.val) S := by
  obtain ⟨πs, -, hs⟩ := mem_image.1 s.property
  obtain ⟨πt, -, ht⟩ := mem_image.1 t.property
  set e := seqShift ω₀ (πt.trans πs.symm)
  have hsq : ∀ u v : seqOrbit ω₀, gaussDistSq (fun u : seqOrbit ω₀ ↦ seqVec σ b u.val) (e u)
      (e v) = gaussDistSq (fun u : seqOrbit ω₀ ↦ seqVec σ b u.val) u v :=
    fun u v ↦ gaussDistSq_seqVec_comp σ b u.val v.val _
  refine ⟨e, ?_, fun u v ↦ ?_, expMax_map_eq _ e.toEmbedding hsq⟩
  · apply Subtype.ext
    change s.val ∘ (πt.trans πs.symm) = t.val
    rw [← hs, ← ht]
    ext j
    simp
  · simp only [gaussDist]
    rw [hsq]

variable [Fintype κ] [MeasurableSpace (Fin N → κ)] [MeasurableSingletonClass (Fin N → κ)]

/-- The increments of `seqProc` are subgaussian for the canonical distance of `seqVec`. -/
private lemma hasSubgaussianMGF_seqProc {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    {w : κ → ι → ℝ} {σ : ℝ}
    (hmgf : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (b : κ → ι → ℝ) (s t : Fin N → κ) :
    HasSubgaussianMGF (fun ω ↦ seqProc b w s ω - seqProc b w t ω)
      (gaussDistSq (seqVec σ b) s t) (weightMeasure fun ω : Fin N → κ ↦ ∏ j, p (ω j)) := by
  have hq : ∀ ω : Fin N → κ, 0 ≤ ∏ j, p (ω j) := fun ω ↦ prod_nonneg fun j _ ↦ hp (ω j)
  have := isProbabilityMeasure_weightMeasure hq (sum_prod_eq_one hp1)
  refine ⟨fun l ↦ .of_finite, fun l ↦ ?_⟩
  rw [mgf, integral_weightMeasure hq (sum_prod_eq_one hp1)]
  set h : Fin N → ι → ℝ := fun j i ↦ l / N * (b (s j) i - b (t j) i)
  have e1 : ∀ ω : Fin N → κ, Real.exp (l * (seqProc b w s ω - seqProc b w t ω)) =
      ∏ j, Real.exp (h j ⬝ᵥ w (ω j)) := by
    intro ω
    rw [← Real.exp_sum]
    congr 1
    simp only [seqProc, h, dotProduct]
    rw [← mul_sub, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [e1]
  rw [sum_prod_mul_prod p fun j c ↦ Real.exp (h j ⬝ᵥ w c)]
  calc ∏ j, ∑ c, p c * Real.exp (h j ⬝ᵥ w c) ≤ ∏ j, Real.exp (σ ^ 2 * (h j ⬝ᵥ h j) / 2) :=
        prod_le_prod₀ (fun j _ ↦ sum_nonneg fun c _ ↦ mul_nonneg (hp c) (Real.exp_pos _).le)
          fun j _ ↦ hmgf (h j)
    _ = Real.exp (gaussDistSq (seqVec σ b) s t * l ^ 2 / 2) := by
        rw [← Real.exp_sum, gaussDistSq_seqVec]
        congr 1
        simp only [h, dotProduct, mul_sum, sum_mul, sum_div]
        refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
        ring

/-- `seqProc` is centered. -/
private lemma integral_seqProc {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    {w : κ → ι → ℝ} {σ : ℝ}
    (hmgf : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (b : κ → ι → ℝ) (t : Fin N → κ) :
    ∫ ω, seqProc b w t ω ∂(weightMeasure fun ω : Fin N → κ ↦ ∏ j, p (ω j)) = 0 := by
  rw [integral_weightMeasure (fun ω ↦ prod_nonneg fun j _ ↦ hp (ω j)) (sum_prod_eq_one hp1)]
  simp only [seqProc, mul_sum, mul_left_comm _ (N : ℝ)⁻¹]
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  have := sum_prod_mul_apply hp1 j fun c ↦ b (t j) ⬝ᵥ w c
  rw [← mul_sum, this, sum_mul_dotProduct_eq_zero hp hp1 hmgf, mul_zero]

omit [MeasurableSpace (Fin N → κ)] [MeasurableSingletonClass (Fin N → κ)] in
/-- Some sequence `ω₀` is at most as far from the expected counts as a random one. -/
private lemma exists_le_sum_prod_mul [Nonempty κ] {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hp1 : ∑ c, p c = 1) (F : (Fin N → κ) → ℝ) :
    ∃ ω₀, F ω₀ ≤ ∑ ω : Fin N → κ, (∏ j, p (ω j)) * F ω := by
  obtain ⟨ω₀, -, h⟩ := exists_min_image univ F univ_nonempty
  refine ⟨ω₀, ?_⟩
  calc F ω₀ = ∑ ω : Fin N → κ, (∏ j, p (ω j)) * F ω₀ := by
        rw [← sum_mul, sum_prod_eq_one hp1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (h ω (mem_univ _)) (prod_nonneg fun j _ ↦ hp (ω j))

private instance [DecidableEq κ] (ω₀ : Fin N → κ) : Nonempty (seqOrbit ω₀) :=
  ⟨⟨ω₀, mem_image.2 ⟨1, mem_univ _, rfl⟩⟩⟩

omit [MeasurableSpace (Fin N → κ)] [MeasurableSingletonClass (Fin N → κ)] in
/-- Relabelling `ω` into the orbit of `ω₀` changes `seqProc` by at most `2 B / N` per changed
position. -/
private lemma sub_le_sup'_seqProc [DecidableEq κ] {b w : κ → ι → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ c d, |b c ⬝ᵥ w d| ≤ B) (ω₀ ω : Fin N → κ) :
    (N : ℝ)⁻¹ * ∑ j, b (ω j) ⬝ᵥ w (ω j) - 2 * B / N * ∑ c,
        |((univ.filter fun j ↦ ω₀ j = c).card : ℝ) - (univ.filter fun j ↦ ω j = c).card| ≤
      univ.sup' univ_nonempty fun t : seqOrbit ω₀ ↦ seqProc b w t.val ω := by
  obtain ⟨π, hπ⟩ := exists_perm_card_ne_le ω₀ ω
  refine le_sup'_of_le _ (mem_univ ⟨ω₀ ∘ π, mem_image.2 ⟨π, mem_univ _, rfl⟩⟩) ?_
  have hpt : ∀ j, b (ω j) ⬝ᵥ w (ω j) - 2 * B * (if ω₀ (π j) ≠ ω j then 1 else 0) ≤
      b (ω₀ (π j)) ⬝ᵥ w (ω j) := by
    intro j
    split_ifs with h
    · have h1 := abs_le.1 (hB (ω j) (ω j))
      have h2 := abs_le.1 (hB (ω₀ (π j)) (ω j))
      linarith
    · rw [not_not.1 h]
      linarith
  have hsum : ∑ j, b (ω j) ⬝ᵥ w (ω j) - 2 * B * (univ.filter fun j ↦ ω₀ (π j) ≠ ω j).card ≤
      ∑ j, b (ω₀ (π j)) ⬝ᵥ w (ω j) := by
    rw [card_filter]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun j _ ↦ hpt j
  have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 : (N : ℝ)⁻¹ * (2 * B * (univ.filter fun j ↦ ω₀ (π j) ≠ ω j).card) ≤
      2 * B / N * ∑ c,
        |((univ.filter fun j ↦ ω₀ j = c).card : ℝ) - (univ.filter fun j ↦ ω j = c).card| := by
    have := mul_le_mul_of_nonneg_left hπ (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * B) hN)
    calc (N : ℝ)⁻¹ * (2 * B * (univ.filter fun j ↦ ω₀ (π j) ≠ ω j).card)
        = 2 * B * (N : ℝ)⁻¹ * (univ.filter fun j ↦ ω₀ (π j) ≠ ω j).card := by ring
      _ ≤ _ := this
      _ = _ := by rw [div_eq_mul_inv]
  have h2 := mul_le_mul_of_nonneg_left hsum hN
  simp only [seqProc, Function.comp_apply]
  rw [mul_sub] at h2
  linarith

omit [MeasurableSpace (Fin N → κ)] [MeasurableSingletonClass (Fin N → κ)] in
/-- The intercepts: `∑_c p_c a_c ≤ N⁻¹ ∑ⱼ a_{ω₀ j} + (∑_c |a_c|) ∑_c |R_c - N p_c| / N`. -/
private lemma sum_mul_le_inv_mul_sum [DecidableEq κ] {p : κ → ℝ} (hN : 0 < N) (a : κ → ℝ)
    (ω₀ : Fin N → κ) :
    ∑ c, p c * a c ≤ (N : ℝ)⁻¹ * ∑ j, a (ω₀ j) +
      (∑ c, |a c|) * (∑ c, |((univ.filter fun j ↦ ω₀ j = c).card : ℝ) - N * p c|) / N := by
  set R : κ → ℝ := fun c ↦ ((univ.filter fun j ↦ ω₀ j = c).card : ℝ)
  set A := ∑ c, |a c|
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfib : ∑ j, a (ω₀ j) = ∑ c, R c * a c := by
    rw [← sum_fiberwise univ ω₀]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  have hc : ∀ c, p c * a c ≤ (N : ℝ)⁻¹ * (R c * a c) + A * |R c - N * p c| / N := by
    intro c
    have h1 : |a c| ≤ A := single_le_sum (fun d _ ↦ abs_nonneg (a d)) (mem_univ c)
    have h2 : (N * p c - R c) * a c ≤ |R c - N * p c| * A := by
      calc (N * p c - R c) * a c ≤ |(N * p c - R c) * a c| := le_abs_self _
        _ = |R c - N * p c| * |a c| := by rw [abs_mul, abs_sub_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have key : N * (p c * a c) ≤ R c * a c + A * |R c - N * p c| := by nlinarith [h2]
    calc p c * a c = (N : ℝ)⁻¹ * (N * (p c * a c)) := by field_simp
      _ ≤ (N : ℝ)⁻¹ * (R c * a c + A * |R c - N * p c|) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 hN'.le)
      _ = _ := by ring
  rw [hfib, mul_sum, mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun c _ ↦ hc c

omit [MeasurableSpace (Fin N → κ)] [MeasurableSingletonClass (Fin N → κ)] in
/-- The subgaussian side: `E max_{t ∈ T} X_t ≥ ∑_c p_c ⟨b_c, w_c⟩ - 4 B |κ| / √N`. -/
private lemma sum_sub_le_sum_sup'_seqProc [DecidableEq κ] {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hp1 : ∑ c, p c = 1) (hN : 0 < N) {b w : κ → ι → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ c d, |b c ⬝ᵥ w d| ≤ B) (ω₀ : Fin N → κ)
    (hω₀ : ∑ c, |((univ.filter fun j ↦ ω₀ j = c).card : ℝ) - N * p c| ≤ Fintype.card κ * √N) :
    ∑ c, p c * (b c ⬝ᵥ w c) - 4 * B * Fintype.card κ / √N ≤
      ∑ ω : Fin N → κ, (∏ j, p (ω j)) *
        univ.sup' univ_nonempty fun t : seqOrbit ω₀ ↦ seqProc b w t.val ω := by
  set R : (Fin N → κ) → κ → ℝ := fun ω c ↦ ((univ.filter fun j ↦ ω j = c).card : ℝ)
  have hq : ∀ ω : Fin N → κ, 0 ≤ ∏ j, p (ω j) := fun ω ↦ prod_nonneg fun j _ ↦ hp (ω j)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hE1 : ∑ ω : Fin N → κ, (∏ j, p (ω j)) * ((N : ℝ)⁻¹ * ∑ j, b (ω j) ⬝ᵥ w (ω j)) =
      ∑ c, p c * (b c ⬝ᵥ w c) := by
    simp only [mul_sum, mul_left_comm _ (N : ℝ)⁻¹]
    rw [sum_comm]
    have : ∀ j, ∑ ω : Fin N → κ, (N : ℝ)⁻¹ * ((∏ l, p (ω l)) * (b (ω j) ⬝ᵥ w (ω j))) =
        (N : ℝ)⁻¹ * ∑ c, p c * (b c ⬝ᵥ w c) := fun j ↦ by
      rw [← mul_sum, sum_prod_mul_apply hp1 j fun c ↦ b c ⬝ᵥ w c]
    simp_rw [this]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hN'.ne', one_mul]
  have hE2 : ∑ ω : Fin N → κ, (∏ j, p (ω j)) * ∑ c, |R ω₀ c - R ω c| ≤
      2 * Fintype.card κ * √N := by
    have h1 : ∀ ω, ∑ c, |R ω₀ c - R ω c| ≤
        ∑ c, |R ω₀ c - N * p c| + ∑ c, |R ω c - N * p c| := by
      intro ω
      rw [← sum_add_distrib]
      refine sum_le_sum fun c _ ↦ ?_
      rw [abs_sub_comm (R ω c)]
      exact abs_sub_le _ _ _
    calc _ ≤ ∑ ω : Fin N → κ, (∏ j, p (ω j)) *
          (∑ c, |R ω₀ c - N * p c| + ∑ c, |R ω c - N * p c|) :=
          sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h1 ω) (hq ω)
      _ = ∑ c, |R ω₀ c - N * p c| +
          ∑ c, ∑ ω : Fin N → κ, (∏ j, p (ω j)) * |R ω c - N * p c| := by
          simp only [mul_add, sum_add_distrib]
          rw [← sum_mul, sum_prod_eq_one hp1, one_mul]
          congr 1
          simp only [mul_sum]
          exact sum_comm
      _ ≤ Fintype.card κ * √N + ∑ _c : κ, √N :=
          add_le_add hω₀ (sum_le_sum fun c _ ↦ sum_prod_mul_abs_card_sub_le hp hp1 hN c)
      _ = 2 * Fintype.card κ * √N := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
  have hk : 0 ≤ 2 * B / N := by positivity
  calc ∑ c, p c * (b c ⬝ᵥ w c) - 4 * B * Fintype.card κ / √N
      = ∑ c, p c * (b c ⬝ᵥ w c) - 2 * B / N * (2 * Fintype.card κ * √N) := by
        congr 1
        calc 4 * B * Fintype.card κ / √N = 4 * B * Fintype.card κ * (1 / √N) := by ring
          _ = 4 * B * Fintype.card κ * (√N / N) := by rw [Real.sqrt_div_self']
          _ = _ := by ring
    _ ≤ ∑ c, p c * (b c ⬝ᵥ w c) -
        2 * B / N * ∑ ω : Fin N → κ, (∏ j, p (ω j)) * ∑ c, |R ω₀ c - R ω c| := by
        gcongr
    _ = ∑ ω : Fin N → κ, (∏ j, p (ω j)) * ((N : ℝ)⁻¹ * ∑ j, b (ω j) ⬝ᵥ w (ω j) -
        2 * B / N * ∑ c, |R ω₀ c - R ω c|) := by
        rw [← hE1, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun ω _ ↦ by ring
    _ ≤ _ := sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (sub_le_sup'_seqProc hB0 hB ω₀ ω) (hq ω)

omit [MeasurableSpace (Fin N → κ)] [MeasurableSingletonClass (Fin N → κ)] in
/-- The Gaussian side: every sequence of the orbit has the intercept `N⁻¹ ∑ⱼ a_{ω₀ j}`, and
splitting the Gaussian vector into its `N` blocks gives
`N⁻¹ ∑ⱼ a_{ω₀ j} + 384 E max_T G ≤ E max_c (a_c + 384 σ ⟨b_c, g⟩)`. -/
private lemma inv_mul_sum_add_le_integral_sup' [DecidableEq κ] [Nonempty κ] (hN : 0 < N)
    (ω₀ : Fin N → κ) (a : κ → ℝ) (b : κ → ι → ℝ) (σ : ℝ) :
    (N : ℝ)⁻¹ * ∑ j, a (ω₀ j) + 384 * expMax (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val) univ ≤
      ∫ g, univ.sup' univ_nonempty (fun c ↦ a c + 384 * σ * (b c ⬝ᵥ g)) ∂gaussianPi ι := by
  set F : (ι → ℝ) → ℝ := fun x ↦ univ.sup' univ_nonempty fun c ↦ a c + 384 * σ * (b c ⬝ᵥ x)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hF : Integrable F (gaussianPi ι) := by
    simpa only [smul_dotProduct, smul_eq_mul] using
      integrable_sup' univ univ_nonempty a fun c ↦ (384 * σ) • b c
  have hblock : ∀ j : Fin N, ∫ g, F (fun i ↦ g (j, i)) ∂gaussianPi (Fin N × ι) =
      ∫ x, F x ∂gaussianPi ι := fun j ↦
    integral_comp_of_measurePreserving (measurePreserving_row_gaussianPi j)
      hF.aestronglyMeasurable
  have hblocki : ∀ j : Fin N,
      Integrable (fun g ↦ F (fun i ↦ g (j, i))) (gaussianPi (Fin N × ι)) :=
    fun j ↦ (measurePreserving_row_gaussianPi j).integrable_comp_of_integrable hF
  have hG : Integrable (fun g ↦ univ.sup' univ_nonempty fun t : seqOrbit ω₀ ↦
      seqVec σ b t.val ⬝ᵥ g) (gaussianPi (Fin N × ι)) := by
    simpa only [zero_add] using
      integrable_sup' univ univ_nonempty (fun _ ↦ 0) fun t : seqOrbit ω₀ ↦ seqVec σ b t.val
  have hpt : ∀ g : Fin N × ι → ℝ, (N : ℝ)⁻¹ * ∑ j, a (ω₀ j) + 384 * univ.sup' univ_nonempty
      (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val ⬝ᵥ g) ≤ (N : ℝ)⁻¹ * ∑ j, F (fun i ↦ g (j, i)) := by
    intro g
    obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' univ_nonempty
      fun t : seqOrbit ω₀ ↦ seqVec σ b t.val ⬝ᵥ g
    obtain ⟨π, -, hπ⟩ := mem_image.1 t.property
    have ha : ∑ j, a (ω₀ j) = ∑ j, a (t.val j) := by
      rw [← hπ]
      exact (Equiv.sum_comp π fun j ↦ a (ω₀ j)).symm
    have hdot : seqVec σ b t.val ⬝ᵥ g = (N : ℝ)⁻¹ * ∑ j, σ * (b (t.val j) ⬝ᵥ fun i ↦ g (j, i)) := by
      simp only [dotProduct, seqVec, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
      ring
    calc _ = (N : ℝ)⁻¹ * ∑ j, (a (t.val j) + 384 * σ * (b (t.val j) ⬝ᵥ fun i ↦ g (j, i))) := by
          rw [ht, ha, hdot, sum_add_distrib, mul_add]
          congr 1
          simp only [mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦
          le_sup' (fun c ↦ a c + 384 * σ * (b c ⬝ᵥ fun i ↦ g (j, i))) (mem_univ (t.val j)))
          (inv_nonneg.2 hN'.le)
  have hexp : expMax (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val) univ = ∫ g, univ.sup' univ_nonempty
      (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val ⬝ᵥ g) ∂gaussianPi (Fin N × ι) := by
    simp only [expMax, univ_nonempty, ↓reduceDIte]
  rw [hexp]
  calc (N : ℝ)⁻¹ * ∑ j, a (ω₀ j) + 384 * ∫ g, univ.sup' univ_nonempty
        (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val ⬝ᵥ g) ∂gaussianPi (Fin N × ι)
      = ∫ g, ((N : ℝ)⁻¹ * ∑ j, a (ω₀ j) + 384 * univ.sup' univ_nonempty
        (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val ⬝ᵥ g)) ∂gaussianPi (Fin N × ι) := by
        rw [integral_add (integrable_const _) (hG.const_mul _), integral_const,
          integral_const_mul]
        simp
    _ ≤ ∫ g, (N : ℝ)⁻¹ * ∑ j, F (fun i ↦ g (j, i)) ∂gaussianPi (Fin N × ι) :=
        integral_mono ((integrable_const _).add (hG.const_mul _))
          ((integrable_finsetSum _ fun j _ ↦ hblocki j).const_mul _) hpt
    _ = ∫ x, F x ∂gaussianPi ι := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hblocki j]
        simp_rw [hblock]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN'.ne', one_mul]

end Process

/-- **The finite comparison with `N` copies**, up to an error `C / √N`. -/
private lemma sum_mul_le_integral_sup'_add {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {w : κ → ι → ℝ} {σ : ℝ}
    (hmgf : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (a : κ → ℝ) (b : κ → ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ c, p c * (a c + b c ⬝ᵥ w c) ≤
      ∫ g, univ.sup' univ_nonempty (fun c ↦ a c + 384 * σ * (b c ⬝ᵥ g)) ∂gaussianPi ι +
        (∑ c, |a c| + 4 * ∑ c, ∑ d, |b c ⬝ᵥ w d|) * Fintype.card κ / √N := by
  classical
  set A := ∑ c, |a c|
  set B := ∑ c, ∑ d, |b c ⬝ᵥ w d|
  have hB : ∀ c d, |b c ⬝ᵥ w d| ≤ B := fun c d ↦
    (single_le_sum (fun d _ ↦ abs_nonneg _) (mem_univ d)).trans
      (single_le_sum (f := fun c ↦ ∑ d, |b c ⬝ᵥ w d|)
        (fun c _ ↦ sum_nonneg fun d _ ↦ abs_nonneg _) (mem_univ c))
  have hA0 : 0 ≤ A := sum_nonneg fun c _ ↦ abs_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun c _ ↦ sum_nonneg fun d _ ↦ abs_nonneg _
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : ∀ ω : Fin N → κ, 0 ≤ ∏ j, p (ω j) := fun ω ↦ prod_nonneg fun j _ ↦ hp (ω j)
  obtain ⟨ω₀, hω₀⟩ := exists_le_sum_prod_mul (N := N) hp hp1
    fun ω ↦ ∑ c, |((univ.filter fun j ↦ ω j = c).card : ℝ) - N * p c|
  have hω₀' : ∑ c, |((univ.filter fun j ↦ ω₀ j = c).card : ℝ) - N * p c| ≤
      Fintype.card κ * √N := by
    refine hω₀.trans ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    calc _ ≤ ∑ _c : κ, √(N : ℝ) :=
          sum_le_sum fun c _ ↦ sum_prod_mul_abs_card_sub_le hp hp1 hN c
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  let _ : MeasurableSpace (Fin N → κ) := ⊤
  have := isProbabilityMeasure_weightMeasure hq (sum_prod_eq_one hp1)
  have h41 := integral_sup'_le_of_transitive (fun t : seqOrbit ω₀ ↦ seqVec σ b t.val)
    (seqOrbit_transitive ω₀ σ b) (fun t ω ↦ seqProc b w t.val ω)
    (μ := weightMeasure fun ω : Fin N → κ ↦ ∏ j, p (ω j)) (fun t ↦ .of_finite)
    (fun t ↦ integral_seqProc hp hp1 hmgf b t.val)
    (fun s t ↦ hasSubgaussianMGF_seqProc hp hp1 hmgf b s.val t.val)
  rw [integral_weightMeasure hq (sum_prod_eq_one hp1)] at h41
  have hL := sum_sub_le_sum_sup'_seqProc hp hp1 hN hB0 hB ω₀ hω₀'
  have hU := inv_mul_sum_add_le_integral_sup' hN ω₀ a b σ
  have hI := sum_mul_le_inv_mul_sum (p := p) hN a ω₀
  have hI' : A * (∑ c, |((univ.filter fun j ↦ ω₀ j = c).card : ℝ) - N * p c|) / N ≤
      A * Fintype.card κ / √N := by
    calc _ ≤ A * (Fintype.card κ * √N) / N := by gcongr
      _ = A * Fintype.card κ * (√N / N) := by ring
      _ = _ := by
        rw [Real.sqrt_div_self']
        ring
  have he : (A + 4 * B) * Fintype.card κ / √N =
      A * Fintype.card κ / √N + 4 * B * Fintype.card κ / √N := by ring
  simp only [mul_add, sum_add_distrib]
  linarith

/-- **Finite comparison of subgaussian and Gaussian vectors**: if the finite random vector with
values `w c` of probabilities `p c` has moment generating function at most `e^{σ² ‖h‖² / 2}`,
then `∑_c p_c (a_c + ⟨b_c, w_c⟩) ≤ E max_c (a_c + 384 σ ⟨b_c, g⟩)` for `g ~ N(0, 1)^ι`. -/
theorem sum_mul_le_integral_sup'_of_mgf_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (p : κ → ℝ) (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) (w : κ → ι → ℝ) {σ : ℝ}
    (hmgf : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (a : κ → ℝ) (b : κ → ι → ℝ) :
    ∑ c, p c * (a c + b c ⬝ᵥ w c) ≤
      ∫ g, univ.sup' univ_nonempty (fun c ↦ a c + 384 * σ * (b c ⬝ᵥ g)) ∂gaussianPi ι := by
  set C := (∑ c, |a c| + 4 * ∑ c, ∑ d, |b c ⬝ᵥ w d|) * Fintype.card κ
  have hC : 0 ≤ C := by positivity
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set N := ⌈(C / ε) ^ 2⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hlt : C / ε < √N := by
    rw [Real.lt_sqrt (by positivity)]
    calc (C / ε) ^ 2 ≤ ⌈(C / ε) ^ 2⌉₊ := Nat.le_ceil _
      _ < N := by
        simp only [N]
        push_cast
        linarith
  have hCN : C / √N < ε := by
    rw [div_lt_iff₀ hs]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  have := sum_mul_le_integral_sup'_add hp hp1 hmgf a b hN
  linarith

/-! ### Reduction of the affine comparison to the finite one -/

section Partition

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]

/-- The partition of `Ω` according to the first index maximizing `f c ω`. -/
private lemma exists_partition_sup' [Nonempty κ] (f : κ → Ω → ℝ) (hf : ∀ c, Measurable (f c)) :
    ∃ A : κ → Set Ω, (∀ c, MeasurableSet (A c)) ∧
      (∀ c, ∀ ω ∈ A c, univ.sup' univ_nonempty (fun d ↦ f d ω) = f c ω) ∧
      (∀ ω, ∃ c, ω ∈ A c) ∧ ∀ ω c d, ω ∈ A c → ω ∈ A d → c = d := by
  set e := Fintype.equivFin κ
  set M : Ω → ℝ := fun ω ↦ univ.sup' univ_nonempty fun d ↦ f d ω
  have hM : Measurable M := by
    have := Finset.measurable_sup' (univ_nonempty (α := κ)) fun c _ ↦ hf c
    convert this using 1
    ext ω
    simp [M, Finset.sup'_apply]
  refine ⟨fun c ↦ {ω | f c ω = M ω} ∩ {ω | ∀ d, e d < e c → f d ω < M ω}, fun c ↦ ?_,
    fun c ω hω ↦ hω.1.symm, fun ω ↦ ?_, fun ω c d hc hd ↦ ?_⟩
  · refine (measurableSet_eq_fun (hf c) hM).inter ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun d ↦ ?_
    by_cases h : e d < e c
    · simpa [h] using measurableSet_lt (hf d) hM
    · simp [h]
  · obtain ⟨c₀, -, hc₀⟩ := exists_mem_eq_sup' univ_nonempty fun d ↦ f d ω
    obtain ⟨c, hc, hmin⟩ := exists_min_image (univ.filter fun d ↦ f d ω = M ω) e
      ⟨c₀, mem_filter.2 ⟨mem_univ _, hc₀.symm⟩⟩
    refine ⟨c, (mem_filter.1 hc).2, fun d hd ↦ ?_⟩
    refine (le_sup' (fun d ↦ f d ω) (mem_univ d)).lt_of_ne fun hdM ↦ ?_
    exact (hmin d (mem_filter.2 ⟨mem_univ _, hdM⟩)).not_gt hd
  · by_contra hcd
    rcases lt_or_gt_of_ne (e.injective.ne hcd) with h | h
    · exact (hd.2 c h).ne hc.1
    · exact (hc.2 d h).ne hd.1

/-- Integrals over a measurable partition add up. -/
private lemma sum_setIntegral_eq {μ : Measure Ω} {A : κ → Set Ω} (hA : ∀ c, MeasurableSet (A c))
    (hcov : ∀ ω, ∃ c, ω ∈ A c) (hdisj : ∀ ω c d, ω ∈ A c → ω ∈ A d → c = d) {g : Ω → ℝ}
    (hg : Integrable g μ) : ∑ c, ∫ ω in A c, g ω ∂μ = ∫ ω, g ω ∂μ := by
  classical
  simp_rw [← integral_indicator (hA _)]
  rw [← integral_finsetSum _ fun c _ ↦ hg.indicator (hA c)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨c, hc⟩ := hcov ω
  simp only
  rw [sum_eq_single c (fun d _ hd ↦ Set.indicator_of_notMem (fun h ↦ hd (hdisj ω d c h hc)) _)
    (by simp), Set.indicator_of_mem hc]

/-- **Jensen on a piece**: `μ(A) e^m ≤ ∫_A e^{⟨h, W⟩}` when `∫_A ⟨h, W⟩ = μ(A) m`. -/
private lemma measureReal_mul_exp_le_setIntegral {ι : Type*} [Fintype ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ι → ℝ} {A : Set Ω} (h : ι → ℝ) {m : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (h ⬝ᵥ W ω)) μ)
    (hdot : Integrable (fun ω ↦ h ⬝ᵥ W ω) μ) (hm : ∫ ω in A, h ⬝ᵥ W ω ∂μ = μ.real A * m) :
    μ.real A * Real.exp m ≤ ∫ ω in A, Real.exp (h ⬝ᵥ W ω) ∂μ := by
  calc μ.real A * Real.exp m =
        ∫ ω in A, (Real.exp m * (1 - m) + Real.exp m * (h ⬝ᵥ W ω)) ∂μ := by
        rw [integral_add (integrable_const _) (hdot.const_mul _).integrableOn, setIntegral_const,
          integral_const_mul, hm, smul_eq_mul]
        ring
    _ ≤ _ := setIntegral_mono ((integrable_const _).add (hdot.const_mul _).integrableOn)
        hint.integrableOn fun ω ↦ by
          have h1 := Real.add_one_le_exp (h ⬝ᵥ W ω - m)
          have h2 : Real.exp m * Real.exp (h ⬝ᵥ W ω - m) = Real.exp (h ⬝ᵥ W ω) := by
            rw [← Real.exp_add]
            ring_nf
          calc Real.exp m * (1 - m) + Real.exp m * (h ⬝ᵥ W ω) =
                Real.exp m * (h ⬝ᵥ W ω - m + 1) := by ring
            _ ≤ Real.exp m * Real.exp (h ⬝ᵥ W ω - m) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
            _ = _ := h2

end Partition

/-- Affine functions of a random vector with exponential moments are integrable. -/
private lemma integrable_dotProduct_of_integrable_exp {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {W : Ω → ι → ℝ} (hW : Measurable W)
    (hint : ∀ h : ι → ℝ, Integrable (fun ω ↦ Real.exp (h ⬝ᵥ W ω)) μ) (v : ι → ℝ) :
    Integrable (fun ω ↦ v ⬝ᵥ W ω) μ := by
  refine Integrable.mono' ((hint v).add (hint (-v)))
    (by fun_prop : Measurable fun ω ↦ v ⬝ᵥ W ω).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, neg_dotProduct, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [Real.add_one_le_exp (-(v ⬝ᵥ W ω)), Real.exp_pos (v ⬝ᵥ W ω)],
    by linarith [Real.add_one_le_exp (v ⬝ᵥ W ω), Real.exp_pos (-(v ⬝ᵥ W ω))]⟩

/-- **Comparison of subgaussian and Gaussian vectors**: for a random vector `W` with
`E e^{⟨h, W⟩} ≤ e^{σ² ‖h‖² / 2}` and finitely many affine functions,
`E max_c (a_c + ⟨b_c, W⟩) ≤ E max_c (a_c + 384 σ ⟨b_c, g⟩)` for `g ~ N(0, 1)^ι`. -/
theorem integral_sup'_le_of_mgf_le {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [Nonempty κ] {W : Ω → ι → ℝ}
    (hW : Measurable W) {σ : ℝ}
    (hint : ∀ h : ι → ℝ, Integrable (fun ω ↦ Real.exp (h ⬝ᵥ W ω)) μ)
    (hmgf : ∀ h : ι → ℝ, ∫ ω, Real.exp (h ⬝ᵥ W ω) ∂μ ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    (a : κ → ℝ) (b : κ → ι → ℝ) :
    ∫ ω, univ.sup' univ_nonempty (fun c ↦ a c + b c ⬝ᵥ W ω) ∂μ ≤
      ∫ g, univ.sup' univ_nonempty (fun c ↦ a c + 384 * σ * (b c ⬝ᵥ g)) ∂gaussianPi ι := by
  classical
  have hdot : ∀ v : ι → ℝ, Integrable (fun ω ↦ v ⬝ᵥ W ω) μ :=
    integrable_dotProduct_of_integrable_exp hW hint
  have hWi : ∀ i, Integrable (fun ω ↦ W ω i) μ := fun i ↦ by
    simpa only [single_dotProduct, one_mul] using hdot (Pi.single i 1)
  have hfm : ∀ c, Measurable fun ω ↦ a c + b c ⬝ᵥ W ω := fun c ↦ by fun_prop
  obtain ⟨A, hA, hAmax, hcov, hdisj⟩ := exists_partition_sup' _ hfm
  set p : κ → ℝ := fun c ↦ μ.real (A c)
  set w : κ → ι → ℝ := fun c i ↦ (∫ ω in A c, W ω i ∂μ) / p c
  have hw : ∀ c i, ∫ ω in A c, W ω i ∂μ = p c * w c i := by
    intro c i
    by_cases hpc : p c = 0
    · rw [hpc, zero_mul]
      exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 hpc)
    · simp only [w]
      field_simp
  have hsetdot : ∀ c (v : ι → ℝ), ∫ ω in A c, v ⬝ᵥ W ω ∂μ = p c * (v ⬝ᵥ w c) := by
    intro c v
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ ((hWi i).const_mul _).integrableOn, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hw]
    ring
  have hp1 : ∑ c, p c = 1 := by
    simpa [p] using sum_setIntegral_eq hA hcov hdisj (integrable_const (1 : ℝ) (μ := μ))
  have hmgf' : ∀ h : ι → ℝ, ∑ c, p c * Real.exp (h ⬝ᵥ w c) ≤
      Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2) := by
    intro h
    calc _ ≤ ∑ c, ∫ ω in A c, Real.exp (h ⬝ᵥ W ω) ∂μ := sum_le_sum fun c _ ↦
          measureReal_mul_exp_le_setIntegral h (hint h) (hdot h) (hsetdot c h)
      _ = _ := sum_setIntegral_eq hA hcov hdisj (hint h)
      _ ≤ _ := hmgf h
  have hMint : Integrable (fun ω ↦ univ.sup' univ_nonempty fun c ↦ a c + b c ⬝ᵥ W ω) μ :=
    integrable_finset_sup' _ fun c _ ↦ (integrable_const _).add (hdot (b c))
  rw [← sum_setIntegral_eq hA hcov hdisj hMint]
  calc _ = ∑ c, p c * (a c + b c ⬝ᵥ w c) := by
        refine sum_congr rfl fun c _ ↦ ?_
        rw [setIntegral_congr_fun (hA c) fun ω hω ↦ hAmax c ω hω,
          integral_add (integrable_const _) (hdot (b c)).integrableOn, setIntegral_const,
          hsetdot, smul_eq_mul]
        ring
    _ ≤ _ := sum_mul_le_integral_sup'_of_mgf_le p (fun c ↦ measureReal_nonneg) hp1 w hmgf' a b

/-! ### Convex functions -/

/-- A linear functional on `ℝ^ι` is the dot product with its values on the standard basis. -/
private lemma continuousLinearMap_apply_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) : l x = (fun i ↦ l (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

open Filter Topology in
/-- **Convex comparison of subgaussian and Gaussian vectors**: for a random vector `W` with
`E e^{⟨h, W⟩} ≤ e^{σ² ‖h‖² / 2}` and a convex function `φ` with `φ(W)` and `φ(384 σ g)`
integrable, `E φ(W) ≤ E φ(384 σ g)` for `g ~ N(0, 1)^ι`. -/
theorem integral_comp_le_of_convexOn_of_mgf_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] {W : Ω → ι → ℝ} (hW : Measurable W)
    {σ : ℝ} (hint : ∀ h : ι → ℝ, Integrable (fun ω ↦ Real.exp (h ⬝ᵥ W ω)) μ)
    (hmgf : ∀ h : ι → ℝ, ∫ ω, Real.exp (h ⬝ᵥ W ω) ∂μ ≤ Real.exp (σ ^ 2 * (h ⬝ᵥ h) / 2))
    {φ : (ι → ℝ) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hφW : Integrable (fun ω ↦ φ (W ω)) μ)
    (hφg : Integrable (fun g ↦ φ ((384 * σ) • g)) (gaussianPi ι)) :
    ∫ ω, φ (W ω) ∂μ ≤ ∫ g, φ ((384 * σ) • g) ∂gaussianPi ι := by
  classical
  obtain ⟨l, c, hle, hsup⟩ :=
    hφ.real_univ_sSup_of_nat_affine_eq hφ.locallyLipschitz.continuous.lowerSemicontinuous
  set b : ℕ → ι → ℝ := fun k i ↦ l k (Pi.single i 1)
  have hl : ∀ k x, c k + b k ⬝ᵥ x ≤ φ x := fun k x ↦ by
    have := hle k x
    simp only [Pi.add_apply, Function.const_apply,
      continuousLinearMap_apply_eq_dotProduct (l k) x] at this
    linarith
  have hφx : ∀ x, φ x = ⨆ k, (c k + b k ⬝ᵥ x) := fun x ↦ by
    have := congrFun hsup x
    simp only [iSup_apply, Pi.add_apply, Function.const_apply,
      continuousLinearMap_apply_eq_dotProduct _ x] at this
    rw [← this]
    exact iSup_congr fun k ↦ add_comm _ _
  set A : ℕ → (ι → ℝ) → ℝ := fun M x ↦
    univ.sup' univ_nonempty fun k : Fin (M + 1) ↦ c k + b k ⬝ᵥ x
  have hmono : ∀ x, Monotone fun M ↦ A M x := fun x M N hMN ↦
    sup'_le _ _ fun k _ ↦ le_sup'_of_le _ (mem_univ (Fin.castLE (by omega) k)) le_rfl
  have hlim : ∀ x, Tendsto (fun M ↦ A M x) atTop (𝓝 (φ x)) := by
    intro x
    refine tendsto_atTop_isLUB (hmono x) ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨M, rfl⟩
      exact sup'_le _ _ fun k _ ↦ hl k x
    · rw [hφx x]
      exact ciSup_le fun k ↦ (le_sup' (fun j : Fin (k + 1) ↦ c j + b j ⬝ᵥ x)
        (mem_univ (Fin.last k))).trans (hu ⟨k, rfl⟩)
  have hdot := integrable_dotProduct_of_integrable_exp hW hint
  have hAint : ∀ M, Integrable (fun ω ↦ A M (W ω)) μ := fun M ↦
    integrable_finset_sup' _ fun k _ ↦ (integrable_const _).add (hdot _)
  have hbound : ∀ M, ∫ ω, A M (W ω) ∂μ ≤ ∫ g, φ ((384 * σ) • g) ∂gaussianPi ι := by
    intro M
    have hG : Integrable (fun g ↦ univ.sup' univ_nonempty fun k : Fin (M + 1) ↦
        c k + 384 * σ * (b k ⬝ᵥ g)) (gaussianPi ι) := by
      simpa only [smul_dotProduct, smul_eq_mul] using integrable_sup' univ univ_nonempty
        (fun k : Fin (M + 1) ↦ c k) fun k ↦ (384 * σ) • b k
    refine (integral_sup'_le_of_mgf_le hW hint hmgf (fun k : Fin (M + 1) ↦ c k)
      fun k ↦ b k).trans (integral_mono hG hφg fun g ↦ sup'_le _ _ fun k _ ↦ ?_)
    have := hl k ((384 * σ) • g)
    rwa [dotProduct_smul, smul_eq_mul] at this
  exact le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hAint hφW
    (ae_of_all _ fun ω ↦ hmono (W ω)) (ae_of_all _ fun ω ↦ hlim (W ω))) hbound

end ProbabilityTheory
