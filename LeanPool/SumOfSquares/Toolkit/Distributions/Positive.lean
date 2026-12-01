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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Basic
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic
public import LeanPool.SumOfSquares.Toolkit.Inequalities.PowerMean
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Positive moment functionals

Let `X = (Xᵢ)_{i ∈ ι}` be a random vector given by its moments `E[X^β] = M β`
(`SoS.momentExpect`) that is positive on squares of degree at most `t`: `E[p²] ≥ 0` for real
polynomials `p` of degree at most `t`. Then `(p, q) ↦ E[p q]` is a positive semidefinite form in
the real coefficients of `p` and `q`, so at coefficients that are polynomials in indeterminates `a`
its squares are sums of squares in `a`.

## Main results

* `SoS.isSumSq_momentExpect_sq`: `E[F²]` is a sum of squares in `a`, for `F` of degree at most `t`
  in `x` with coefficients in `ℝ[a]`.
* `SoS.isSumSq_momentExpect_mul_sub_sq`: the Cauchy–Schwarz inequality, `E[F²] E[G²] - E[F G]²`
  is a sum of squares in `a`.
* `SoS.abs_moment_add_le`: `|M(β + γ)| ≤ (M(2β) + M(2γ)) / 2` for `|β|, |γ| ≤ t`, and
  `SoS.momentExpect_nonneg_of_isSumSq`: `E[p] ≥ 0` for a real sum of squares `p` of degree at most
  `2t`; at polynomial coefficients, `E[F]` is a sum of squares in `a` for a sum of squares `F` of
  degree at most `2t` in `x` (`SoS.isSumSq_momentExpect_of_isSumSq`).
* `SoS.momentExpect_sum_sq_pow_le`: the power mean `E[‖X‖^{2t}] ≤ n^{t-1} ∑ᵢ E[Xᵢ^{2t}]`,
  `n = |ι|`, and `SoS.abs_moment_le_momentExpect_one_add_sum_X_sq_pow`: every moment of degree
  at most `2t` has `|M β| ≤ E[(1 + ‖X‖²)^t]`.
* The size of `E⟨a, X⟩^{2t}` (`SoS.pairing`): `E⟨a, X⟩^r` has degree at most `r` in `a`
  (`SoS.totalDegree_momentExpect_pairing_pow_le`), `‖E⟨a, X⟩^{2t}‖₁ ≤ n^t E[‖X‖^{2t}]`
  (`SoS.coeffNorm1_momentExpect_pairing_pow_le_momentExpect`), and `‖E⟨a, X⟩^{2t}‖₁ ≤ K n^{2t}`
  when `E[Xᵢ^{2t}] ≤ K` for every `i` (`SoS.coeffNorm1_momentExpect_pairing_pow_le`).

## Proof sketch

For `F = ∑_{β ∈ S} F_β x^β` and `G = ∑_{β ∈ S} G_β x^β`, `E[F G] = ∑_{β, γ} E[x^β x^γ] F_β G_γ`,
and the kernel `E[x^β x^γ]` is positive semidefinite by positivity on `(∑_β c_β x^β)²`; a Gram
factorization gives the sums of squares (`SoS.isSumSq_kernel`, `SoS.isSumSq_kernel_mul_sub_sq`). By
the multinomial theorem, `E⟨a, X⟩^{2t} = ∑_{|γ| = |δ| = t} M(γ + δ) t!/γ! t!/δ! a^{γ+δ}`, and
`|M(γ + δ)| ≤ (M(2γ) + M(2δ)) / 2` by positivity on `(x^γ ± x^δ)²`, so
`‖E⟨a, X⟩^{2t}‖₁ ≤ n^t E[‖X‖^{2t}]`, which the power mean bounds.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι σ : Type*}

/-- `E[(∑ₐ uₐ fₐ)(∑_b v_b g_b)] = ∑ₐ ∑_b E[fₐ g_b] uₐ v_b` for real polynomials `fₐ`, `g_b` and
coefficients `uₐ`, `v_b`. -/
theorem momentExpect_sum_mul_sum {κ R : Type*} [Fintype κ] [CommRing R] [Algebra ℝ R]
    (M : (ι →₀ ℕ) → ℝ) (f g : κ → MvPolynomial ι ℝ) (u v : κ → R) :
    momentExpect M ((∑ a, C (u a) * (f a).map (algebraMap ℝ R)) *
      ∑ b, C (v b) * (g b).map (algebraMap ℝ R)) =
      ∑ a, ∑ b, algebraMap ℝ R (momentExpect M (f a * g b)) * (u a * v b) := by
  rw [sum_mul_sum, momentExpect_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [momentExpect_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have e : C (u a) * (f a).map (algebraMap ℝ R) * (C (v b) * (g b).map (algebraMap ℝ R)) =
      C (u a * v b) * (f a * g b).map (algebraMap ℝ R) := by
    simp only [map_mul]
    ring
  rw [e, momentExpect_C_mul, momentExpect_map, mul_comm]

variable {M : (ι →₀ ℕ) → ℝ} {t : ℕ}

/-! ### Positivity at polynomial coefficients -/

/-- The kernel `E[x^β x^γ]` on monomials `β, γ ∈ S` of degree at most `t` is symmetric and
positive semidefinite, and `E[P Q] = ∑_{β, γ} E[x^β x^γ] P_β Q_γ` for `P`, `Q` supported in `S`. -/
private theorem exists_kernel
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {S : Finset (ι →₀ ℕ)} (hS : ∀ β ∈ S, β.degree ≤ t) :
    ∃ K : S → S → ℝ, (∀ a b, K a b = K b a) ∧ (∀ x : S → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) ∧
      ∀ P Q : MvPolynomial ι (MvPolynomial σ ℝ), P.support ⊆ S → Q.support ⊆ S →
        momentExpect M (P * Q) = ∑ a, ∑ b, C (K a b) * (P.coeff a * Q.coeff b) := by
  refine ⟨fun a b ↦ momentExpect M (monomial (a : ι →₀ ℕ) (1 : ℝ) * monomial (b : ι →₀ ℕ) 1),
    fun a b ↦ by simp only [mul_comm], fun x ↦ ?_, fun P Q hP hQ ↦ ?_⟩
  · have e := momentExpect_sum_mul_sum M (fun β : S ↦ monomial (β : ι →₀ ℕ) (1 : ℝ))
      (fun β : S ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) x x
    simp only [Algebra.algebraMap_self, map_id, RingHom.id_apply] at e
    rw [← e, ← sq]
    exact hpos _ (totalDegree_sum_C_mul_monomial_le hS x)
  · conv_lhs => rw [eq_sum_C_coeff_mul_map_monomial (R := ℝ) hP,
      eq_sum_C_coeff_mul_map_monomial (R := ℝ) hQ]
    rw [momentExpect_sum_mul_sum, algebraMap_eq]

/-- **Positivity at polynomial coefficients**: for `F` of degree at most `t` in `x` with
coefficients that are polynomials in indeterminates `a`, `E[F²]` is a sum of squares in `a`. -/
theorem isSumSq_momentExpect_sq
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : F.totalDegree ≤ t) :
    IsSumSq (momentExpect M (F ^ 2)) := by
  obtain ⟨K, hK, hN, e⟩ := exists_kernel (σ := σ) hpos (S := F.support)
    fun _ hβ ↦ (le_totalDegree hβ).trans hF
  rw [sq, e F F subset_rfl subset_rfl]
  exact isSumSq_kernel hK hN _

/-- **The Cauchy–Schwarz inequality at polynomial coefficients**: for `F`, `G` of degree at most
`t` in `x` with coefficients that are polynomials in indeterminates `a`,
`E[F²] E[G²] - E[F G]²` is a sum of squares in `a`. -/
theorem isSumSq_momentExpect_mul_sub_sq
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {F G : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : F.totalDegree ≤ t) (hG : G.totalDegree ≤ t) :
    IsSumSq (momentExpect M (F ^ 2) * momentExpect M (G ^ 2) - momentExpect M (F * G) ^ 2) := by
  classical
  obtain ⟨K, hK, hN, e⟩ := exists_kernel (σ := σ) hpos (S := F.support ∪ G.support)
    fun _ hβ ↦ (mem_union.1 hβ).elim (fun h ↦ (le_totalDegree h).trans hF)
      fun h ↦ (le_totalDegree h).trans hG
  have hFS : F.support ⊆ F.support ∪ G.support := subset_union_left
  have hGS : G.support ⊆ F.support ∪ G.support := subset_union_right
  rw [sq F, sq G, e F F hFS hFS, e G G hGS hGS, e F G hFS hGS]
  exact isSumSq_kernel_mul_sub_sq hK hN _ _

/-- `|M(β + γ)| ≤ (M(2β) + M(2γ)) / 2` for `|β|, |γ| ≤ t`, from `E[(x^β ± x^γ)²] ≥ 0`. -/
theorem abs_moment_add_le
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {β γ : ι →₀ ℕ} (hβ : β.degree ≤ t) (hγ : γ.degree ≤ t) :
    |M (β + γ)| ≤ (M (β + β) + M (γ + γ)) / 2 := by
  have hβ' : (monomial β (1 : ℝ)).totalDegree ≤ t := by rwa [totalDegree_monomial_one]
  have hγ' : (monomial γ (1 : ℝ)).totalDegree ≤ t := by rwa [totalDegree_monomial_one]
  have h2 : (C 2 : MvPolynomial ι ℝ) = 2 := map_ofNat C 2
  have hp := hpos _ ((totalDegree_add_le_of_le hβ' hγ').trans_eq (max_self t))
  have hm := hpos _ ((totalDegree_sub_le_of_le hβ' hγ').trans_eq (max_self t))
  rw [show (monomial β (1 : ℝ) + monomial γ 1) ^ 2 = monomial β 1 * monomial β 1 +
    C 2 * (monomial β 1 * monomial γ 1) + monomial γ 1 * monomial γ 1 by rw [h2]; ring] at hp
  rw [show (monomial β (1 : ℝ) - monomial γ 1) ^ 2 = monomial β 1 * monomial β 1 -
    C 2 * (monomial β 1 * monomial γ 1) + monomial γ 1 * monomial γ 1 by rw [h2]; ring] at hm
  simp only [monomial_mul_monomial, mul_one, momentExpect_add, momentExpect_sub, momentExpect_C_mul,
    momentExpect_monomial, smul_eq_mul] at hp hm
  rw [abs_le]
  constructor <;> linarith

/-- `E[p] ≥ 0` for a real sum of squares `p` of degree at most `2t`. -/
theorem momentExpect_nonneg_of_isSumSq
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {p : MvPolynomial ι ℝ} (hp : IsSumSq p) (hdeg : p.totalDegree ≤ 2 * t) :
    0 ≤ momentExpect M p := by
  obtain ⟨L, rfl, hL⟩ := IsSumSq.exists_list_of_totalDegree_le hp hdeg
  have e := map_list_sum (AddMonoidHom.mk' (momentExpect (R := ℝ) M) (momentExpect_add M))
    (L.map fun q ↦ q * q)
  simp only [AddMonoidHom.mk'_apply, List.map_map] at e
  rw [e]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have := hpos q (by have := hL q hq; omega)
  rwa [sq] at this

/-- **The expectation of a sum of squares**: if `E` is positive on squares of degree at most `D`,
then for a sum of squares `F` of degree at most `2D` in `x` with coefficients in `ℝ[a]`, `E[F]` is a
sum of squares in `a`. -/
theorem isSumSq_momentExpect_of_isSumSq {D : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ D → 0 ≤ momentExpect M (p ^ 2))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : IsSumSq F) (hdeg : F.totalDegree ≤ 2 * D) :
    IsSumSq (momentExpect M F) := by
  obtain ⟨L, rfl⟩ := IsSumSq.exists_list hF
  have hL : ∀ q ∈ L, q.totalDegree ≤ D := fun q hq ↦ by
    have := (two_mul_totalDegree_le q hq).trans hdeg
    omega
  clear hF hdeg
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, momentExpect_add]
    refine IsSumSq.add ?_ (ih fun p hp ↦ hL p (List.mem_cons_of_mem _ hp))
    rw [← sq]
    exact isSumSq_momentExpect_sq hpos (hL q List.mem_cons_self)

/-! ### The size of `E⟨a, X⟩^{2t}` -/

variable [Fintype ι]

/-- **The power mean** under `E`: `E[‖x‖^{2t}] ≤ n^{t-1} ∑ᵢ E[xᵢ^{2t}]` for `t ≥ 1`, `n = |ι|`. -/
theorem momentExpect_sum_sq_pow_le
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    (ht : 1 ≤ t) :
    momentExpect M ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) ≤
      (Fintype.card ι : ℝ) ^ (t - 1) * ∑ i, M (Finsupp.single i (2 * t)) := by
  have h := isSumSq_pow_mean_sq univ (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (fun i ↦ (X i : MvPolynomial ι ℝ)) ht
  simp only [map_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hdeg : (C ((Fintype.card ι : ℝ) ^ (t - 1)) * ∑ i, X i ^ (2 * t) -
      (∑ i, X i ^ 2) ^ t : MvPolynomial ι ℝ).totalDegree ≤ 2 * t := by
    refine (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X_pow i _).le))
      (totalDegree_pow_le_of_le t (totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_X_pow i 2).le))).trans ?_
    rw [mul_comm t 2, max_self]
  have hE := momentExpect_nonneg_of_isSumSq hpos h hdeg
  rw [momentExpect_sub, momentExpect_C_mul, momentExpect_sum] at hE
  have e : ∀ i, momentExpect M (X i ^ (2 * t) : MvPolynomial ι ℝ) =
      M (Finsupp.single i (2 * t)) := fun i ↦ by
    rw [X_pow_eq_monomial, momentExpect_monomial, smul_eq_mul, mul_one]
  rw [sum_congr rfl fun i _ ↦ e i] at hE
  linarith

/-- `(1 + ‖x‖²)^D - x^{2γ}` is a sum of squares for `|γ| ≤ D`. -/
private theorem isSumSq_one_add_sum_X_sq_pow_sub_monomial : ∀ (D : ℕ) {γ : ι →₀ ℕ},
    γ.degree ≤ D →
    IsSumSq ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ D - monomial (γ + γ) 1)
  | 0, γ, hγ => by
    rw [(Finsupp.degree_eq_zero_iff γ).1 (Nat.le_zero.1 hγ), add_zero, pow_zero, monomial_zero',
      C_1, sub_self]
    exact IsSumSq.zero
  | D + 1, γ, hγ => by
    classical
    have ha : IsSumSq (1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) := IsSumSq.one.add (IsSumSq.sum_sq _ _)
    by_cases h0 : γ = 0
    · subst h0
      have e : (1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (D + 1) - monomial (0 + 0) 1 =
          (1 + ∑ i, X i ^ 2) * ((1 + ∑ i, X i ^ 2) ^ D - monomial (0 + 0) 1) +
            ∑ i, X i ^ 2 := by
        rw [add_zero, monomial_zero', C_1]
        ring
      rw [e]
      exact (ha.mul (isSumSq_one_add_sum_X_sq_pow_sub_monomial D (by simp))).add
        (IsSumSq.sum_sq _ _)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h0
    have hle : Finsupp.single i 1 ≤ γ :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    set γ' := γ - Finsupp.single i 1
    have hsplit : γ' + Finsupp.single i 1 = γ := tsub_add_cancel_of_le hle
    have hdeg := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at hdeg
    have hX : monomial (γ + γ) (1 : ℝ) = X i ^ 2 * monomial (γ' + γ') 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← hsplit,
        show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add]
      exact congrArg (fun m ↦ monomial m (1 : ℝ)) (by abel)
    have hs : (1 + ∑ j, X j ^ 2 : MvPolynomial ι ℝ) - X i ^ 2 =
        1 + ∑ j ∈ univ.erase i, X j ^ 2 := by
      rw [← add_sum_erase univ _ (mem_univ i)]
      ring
    have e : (1 + ∑ j, X j ^ 2 : MvPolynomial ι ℝ) ^ (D + 1) - monomial (γ + γ) 1 =
        (1 + ∑ j, X j ^ 2) * ((1 + ∑ j, X j ^ 2) ^ D - monomial (γ' + γ') 1) +
          ((1 + ∑ j, X j ^ 2) - X i ^ 2) * monomial γ' 1 ^ 2 := by
      rw [hX, sq (monomial γ' (1 : ℝ)), monomial_mul_monomial, one_mul]
      ring
    rw [e, hs]
    exact (ha.mul (isSumSq_one_add_sum_X_sq_pow_sub_monomial D (by omega))).add
      ((IsSumSq.one.add (IsSumSq.sum_sq _ _)).mul (IsSumSq.sq _))

/-- **Moments are bounded by `E[(1 + ‖X‖²)^t]`**: `|M β| ≤ E[(1 + ‖X‖²)^t]` for `|β| ≤ 2t`, when
`E` is positive on squares of degree at most `t`. -/
theorem abs_moment_le_momentExpect_one_add_sum_X_sq_pow
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {β : ι →₀ ℕ} (hβ : β.degree ≤ 2 * t) :
    |M β| ≤ momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) := by
  obtain ⟨γ, δ, rfl, hγ, hδ⟩ :=
    Finsupp.exists_add_eq_of_degree_le_add (by omega : β.degree ≤ t + t)
  have h : ∀ γ : ι →₀ ℕ, γ.degree ≤ t →
      M (γ + γ) ≤ momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) := fun γ hγ ↦ by
    have hd : ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t - monomial (γ + γ) 1).totalDegree ≤
        2 * t := by
      refine totalDegree_sub_le_of_le ((totalDegree_pow_le_of_le t
        (totalDegree_add_le_of_le (totalDegree_one.trans_le (Nat.zero_le 2))
          totalDegree_sum_X_sq_le)).trans_eq (by rw [max_self, mul_comm]))
        ((totalDegree_monomial_le _ _).trans ?_) |>.trans_eq (max_self _)
      change (γ + γ).degree ≤ 2 * t
      rw [map_add]
      omega
    have := momentExpect_nonneg_of_isSumSq hpos
      (isSumSq_one_add_sum_X_sq_pow_sub_monomial t hγ) hd
    rw [momentExpect_sub, momentExpect_monomial, smul_eq_mul, mul_one] at this
    linarith
  exact (abs_moment_add_le hpos hγ hδ).trans (by linarith [h γ hγ, h δ hδ])

/-- The monomial exponent of a function `γ : ι → ℕ`. -/
private noncomputable abbrev ofFun (γ : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm γ

private theorem prod_X_pow_eq_monomial_ofFun {S : Type*} [CommSemiring S] (γ : ι → ℕ) :
    (∏ i, X i ^ γ i : MvPolynomial ι S) = monomial (ofFun γ) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

private theorem degree_ofFun {r : ℕ} [DecidableEq ι] {γ : ι → ℕ} (hγ : γ ∈ piAntidiag univ r) :
    (ofFun γ).degree = r := by
  rw [Finsupp.degree_eq_sum]
  simpa using (mem_piAntidiag.1 hγ).1

section Multinomial

variable [DecidableEq ι]

/-- **The multinomial theorem**: `⟨a, x⟩^r = ∑_{|γ| = r} r!/γ! a^γ x^γ`. -/
private theorem pairing_pow_eq (r : ℕ) :
    (pairing ^ r : MvPolynomial ι (MvPolynomial ι ℝ)) = ∑ γ ∈ piAntidiag univ r,
      monomial (ofFun γ) (monomial (ofFun γ) (Nat.multinomial univ γ : ℝ)) := by
  rw [pairing, sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [prod_congr rfl fun i _ ↦ mul_pow (C (X i)) (X i) (γ i), prod_mul_distrib]
  simp_rw [← map_pow, ← map_prod]
  rw [prod_X_pow_eq_monomial_ofFun, prod_X_pow_eq_monomial_ofFun, C_mul_monomial, mul_one,
    ← C_eq_natCast, C_mul_monomial, ← C_eq_natCast, C_mul_monomial, mul_one]

/-- `E⟨a, X⟩^r = ∑_{|γ| = r} M γ r!/γ! a^γ`. -/
private theorem momentExpect_pairing_pow (M : (ι →₀ ℕ) → ℝ) (r : ℕ) :
    momentExpect M (pairing ^ r : MvPolynomial ι (MvPolynomial ι ℝ)) =
      ∑ γ ∈ piAntidiag univ r, monomial (ofFun γ) (M (ofFun γ) * Nat.multinomial univ γ) := by
  rw [pairing_pow_eq, momentExpect_sum]
  exact sum_congr rfl fun γ _ ↦ by rw [momentExpect_monomial, smul_monomial, smul_eq_mul]

/-- `E⟨a, X⟩^{2r} = ∑_{|γ| = |δ| = r} M(γ + δ) r!/γ! r!/δ! a^{γ+δ}`. -/
private theorem momentExpect_pairing_pow_two_mul (M : (ι →₀ ℕ) → ℝ) (r : ℕ) :
    momentExpect M (pairing ^ (2 * r) : MvPolynomial ι (MvPolynomial ι ℝ)) =
      ∑ γ ∈ piAntidiag univ r, ∑ δ ∈ piAntidiag univ r, monomial (ofFun γ + ofFun δ)
        (M (ofFun γ + ofFun δ) * ((Nat.multinomial univ γ : ℝ) * Nat.multinomial univ δ)) := by
  rw [two_mul, pow_add, pairing_pow_eq, sum_mul_sum, momentExpect_sum]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [momentExpect_sum]
  refine sum_congr rfl fun δ _ ↦ ?_
  rw [monomial_mul_monomial, momentExpect_monomial, monomial_mul_monomial, smul_monomial,
    smul_eq_mul]

/-- `E[‖x‖^{2r}] = ∑_{|γ| = r} r!/γ! M(2γ)`. -/
private theorem momentExpect_sum_sq_pow (M : (ι →₀ ℕ) → ℝ) (r : ℕ) :
    momentExpect M ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ r) =
      ∑ γ ∈ piAntidiag univ r, M (ofFun γ + ofFun γ) * Nat.multinomial univ γ := by
  rw [sum_pow_eq_sum_piAntidiag, momentExpect_sum]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [prod_congr rfl fun i _ ↦ show (X i ^ 2 : MvPolynomial ι ℝ) ^ γ i = X i ^ γ i * X i ^ γ i by
    ring, prod_mul_distrib, prod_X_pow_eq_monomial_ofFun, monomial_mul_monomial, mul_one,
    ← C_eq_natCast, C_mul_monomial, mul_one, momentExpect_monomial, smul_eq_mul]

private theorem sum_multinomial (r : ℕ) :
    ∑ γ ∈ piAntidiag (univ : Finset ι) r, (Nat.multinomial univ γ : ℝ) =
      (Fintype.card ι : ℝ) ^ r := by
  have h := sum_pow_eq_sum_piAntidiag univ (fun _ : ι ↦ (1 : ℝ)) r
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow, prod_const_one] at h
  exact h.symm

end Multinomial

/-- `E⟨a, X⟩^r` has degree at most `r` in the indeterminates `a`. -/
theorem totalDegree_momentExpect_pairing_pow_le (M : (ι →₀ ℕ) → ℝ) (r : ℕ) :
    (momentExpect M (pairing ^ r : MvPolynomial ι (MvPolynomial ι ℝ))).totalDegree ≤ r := by
  classical
  rw [momentExpect_pairing_pow]
  exact totalDegree_finsetSum_le fun γ hγ ↦
    (totalDegree_monomial_le _ _).trans (degree_ofFun hγ).le

/-- `‖E⟨a, X⟩^{2t}‖₁ ≤ n^t E[‖X‖^{2t}]`, `n = |ι|`. -/
theorem coeffNorm1_momentExpect_pairing_pow_le_momentExpect
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2)) :
    coeffNorm1 (momentExpect M (pairing ^ (2 * t) : MvPolynomial ι (MvPolynomial ι ℝ))) ≤
      (Fintype.card ι : ℝ) ^ t * momentExpect M ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) := by
  classical
  set A := piAntidiag (univ : Finset ι) t
  set w : (ι → ℕ) → ℝ := fun γ ↦ Nat.multinomial univ γ
  set a : (ι → ℕ) → ℝ := fun γ ↦ M (ofFun γ + ofFun γ)
  have hw : ∀ γ, 0 ≤ w γ := fun γ ↦ Nat.cast_nonneg _
  have e : ∑ γ ∈ A, ∑ δ ∈ A, (a γ + a δ) / 2 * (w γ * w δ) =
      ((∑ γ ∈ A, a γ * w γ) * (∑ δ ∈ A, w δ) + (∑ γ ∈ A, w γ) * ∑ δ ∈ A, a δ * w δ) / 2 := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun δ _ ↦ by ring
  rw [momentExpect_pairing_pow_two_mul, momentExpect_sum_sq_pow]
  calc _ ≤ ∑ γ ∈ A, ∑ δ ∈ A, |M (ofFun γ + ofFun δ)| * (w γ * w δ) := by
        refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun γ _ ↦
          (coeffNorm1_sum_le _ _).trans (sum_le_sum fun δ _ ↦ ?_))
        rw [coeffNorm1_monomial, abs_mul, abs_of_nonneg (mul_nonneg (hw γ) (hw δ))]
    _ ≤ ∑ γ ∈ A, ∑ δ ∈ A, (a γ + a δ) / 2 * (w γ * w δ) := by
        refine sum_le_sum fun γ hγ ↦ sum_le_sum fun δ hδ ↦
          mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw γ) (hw δ))
        exact abs_moment_add_le hpos (degree_ofFun hγ).le (degree_ofFun hδ).le
    _ = (Fintype.card ι : ℝ) ^ t * ∑ γ ∈ A, a γ * w γ := by
        rw [e, sum_multinomial]
        ring

/-- `‖E⟨a, X⟩^{2t}‖₁ ≤ K n^{2t}`, `n = |ι|`, when `E[Xᵢ^{2t}] ≤ K` for every `i`, for `t ≥ 1`. -/
theorem coeffNorm1_momentExpect_pairing_pow_le
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2)) (ht : 1 ≤ t)
    {K : ℝ} (hK : ∀ i, M (Finsupp.single i (2 * t)) ≤ K) :
    coeffNorm1 (momentExpect M (pairing ^ (2 * t) : MvPolynomial ι (MvPolynomial ι ℝ))) ≤
      K * (Fintype.card ι : ℝ) ^ (2 * t) := by
  have hsum : ∑ i, M (Finsupp.single i (2 * t)) ≤ Fintype.card ι * K := by
    simpa using sum_le_sum fun i (_ : i ∈ univ) ↦ hK i
  have hn : (Fintype.card ι : ℝ) ^ (t - 1) * Fintype.card ι = (Fintype.card ι : ℝ) ^ t := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  calc _ ≤ (Fintype.card ι : ℝ) ^ t * momentExpect M ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) :=
        coeffNorm1_momentExpect_pairing_pow_le_momentExpect hpos
    _ ≤ (Fintype.card ι : ℝ) ^ t * ((Fintype.card ι : ℝ) ^ (t - 1) * (Fintype.card ι * K)) := by
        gcongr
        exact (momentExpect_sum_sq_pow_le hpos ht).trans
          (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = K * (Fintype.card ι : ℝ) ^ (2 * t) := by
        rw [two_mul, pow_add, ← hn]
        ring

end SoS
