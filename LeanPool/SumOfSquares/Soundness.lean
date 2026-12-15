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

public import LeanPool.SumOfSquares.Calculus
public import LeanPool.SumOfSquares.Proof
public import LeanPool.SumOfSquares.PseudoExpectation

/-!
# Soundness

A pseudo-expectation of degree `ℓ` that satisfies a system respects every proof from it of degree
at most `ℓ`; one that satisfies the system up to `η` respects it up to `η` times the size of the
proof.

* `SoS.Derives.apply_nonneg`: if `𝔼` satisfies `A` and `A` proves `g ≥ 0` in degree `k ≤ ℓ`, then
  `𝔼 g ≥ 0`.
* `SoS.Derives.neg_le_apply`: if `𝔼` satisfies `A` up to `η ≥ 0` and `A` proves `g ≥ 0` in degree
  `k ≤ ℓ` with size `Z`, then `𝔼 g ≥ -η Z`.
* `SoS.DerivesEq.apply_eq_zero`, `SoS.DerivesEq.abs_apply_le`: the same for derived equalities,
  `𝔼 b = 0` and `|𝔼 b| ≤ η Z`.
* `SoS.Derives.eval_nonneg`, `SoS.DerivesEq.eval_eq_zero`: soundness at a real point `y` where the
  constraints hold, `g(y) ≥ 0` and `b(y) = 0`, from the evaluation at `y`
  (`SoS.PseudoExpectation.ofPoint`).
* Refutations, proofs of `-1 ≥ 0`: no pseudo-expectation of degree at least that of the proof
  satisfies `A` (`SoS.Derives.not_satisfies`), one that satisfies `A` up to `η` has `η Z ≥ 1`
  (`SoS.Derives.one_le_mul_of_approxSatisfies`), and no real point satisfies the constraints
  (`SoS.Derives.false_of_eval`).

* `SoS.PseudoExpectation.Satisfies.union_ineqs_of_derives`,
  `SoS.PseudoExpectation.Satisfies.union_eqs_of_derivesEq`: if `𝔼` satisfies `A` and `A` proves
  `p ≥ 0` (derives `h = 0`) in degree `deg p + d` (`deg h + d`), then `𝔼`, in every degree `ℓ'`
  with `ℓ' + d ≤ ℓ`, satisfies `A ∪ {p ≥ 0}` (`A ∪ {h = 0}`).

Equality constraints are satisfied as equalities, `𝔼 (r h) = 0` for every `r` with
`deg r + deg h ≤ ℓ`, so there is no condition on the parity of their degrees.

## References

* [B. Barak and D. Steurer, *Proofs, beliefs, and algorithms through the lens of
  sum-of-squares*][BS16]
* [S. B. Hopkins and J. Li, *Mixture models, robustness, and sum of squares proofs*][HL18]
* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [T. Ma, J. Shi, and D. Steurer, *Polynomial-time tensor decompositions with
  sum-of-squares*][MSS16]
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*} {A : System σ} {ℓ k q : ℕ} {Z η : ℝ} {E : PseudoExpectation σ ℓ}

private theorem list_neg_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, -f x ≤ g x) : -(l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self
    have := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    linarith

private theorem list_abs_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, |f x| ≤ g x) : |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

namespace IdealCertificate

theorem apply_value (hE : E.Satisfies A) (c : IdealCertificate A) (hc : c.DegreeLE k)
    (hk : k ≤ ℓ) : E c.value = 0 := by
  rw [value, map_list_sum E, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact hE.2 t.1 (c.mem_eq t ht) t.2 ((hc t ht).trans hk)

theorem abs_apply_value_le (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (c : IdealCertificate A)
    (hc : c.DegreeLE k) (hk : k ≤ ℓ) : |E c.value| ≤ η * c.size := by
  rw [value, size, map_list_sum E, List.map_map, ← List.sum_map_mul_left]
  refine list_abs_sum_le _ _ _ fun t ht ↦ ?_
  refine (hE.2 t.1 (c.mem_eq t ht) t.2 ((hc t ht).trans hk)).trans ?_
  rw [mul_assoc]
  gcongr <;> exact coeffNorm_le_coeffNorm1 _

end IdealCertificate

namespace Certificate

theorem apply_posValue_nonneg (hE : E.Satisfies A) (c : Certificate A) (hc : c.DegreeLE k)
    (hk : k ≤ ℓ) : 0 ≤ E c.posValue := by
  rw [posValue, map_list_sum E, List.map_map]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact hE.1 t.1 (c.subset_ineq t ht) t.2 (c.isSumSq_pos t ht) ((hc.1 t ht).trans hk)

theorem apply_value_nonneg (hE : E.Satisfies A) (c : Certificate A) (hc : c.DegreeLE k)
    (hk : k ≤ ℓ) : 0 ≤ E c.value := by
  rw [value, map_add, c.ideal.apply_value hE hc.2 hk, add_zero]
  exact c.apply_posValue_nonneg hE hc hk

theorem neg_le_apply_posValue (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (c : Certificate A)
    (hc : c.DegreeLE k) (hk : k ≤ ℓ) : -(η * c.posSize) ≤ E c.posValue := by
  rw [posValue, posSize, map_list_sum E, List.map_map, ← List.sum_map_mul_left]
  refine list_neg_sum_le _ _ _ fun t ht ↦ ?_
  have h := hE.1 t.1 (c.subset_ineq t ht) t.2 (c.isSumSq_pos t ht) ((hc.1 t ht).trans hk)
  refine le_trans ?_ h
  rw [neg_le_neg_iff, mul_assoc]
  gcongr with p
  · exact coeffNorm_le_coeffNorm1 _
  · exact coeffNorm_le_coeffNorm1 _

theorem neg_le_apply_value (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (c : Certificate A)
    (hc : c.DegreeLE k) (hk : k ≤ ℓ) : -(η * c.size) ≤ E c.value := by
  rw [value, map_add, size, mul_add, neg_add]
  exact add_le_add (c.neg_le_apply_posValue hη hE hc hk)
    (neg_le_of_abs_le (c.ideal.abs_apply_value_le hη hE hc.2 hk))

end Certificate

variable {g b : MvPolynomial σ ℝ}

/-- **Soundness**: if `𝔼` satisfies `A` and `A` proves `g ≥ 0` in degree `k ≤ ℓ`, then
`𝔼 g ≥ 0`.

Known; as the weak duality of Lasserre's moment relaxations, for proofs with at most one hypothesis
in each term, in [Lau09, (4.8)]; with products of hypotheses, for pseudo-distributions in [MSS16,
Lemma 3.4] and, with equality constraints, in [HL18, Fact 3.4] (stated without proof). -/
theorem Derives.apply_nonneg (hE : E.Satisfies A) (hk : k ≤ ℓ) (h : Derives A k q Z g) :
    0 ≤ E g := by
  obtain ⟨c, rfl, hc, -, -⟩ := h
  exact c.apply_value_nonneg hE hc hk

/-- **Approximate soundness**: if `𝔼` satisfies `A` up to `η ≥ 0` and `A` proves `g ≥ 0` in
degree `k ≤ ℓ` with size `Z`, then `𝔼 g ≥ -η Z`.

Extends, for satisfaction up to `η`, [KS17a, Fact 3.4] (exact satisfaction; by the remark after it,
soundness persists, with no explicit error, for proofs of bounded bit complexity under satisfaction
up to `2^{-n^ℓ}` in Euclidean norms): the error `η Z` for a proof of size `Z`. -/
theorem Derives.neg_le_apply (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (hk : k ≤ ℓ)
    (h : Derives A k q Z g) : -(η * Z) ≤ E g := by
  obtain ⟨c, rfl, hc, -, hZ⟩ := h
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hZ hη)) (c.neg_le_apply_value hη hE hc hk)

/-- **Soundness for derived equalities**: `𝔼 b = 0`.

No SoS source found; for derived equalities, [HL18, Fact 3.4] states without proof soundness for
derived inequalities from systems with equality constraints. -/
theorem DerivesEq.apply_eq_zero (hE : E.Satisfies A) (hk : k ≤ ℓ) (h : DerivesEq A k Z b) :
    E b = 0 := by
  obtain ⟨c, rfl, hc, -⟩ := h
  exact c.apply_value hE hc hk

/-- **Approximate soundness for derived equalities**: `|𝔼 b| ≤ η Z`.

No SoS source found; for derived equalities up to `η`, [KS17a, Definition 3.2] defines approximate
satisfaction for inequalities only. -/
theorem DerivesEq.abs_apply_le (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (hk : k ≤ ℓ)
    (h : DerivesEq A k Z b) : |E b| ≤ η * Z := by
  obtain ⟨c, rfl, hc, hZ⟩ := h
  exact (c.abs_apply_value_le hη hE hc hk).trans (mul_le_mul_of_nonneg_left hZ hη)

/-- **Soundness at a point**: if the constraints of `A` hold at a real point `y` and `A` proves
`g ≥ 0`, then `g(y) ≥ 0`.

Known; for soundness at points, the identity of a proof gives `g(y) ≥ 0` at every point `y` that
satisfies the system [BS16, Lecture 5.2, after Definition 1], and a derived equality vanishes there
term by term. -/
theorem Derives.eval_nonneg {y : σ → ℝ} (hy : ∀ p ∈ A.ineq, 0 ≤ eval y p)
    (hyH : ∀ h ∈ A.eq, eval y h = 0) (h : Derives A k q Z g) : 0 ≤ eval y g := by
  simpa using h.apply_nonneg (PseudoExpectation.satisfies_ofPoint (ℓ := k) hy hyH) le_rfl

/-- **Soundness at a point for derived equalities**: if the equality constraints of `A` hold at a
real point `y` and `A` proves `b = 0`, then `b(y) = 0`.

Known; for soundness at points, the identity of a proof gives `g(y) ≥ 0` at every point `y` that
satisfies the system [BS16, Lecture 5.2, after Definition 1], and a derived equality vanishes there
term by term. -/
theorem DerivesEq.eval_eq_zero {y : σ → ℝ} (hyH : ∀ h ∈ A.eq, eval y h = 0)
    (h : DerivesEq A k Z b) : eval y b = 0 := by
  obtain ⟨c, rfl, -, -⟩ := h
  rw [IdealCertificate.value, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  simp [hyH t.1 (c.mem_eq t ht)]

/-! ### Refutations -/

/-- **Refutations**: a proof of `-1 ≥ 0` from `A` in degree `k ≤ ℓ` rules out the
pseudo-expectations of degree `ℓ` that satisfy `A`.

Known; for refutations, a refutation is a proof of `-1 ≥ 0` [BS16, Lecture 5.2, after Theorem 2],
[FKP19, Definition 3.55], and one of degree `2d` rules out the pseudo-expectations of degree `2d`
that satisfy the system [FKP19, Theorem 3.61] (over the hypercube, with at most one hypothesis in
each term). -/
theorem Derives.not_satisfies (h : Derives A k q Z (-1)) (hk : k ≤ ℓ) : ¬ E.Satisfies A :=
  fun hE ↦ by
    have := h.apply_nonneg hE hk
    simp only [map_neg, PseudoExpectation.map_one] at this
    linarith

/-- **Approximate refutations**: if `A` proves `-1 ≥ 0` in degree `k ≤ ℓ` with size `Z`, then every
pseudo-expectation of degree `ℓ` that satisfies `A` up to `η` has `η Z ≥ 1`.

Extends, for satisfaction up to `η`, [KS17a, Fact 3.4] (exact satisfaction; by the remark after it,
soundness persists, with no explicit error, for proofs of bounded bit complexity under satisfaction
up to `2^{-n^ℓ}` in Euclidean norms): the error `η Z` for a proof of size `Z`. -/
theorem Derives.one_le_mul_of_approxSatisfies (hE : E.ApproxSatisfies A η) (hk : k ≤ ℓ)
    (h : Derives A k q Z (-1)) : 1 ≤ η * Z := by
  rcases le_or_gt 0 η with hη | hη
  · have := h.neg_le_apply hη hE hk
    simp only [map_neg, PseudoExpectation.map_one] at this
    linarith
  · exact (h.not_satisfies hk (hE.satisfies_of_nonpos hη.le)).elim

/-- **Refutations at points**: if `A` proves `-1 ≥ 0`, then no real point satisfies the constraints
of `A`.

Known; for soundness at points, the identity of a proof gives `g(y) ≥ 0` at every point `y` that
satisfies the system [BS16, Lecture 5.2, after Definition 1], and a derived equality vanishes there
term by term. -/
theorem Derives.false_of_eval {y : σ → ℝ} (hy : ∀ p ∈ A.ineq, 0 ≤ eval y p)
    (hyH : ∀ h ∈ A.eq, eval y h = 0) (h : Derives A k q Z (-1)) : False := by
  have := h.eval_nonneg hy hyH
  simp only [map_neg, map_one] at this
  linarith

/-! ### Satisfying derived constraints -/

namespace PseudoExpectation

variable {d : ℕ}

/-- **Satisfying a derived inequality**: if `𝔼` satisfies `A` and `A` proves `p ≥ 0` in degree
`deg p + d`, then `𝔼`, as a pseudo-expectation of every degree `ℓ'` with `ℓ' + d ≤ ℓ`, satisfies
`A ∪ {p ≥ 0}`.

Extends [MSS16, Lemma 3.4] (with proof) and [KS17a, Fact 3.4] (stated without proof), both for the
derived constraints alone: the products of `p` with the constraints of `𝒜`, at the cost of exactly
`d` in the degree of `𝔼`. [HL18, Fact 3.4] states without proof that `𝔼` satisfies `𝒜 ∪ {p ≥ 0}`,
with no degree stated for `𝔼`; the loss of `d` is needed (see the Tightness appendix). -/
theorem Satisfies.union_ineqs_of_derives (hE : E.Satisfies A) {p : MvPolynomial σ ℝ}
    (hp : Derives A (p.totalDegree + d) q Z p) {ℓ' : ℕ} (hℓ : ℓ' + d ≤ ℓ) :
    (E.mono (Nat.le_of_add_right_le hℓ)).Satisfies (A ∪ System.ineqs {p}) := by
  classical
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [mono_apply]
    by_cases hpS : p ∈ S
    · have hS' : ((S.erase p : Finset _) : Set (MvPolynomial σ ℝ)) ⊆ A.ineq := fun x hx ↦ by
        rw [Finset.mem_coe, Finset.mem_erase] at hx
        simpa [hx.1] using hS hx.2
      have hdeg := Finset.sum_erase_add S (fun x ↦ x.totalDegree) hpS
      rw [← Finset.prod_erase_mul S (fun x ↦ x) hpS, ← mul_assoc]
      exact ((Derives.mul_prod hS' hs le_rfl le_rfl).mul hp).apply_nonneg hE (by omega)
    · refine hE.1 S (fun x hx ↦ ?_) s hs (hd.trans (Nat.le_of_add_right_le hℓ))
      simpa [ne_of_mem_of_not_mem hx hpS] using hS hx
  · simp only [System.eq_union, System.eq_ineqs, Set.union_empty] at hh
    exact hE.2 h hh r (hd.trans (Nat.le_of_add_right_le hℓ))

/-- **Satisfying a derived equality**: if `𝔼` satisfies `A` and `A` derives `h = 0` in degree
`deg h + d`, then `𝔼`, as a pseudo-expectation of every degree `ℓ'` with `ℓ' + d ≤ ℓ`, satisfies
`A ∪ {h = 0}`.

No SoS source found; for derived equalities, [MSS16, Lemma 3.4], [KS17a, Fact 3.4], and [HL18, Fact
3.4] derive inequalities only. -/
theorem Satisfies.union_eqs_of_derivesEq (hE : E.Satisfies A) {h : MvPolynomial σ ℝ}
    (hh : DerivesEq A (h.totalDegree + d) Z h) {ℓ' : ℕ} (hℓ : ℓ' + d ≤ ℓ) :
    (E.mono (Nat.le_of_add_right_le hℓ)).Satisfies (A ∪ System.eqs {h}) := by
  refine ⟨fun S hS s hs hd ↦ ?_, fun h' hh' r hd ↦ ?_⟩
  · simp only [System.ineq_union, System.ineq_eqs, Set.union_empty] at hS
    exact hE.1 S hS s hs (hd.trans (Nat.le_of_add_right_le hℓ))
  · rw [mono_apply]
    rcases hh' with hh' | rfl
    · exact hE.2 h' hh' r (hd.trans (Nat.le_of_add_right_le hℓ))
    · exact (hh.mul_left r).apply_eq_zero hE (by omega)

end PseudoExpectation

end SoS
