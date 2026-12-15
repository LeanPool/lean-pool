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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Positivstellensatz

/-!
# The real Nullstellensatz

* **The real Nullstellensatz** (`SoS.Derives.exists_neg_pow_of_forall_eval_eq_zero`): let `A` be a
  system in finitely many indeterminates with finitely many inequality constraints. A polynomial
  `p` vanishing on the real solutions of `A` has a proof of `-p^{2m} ≥ 0` from `A` for some `m`,
  in some degree, with at most as many hypotheses in each term of the proof as there are inequality
  constraints. The converse holds by soundness at the real solutions.

There is no bound on the degree.

**Proof** (the Rabinowitsch trick). Add an indeterminate `y` and the equality `p y - 1 = 0`: the
new system has no real solution, so the Positivstellensatz
(`SoS.Derives.exists_neg_one_of_forall_not`) puts `-1` in its preordering. Map `ℝ[x, y]` to the
fraction field of `ℝ[x]` by `y ↦ 1/p` (if `p ≠ 0`): the image of the preordering consists of
elements `t / p^{2m}` with `t` in the preordering of `A`, and `-1 = t / p^{2m}` gives
`-p^{2m} = t`.

## References

* [Lau09] M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*, in
  Emerging Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149, Springer (2009).
* [Ste74] G. Stengle, *A Nullstellensatz and a Positivstellensatz in semialgebraic geometry*,
  Math. Ann. 207 (1974).
* [Kri64] J.-L. Krivine, *Anneaux préordonnés*, J. Analyse Math. 12 (1964).
-/

@[expose] public section

namespace SoS

open MvPolynomial

namespace RealNullstellensatz

variable {σ K : Type*} [Field K] (ι : MvPolynomial σ ℝ →+* K) (p : MvPolynomial σ ℝ)
  (A : System σ)

/-- The system `A` in the indeterminates `some i`, with the equality `p y - 1 = 0` in the new
indeterminate `y = none`. -/
private noncomputable def rabinowitsch : System (Option σ) :=
  A.map (X ∘ some) ∪ System.eqs {rename some p * X none - 1}

private theorem ineq_rabinowitsch : (rabinowitsch p A).ineq = rename some '' A.ineq := by
  rw [rabinowitsch, System.ineq_union, System.ineq_map, System.ineq_eqs, Set.union_empty,
    rename_eq_aeval]

private theorem eq_rabinowitsch :
    (rabinowitsch p A).eq = rename some '' A.eq ∪ {rename some p * X none - 1} := by
  rw [rabinowitsch, System.eq_union, System.eq_map, System.eq_eqs, rename_eq_aeval]

/-- The evaluation `ℝ[x, y] → K` at `x ↦ ι x`, `y ↦ 1 / ι p`. -/
private noncomputable def ev : MvPolynomial (Option σ) ℝ →+* K :=
  eval₂Hom (ι.comp C) fun j ↦ j.elim (ι p)⁻¹ fun i ↦ ι (X i)

private theorem ev_X_none : ev ι p (X none) = (ι p)⁻¹ := eval₂Hom_X' _ _ _

private theorem ev_X_some (i : σ) : ev ι p (X (some i)) = ι (X i) := eval₂Hom_X' _ _ _

private theorem ev_rename (g : MvPolynomial σ ℝ) : ev ι p (rename some g) = ι g := by
  have h : (ev ι p).comp (rename (R := ℝ) some).toRingHom = ι :=
    ringHom_ext (fun r ↦ by simp [ev]) fun i ↦ by simp [ev_X_some]
  exact RingHom.congr_fun h g

variable {ι p} in
/-- Every value of `ev` is `a / p^k` for a polynomial `a`. -/
private theorem exists_ev_mul_eq (hp : ι p ≠ 0) (q : MvPolynomial (Option σ) ℝ) :
    ∃ a k, ev ι p q * ι p ^ k = ι a := by
  induction q using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, by simp [ev]⟩
  | add q q' ih ih' =>
    obtain ⟨a, k, h⟩ := ih
    obtain ⟨a', k', h'⟩ := ih'
    refine ⟨a * p ^ k' + a' * p ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, ← h, ← h']
    ring
  | mul_X q j ih =>
    obtain ⟨a, k, h⟩ := ih
    cases j with
    | none =>
      refine ⟨a, k + 1, ?_⟩
      rw [map_mul, ev_X_none, pow_succ, ← h]
      field_simp
    | some i =>
      refine ⟨a * X i, k, ?_⟩
      rw [map_mul, map_mul, ev_X_some, ← h]
      ring

/-- The elements `z = t / p^{2m}` of `K`, i.e. `z p^{2m} = t`, for `t` in the preordering of
`A`. -/
private noncomputable def fracs : Subsemiring K where
  carrier := {z | ∃ t ∈ A.preordering, ∃ m : ℕ, z * ι p ^ (2 * m) = ι t}
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  one_mem' := ⟨1, one_mem _, 0, by simp⟩
  add_mem' := by
    have hsq : ∀ m : ℕ, p ^ (2 * m) ∈ A.preordering := fun m ↦ by
      rw [two_mul, pow_add]
      exact System.isSumSq_mem_preordering (.mul_self _)
    rintro _ _ ⟨t, ht, m, h⟩ ⟨t', ht', m', h'⟩
    refine ⟨t * p ^ (2 * m') + t' * p ^ (2 * m),
      add_mem (mul_mem ht (hsq m')) (mul_mem ht' (hsq m)), m + m', ?_⟩
    simp only [map_add, map_mul, map_pow, ← h, ← h']
    ring
  mul_mem' := by
    rintro _ _ ⟨t, ht, m, h⟩ ⟨t', ht', m', h'⟩
    refine ⟨t * t', mul_mem ht ht', m + m', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable {ι p A} in
/-- `ev` maps the preordering of the new system into `fracs`. -/
private theorem preordering_le_comap (hp : ι p ≠ 0) :
    (rabinowitsch p A).preordering ≤ (fracs ι p A).comap (ev ι p) := by
  have hsq : ∀ q, ev ι p (q * q) ∈ fracs ι p A := fun q ↦ by
    obtain ⟨a, k, h⟩ := exists_ev_mul_eq hp q
    refine ⟨a * a, System.isSumSq_mem_preordering (.mul_self a), k, ?_⟩
    rw [map_mul, map_mul, ← h]
    ring
  refine System.preordering_le (fun s hs ↦ ?_) (fun g hg ↦ ?_) (fun h hh r ↦ ?_)
  · induction hs with
    | zero => exact zero_mem _
    | sq_add a hs ih => exact add_mem (hsq a) ih
  · rw [ineq_rabinowitsch] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨g, System.mem_preordering_of_mem_ineq hg, 0, by
      rw [ev_rename, mul_zero, pow_zero, mul_one]⟩
  · rw [eq_rabinowitsch, Set.mem_union, Set.mem_singleton_iff] at hh
    rcases hh with ⟨h, hh, rfl⟩ | rfl
    · obtain ⟨a, k, ha⟩ := exists_ev_mul_eq hp r
      refine ⟨a * p ^ k * h, System.mul_mem_preordering_of_mem_eq hh _, k, ?_⟩
      simp only [map_mul, map_pow, ev_rename, ← ha]
      ring
    · rw [Subsemiring.mem_comap, map_mul, map_sub, map_mul, ev_rename, ev_X_none, map_one,
        mul_inv_cancel₀ hp, sub_self, mul_zero]
      exact zero_mem _

variable {p A} in
/-- The new system has no real solution. -/
private theorem forall_not (hp : ∀ y : σ → ℝ, (∀ g ∈ A.ineq, 0 ≤ eval y g) →
      (∀ e ∈ A.eq, eval y e = 0) → eval y p = 0) (y : Option σ → ℝ)
    (hy : ∀ g ∈ (rabinowitsch p A).ineq, 0 ≤ eval y g) :
    ¬ ∀ e ∈ (rabinowitsch p A).eq, eval y e = 0 := by
  intro hy'
  have h0 := hp (y ∘ some)
    (fun g hg ↦ eval_rename some y g ▸ hy _ (by
      rw [ineq_rabinowitsch]; exact Set.mem_image_of_mem _ hg))
    (fun e he ↦ eval_rename some y e ▸ hy' _ (by
      rw [eq_rabinowitsch]; exact .inl (Set.mem_image_of_mem _ he)))
  have h1 := hy' _ (by rw [eq_rabinowitsch]; exact .inr rfl)
  simp [eval_rename, h0] at h1

end RealNullstellensatz

variable {σ : Type*} [Finite σ] {A : System σ}

namespace Derives

open RealNullstellensatz in
/-- **The real Nullstellensatz**: a polynomial vanishing on the real solutions of a system in
finitely many indeterminates with finitely many inequality constraints has a proof of
`-p^{2m} ≥ 0` from the system for some `m`, in some degree, with at most as many hypotheses in each
term of the proof as there are inequality constraints.

Known; [Lau09, Theorem 3.12(iii)] (inequality constraints) and [Lau09, Corollary 3.13] (equality
constraints), the real Nullstellensatz of [Kri64] and [Ste74]. -/
theorem exists_neg_pow_of_forall_eval_eq_zero (hA : A.ineq.Finite) {p : MvPolynomial σ ℝ}
    (hp : ∀ y : σ → ℝ, (∀ g ∈ A.ineq, 0 ≤ eval y g) → (∀ e ∈ A.eq, eval y e = 0) →
      eval y p = 0) :
    ∃ m k Z, Derives A k hA.toFinset.card Z (-(p ^ (2 * m))) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨1, exists_of_mem_preordering hA (by simp)⟩
  have hι := IsFractionRing.injective (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ))
  have hιp : algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) p ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.2 hp0
  have hfin : (rabinowitsch p A).ineq.Finite := by
    rw [ineq_rabinowitsch]
    exact hA.image _
  obtain ⟨k, Z, h⟩ := exists_neg_one_of_forall_not hfin (forall_not hp)
  obtain ⟨t, ht, m, hm⟩ := preordering_le_comap hιp h.mem_preordering
  have htp : -(p ^ (2 * m)) = t := hι (by simpa using hm)
  exact ⟨m, exists_of_mem_preordering hA (htp ▸ ht)⟩

end Derives

end SoS
