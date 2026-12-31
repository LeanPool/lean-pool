/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P51.Def
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Pigeonhole

/-! # The standard polynomial `s_N`, and PI-ness of algebras spanned by finitely many elements

This file supplies the one genuinely elementary engine of PI theory:

> a **multilinear alternating** polynomial in more variables than the size of a spanning set
> vanishes identically.

Concretely, if `B` is an algebra over a *commutative* ring `A` (so the image of `A` is central in
`B`) and `B` is spanned as an `A`-module by `k` elements, then the standard polynomial `s_{k+1}` is
an identity of `B`, and it is **monic** in the sense of `P51` (all of its words have length `k+1`
and the word `x₀x₁⋯x_k` has coefficient `1`).  The headline consequence is

  `P51_matrix : P51 (Matrix (Fin n) (Fin n) A)` for every commutative ring `A`,

i.e. **matrix rings over commutative rings are PI rings** (via `s_{n²+1}`; the sharp degree is
`2n`, by Amitsur–Levitzki, which is much more expensive and not needed here).

The general case of `MP2 P51` ("`R` PI ⟹ `Mₙ(R)` PI") is proved by a different, counting
argument (Regev), in `DartLean/Slop/PI/PIMatrixRegev.lean`.

Note that the argument here genuinely needs `A` **central** in `B`: it pulls the coefficients
`c_{t,e}` out of a word without reordering the `u`'s.  That is exactly why it does not reach
`Mₙ(R)` for a noncommutative `R` — the scalar matrices `R · 1` are a subring of `Mₙ(R)` but not a
central one.
-/

@[expose] public section

universe u v

namespace DartLean

namespace P51

open MonoidAlgebra



section StandardPolynomial

variable {N : ℕ}

/-- The word `x_{σ 0} x_{σ 1} ⋯ x_{σ (N-1)}`. -/
def permWord (σ : Equiv.Perm (Fin N)) : FreeMonoid (Fin N) := FreeMonoid.ofList (List.ofFn σ)

theorem toList_permWord (σ : Equiv.Perm (Fin N)) :
    FreeMonoid.toList (permWord σ) = List.ofFn σ := rfl

theorem permWord_injective : Function.Injective (permWord (N := N)) := by
  intro σ τ h
  exact Equiv.coe_fn_injective (List.ofFn_injective (congrArg FreeMonoid.toList h))

@[simp]
theorem length_permWord (σ : Equiv.Perm (Fin N)) : (permWord σ).toList.length = N := by
  simp [toList_permWord]

/-- **The standard polynomial** `s_N = ∑_{σ ∈ S_N} sgn(σ) x_{σ(0)}⋯x_{σ(N-1)}`. -/
noncomputable def sPoly (N : ℕ) : FreeIntAlgebra N :=
  ∑ σ : Equiv.Perm (Fin N), MonoidAlgebra.single (permWord σ) ((Equiv.Perm.sign σ : ℤ))

open scoped Classical in
theorem coeff_sPoly (v : FreeMonoid (Fin N)) :
    (sPoly N).coeff v
      = ∑ σ : Equiv.Perm (Fin N), if permWord σ = v then ((Equiv.Perm.sign σ : ℤ)) else 0 := by
  classical
  rw [sPoly, MonoidAlgebra.coeff_sum]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [eq_comm]

theorem coeff_sPoly_permWord (τ : Equiv.Perm (Fin N)) :
    (sPoly N).coeff (permWord τ) = ((Equiv.Perm.sign τ : ℤ)) := by
  classical
  rw [coeff_sPoly]
  rw [Finset.sum_eq_single τ (fun σ _ hσ => ite_eq_right fun h => absurd (permWord_injective h) hσ)
    (fun h => absurd (Finset.mem_univ τ) h)]
  exact ite_eq_left rfl

theorem coeff_sPoly_one : (sPoly N).coeff (permWord 1) = 1 := by
  rw [coeff_sPoly_permWord]; simp

/-- Every word in the support of `s_N` is `permWord σ` for some `σ`, hence has length `N`. -/
theorem length_le_of_mem_support_sPoly :
    ∀ v ∈ (sPoly N).coeff.support, v.toList.length ≤ (permWord (1 : Equiv.Perm (Fin
      N))).toList.length := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff, coeff_sPoly] at hv
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain rfl : permWord σ = v := by
    by_contra h
    exact hσ (ite_eq_right h)
  simp

/-- Evaluating `s_N` is the signed sum of the ordered products of the `N` arguments. -/
theorem evalPI_sPoly {R : Type*} [Ring R] (r : Fin N → R) :
    evalPI r (sPoly N)
      = ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ)) • (List.ofFn fun t => r (σ t)).prod := by
  rw [sPoly, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [evalPI, MonoidAlgebra.lift_single]
  congr 1
  rw [FreeMonoid.lift_apply, toList_permWord, List.map_ofFn]
  rfl

/-- **The standard polynomial is alternating**: it vanishes as soon as two of its arguments are
equal.  Pair `σ` with `(i j) ∘ σ`; the ordered products agree (because `r ∘ (i j) = r`) while the
signs are opposite. -/
theorem evalPI_sPoly_eq_zero_of_eq {R : Type*} [Ring R] (r : Fin N → R) {i j : Fin N}
    (hij : i ≠ j) (hr : r i = r j) : evalPI r (sPoly N) = 0 := by
  classical
  rw [evalPI_sPoly]
  have hcomp : ∀ x : Fin N, r ((Equiv.swap i j) x) = r x := by
    intro x
    rcases eq_or_ne x i with rfl | hxi
    · rw [Equiv.swap_apply_left]; exact hr.symm
    rcases eq_or_ne x j with rfl | hxj
    · rw [Equiv.swap_apply_right]; exact hr
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  refine Finset.sum_ninvolution (fun σ => Equiv.swap i j * σ) (fun σ => ?_) (fun σ _ => ?_)
    (fun _ => Finset.mem_univ _) (fun σ => ?_)
  · have hprod : (List.ofFn fun t => r ((Equiv.swap i j * σ) t)).prod
        = (List.ofFn fun t => r (σ t)).prod := by
      have hfun : (fun t => r ((Equiv.swap i j * σ) t)) = fun t => r (σ t) :=
        funext fun t => hcomp (σ t)
      rw [hfun]
    rw [hprod, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    simp
  · intro h
    have h1 : Equiv.swap i j = 1 :=
      mul_right_cancel (b := σ) (by rw [one_mul]; exact h)
    have h2 : (Equiv.swap i j) i = (1 : Equiv.Perm (Fin N)) i := by rw [h1]
    rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hij h2.symm
  · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

end StandardPolynomial

/-! ### Multilinear expansion over a central spanning set -/

section Expansion

variable {N : ℕ} {A : Type v} [CommRing A] {B : Type u} [Ring B] [Algebra A B]

/-- The ordered product `v (σ 0) * v (σ 1) * ⋯ * v (σ (N-1))`, as an `A`-multilinear map of `v`. -/
noncomputable def prodPerm (A : Type v) [CommRing A] (B : Type u) [Ring B] [Algebra A B]
    (σ : Equiv.Perm (Fin N)) : MultilinearMap (RingHom.id A) (fun _ : Fin N => B) B :=
  (MultilinearMap.mkPiAlgebraFin A N B).domDomCongr σ

theorem prodPerm_apply (σ : Equiv.Perm (Fin N)) (v : Fin N → B) :
    prodPerm A B σ v = (List.ofFn fun t => v (σ t)).prod := rfl

theorem evalPI_sPoly_eq_sum_prodPerm (r : Fin N → B) :
    evalPI r (sPoly N)
      = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ)) • prodPerm A B σ r :=
  evalPI_sPoly r

/-- **Multilinear expansion.**  Substituting `A`-linear combinations of a fixed finite family `u`
into `s_N` expands into the sum, over all choices of one member of `u` per variable, of the
corresponding coefficient product times `s_N` evaluated at that choice. -/
theorem evalPI_sPoly_sum {E : Type*} [Fintype E] (u : E → B) (c : Fin N → E → A) :
    evalPI (fun t => ∑ e, c t e • u e) (sPoly N)
      = ∑ p : Fin N → E, (∏ t, c t (p t)) • evalPI (fun t => u (p t)) (sPoly N) := by
  classical
  rw [evalPI_sPoly_eq_sum_prodPerm (A := A)]
  have step : ∀ σ : Equiv.Perm (Fin N),
      prodPerm A B σ (fun t => ∑ e, c t e • u e)
        = ∑ p : Fin N → E, (∏ t, c t (p t)) • prodPerm A B σ (fun t => u (p t)) := by
    intro σ
    rw [(prodPerm A B σ).map_sum (fun t e => c t e • u e)]
    exact Finset.sum_congr rfl fun p _ => (prodPerm A B σ).map_smul_univ _ _
  simp only [step, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [evalPI_sPoly_eq_sum_prodPerm (A := A), Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

/-- **The main elementary engine.**  If `B` is spanned, as a module over a commutative ring `A`
acting centrally, by a family `u` indexed by a finite type `E`, then `B` satisfies the standard
identity `s_{card E + 1}`, hence is a PI ring.

The proof: expand `s_N` multilinearly over `u`; each term of the expansion evaluates `s_N` at a
family `u ∘ p` with `p : Fin N → E` and `N > card E`, hence with a repetition, and `s_N` is
alternating. -/
theorem P51_of_span (A : Type v) [CommRing A] {B : Type u} [Ring B] [Algebra A B]
    {E : Type*} [Fintype E] (u : E → B)
    (hspan : ∀ b : B, ∃ c : E → A, b = ∑ e, c e • u e) : P51 B := by
  classical
  refine ⟨Fintype.card E + 1, sPoly (Fintype.card E + 1), ⟨permWord 1, coeff_sPoly_one, ?_⟩, ?_⟩
  · exact length_le_of_mem_support_sPoly
  · intro r
    choose c hc using fun t => hspan (r t)
    have hr : r = fun t => ∑ e, c t e • u e := funext hc
    rw [hr, evalPI_sPoly_sum (A := A)]
    refine Finset.sum_eq_zero fun p _ => ?_
    obtain ⟨i, j, hij, hp⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt p (by simp)
    rw [evalPI_sPoly_eq_zero_of_eq _ hij (by rw [hp]), smul_zero]

end Expansion

/-- **`P51_of_span` for a plain module structure.**  Same statement as `P51_of_span`, except that
the central `A`-action on `B` is given as a `Module A B` together with the two "centrality"
equations rather than as an `Algebra A B` instance.  This is what one has for a concrete ring built
by hand (e.g. a cyclic algebra `(K/F, σ, u)` over its centre `F`), where a bundled `Algebra`
instance would risk clashing with the `Module` instance already in place. -/
theorem P51_of_span_module (A : Type v) [CommRing A] {B : Type u} [Ring B] [Module A B]
    (h₁ : ∀ (r : A) (b c : B), r • b * c = r • (b * c))
    (h₂ : ∀ (r : A) (b c : B), b * (r • c) = r • (b * c))
    {E : Type*} [Fintype E] (w : E → B)
    (hspan : ∀ b : B, ∃ c : E → A, b = ∑ e, c e • w e) : P51 B :=
  letI : Algebra A B := Algebra.ofModule h₁ h₂
  P51_of_span A w hspan

/-! ### Matrix rings over a commutative ring -/

/-- **`Mₙ(A)` is a PI ring for every commutative ring `A`**, satisfying the standard identity
`s_{n²+1}`: the `n²` matrix units span `Mₙ(A)` over the (central) scalars `A`. -/
theorem P51_matrix (A : Type u) [CommRing A] (n : ℕ) :
    P51 (Matrix (Fin n) (Fin n) A) := by
  classical
  refine P51_of_span A (E := Fin n × Fin n) (fun e => Matrix.single e.1 e.2 1) fun M => ?_
  refine ⟨fun e => M e.1 e.2, ?_⟩
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq']

/-- **`MP2` for every ring that is module-finite over a central subring.**  If `B` is spanned, as
a module over a commutative ring `A` acting centrally, by a family indexed by a finite type `E`,
then `Mₙ(B)` is spanned over the same `A` by the `n²·(card E)` matrices `single i j (u e)`, hence is
a PI ring (satisfying `s_{n²·card E + 1}`).

This is the largest slice of `MP2 P51` reachable by the elementary alternating-polynomial engine:
it covers `A` itself (`E` a point), matrix rings over commutative rings, Azumaya algebras and, more
generally, every PI ring that happens to be finitely generated as a module over a central subring.
It does **not** cover a general PI ring, which need not be module-finite over its centre. -/
theorem P51_matrix_of_span (A : Type v) [CommRing A] {B : Type u} [Ring B] [Algebra A B]
    {E : Type*} [Fintype E] (u : E → B)
    (hspan : ∀ b : B, ∃ c : E → A, b = ∑ e, c e • u e) (n : ℕ) :
    P51 (Matrix (Fin n) (Fin n) B) := by
  classical
  refine P51_of_span A (E := (Fin n × Fin n) × E)
    (fun q => Matrix.single q.1.1 q.1.2 (u q.2)) fun M => ?_
  choose c hc using fun q : Fin n × Fin n => hspan (M q.1 q.2)
  refine ⟨fun q => c q.1 q.2, ?_⟩
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hsum : ∀ q : Fin n × Fin n,
      (∑ e : E, (c q e • Matrix.single q.1 q.2 (u e) : Matrix (Fin n) (Fin n) B) i j)
        = if q.1 = i ∧ q.2 = j then M i j else 0 := by
    rintro ⟨q1, q2⟩
    by_cases hq : q1 = i ∧ q2 = j
    · obtain ⟨rfl, rfl⟩ := hq
      rw [show (if q1 = q1 ∧ q2 = q2 then M q1 q2 else 0) = M q1 q2 from by simp]
      simp only [Matrix.smul_apply, Matrix.single_apply_same]
      exact (hc (q1, q2)).symm
    · simp [Matrix.smul_apply, hq]
  simp only [hsum]
  rw [Finset.sum_eq_single (i, j)
    (fun q _ hq => ite_eq_right fun h => absurd (Prod.ext h.1 h.2) hq)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

end P51

end DartLean
