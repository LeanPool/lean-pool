/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.Matrix.Ideal

/-! # The Jacobson radical of a matrix ring

Mathlib's `TwoSidedIdeal.matrix_jacobson_bot` already computes `J(Mₙ(R)) = Mₙ(J(R))` at the level
of `TwoSidedIdeal`s.  This file re-packages it in the two forms the `MP2` (matrix-stability)
metaproperty proofs need:

* `ring_jacobson_matrix : Ring.jacobson (Matrix n n R) = (Ring.jacobson R).matrix n`, the same fact
  for Mathlib's `Ring.jacobson : Ideal R`;
* `matrixQuotJacobsonEquiv : Matrix n n R ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))`, obtained from the
  entrywise reduction hom by the first isomorphism theorem.

Together these reduce "semilocal", "semiprimary", "perfect", … for `Mₙ(R)` to the corresponding
statement about `Mₙ(R ⧸ J(R))`, a matrix ring over a *semisimple* ring. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **`J(Mₙ(R)) = Mₙ(J(R))`** for Mathlib's `Ring.jacobson : Ideal _`, transcribed from
`TwoSidedIdeal.matrix_jacobson_bot`. -/
theorem ring_jacobson_matrix :
    Ring.jacobson (Matrix n n R) = (Ring.jacobson R).matrix n := by
  have h := congrArg TwoSidedIdeal.asIdeal
    (TwoSidedIdeal.matrix_jacobson_bot (R := R) (n := n))
  rw [TwoSidedIdeal.asIdeal_matrix, TwoSidedIdeal.asIdeal_jacobson,
    TwoSidedIdeal.asIdeal_jacobson] at h
  simpa [Ideal.jacobson_bot] using h.symm

/-- The entrywise reduction map `Mₙ(R) → Mₙ(R ⧸ J(R))`. -/
abbrev matrixQuotHom : Matrix n n R →+* Matrix n n (R ⧸ Ring.jacobson R) :=
  (Ideal.Quotient.mk (Ring.jacobson R)).mapMatrix

theorem matrixQuotHom_surjective :
    Function.Surjective (matrixQuotHom (R := R) (n := n)) := by
  intro N
  refine ⟨Matrix.of fun i j => Function.surjInv Ideal.Quotient.mk_surjective (N i j), ?_⟩
  ext i j
  simpa using Function.surjInv_eq Ideal.Quotient.mk_surjective (N i j)

theorem ker_matrixQuotHom :
    RingHom.ker (matrixQuotHom (R := R) (n := n)) = Ring.jacobson (Matrix n n R) := by
  rw [ring_jacobson_matrix]
  ext M
  simp only [RingHom.mem_ker, Ideal.mem_matrix]
  constructor
  · intro h i j
    have : (Ideal.Quotient.mk (Ring.jacobson R)) (M i j) = 0 := by
      have := congrFun (congrFun h i) j
      simpa using this
    exact (Ideal.Quotient.eq_zero_iff_mem).1 this
  · intro h
    ext i j
    simpa using (Ideal.Quotient.eq_zero_iff_mem).2 (h i j)

/-- **`Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))`**: the first isomorphism theorem applied to the
entrywise reduction map, whose kernel is `Mₙ(J(R)) = J(Mₙ(R))` (`ring_jacobson_matrix`). -/
noncomputable def matrixQuotJacobsonEquiv :
    (Matrix n n R ⧸ Ring.jacobson (Matrix n n R)) ≃+* Matrix n n (R ⧸ Ring.jacobson R) :=
  (Ideal.quotEquivOfEq ker_matrixQuotHom.symm).trans
    (RingHom.quotientKerEquivOfSurjective matrixQuotHom_surjective)

/-! ## Powers of a matrix ideal, and nilpotence of `J(Mₙ(R))` -/

/-- **`Mₙ(I) · Mₙ(I') ≤ Mₙ(I · I')`.**  An entry of a product is `∑ₖ Aᵢₖ Bₖⱼ` with `Aᵢₖ ∈ I` and
`Bₖⱼ ∈ I'`, hence lies in `I · I'`.  (Equality holds too, but the inequality is all that
nilpotence transfer needs.) -/
theorem matrix_ideal_mul_le (I J : Ideal R) :
    (I.matrix n) * (J.matrix n) ≤ (I * J).matrix n := by
  refine Ideal.mul_le.2 fun A hA B hB => ?_
  rw [Ideal.mem_matrix] at hA hB ⊢
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)

/-- **`Mₙ(I)^k ≤ Mₙ(I^k)`**, by induction on `k` from `matrix_ideal_mul_le`. -/
theorem matrix_ideal_pow_le (I : Ideal R) (k : ℕ) :
    (I.matrix n) ^ k ≤ (I ^ k).matrix n := by
  induction k with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ k ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    exact le_trans (Ideal.mul_mono ih le_rfl) (matrix_ideal_mul_le _ _)

/-- **A nilpotent Jacobson radical stays nilpotent over a matrix ring**, with the *same* index:
`J(Mₙ(R))^k = Mₙ(J(R))^k ≤ Mₙ(J(R)^k) = Mₙ(⊥) = ⊥`. -/
theorem isNilpotent_ring_jacobson_matrix (h : IsNilpotent (Ring.jacobson R)) :
    IsNilpotent (Ring.jacobson (Matrix n n R)) := by
  obtain ⟨k, hk⟩ := h
  rw [Submodule.zero_eq_bot] at hk
  refine ⟨k, ?_⟩
  rw [ring_jacobson_matrix, Submodule.zero_eq_bot, eq_bot_iff]
  refine le_trans (matrix_ideal_pow_le _ k) ?_
  rw [hk, Ideal.matrix_bot]

/-! ## Left T-nilpotence passes to matrix rings

`Mₙ(I)` is left T-nilpotent as soon as `I` is (Bass; see e.g. Anderson–Fuller, *Rings and
Categories of Modules*, §28, where left T-nilpotence of `J(R)` is the module-theoretic half of
Bass's Theorem P and is listed among the Morita-invariant conditions).

The proof is **König's lemma on the tree of nonzero paths**.  Write the `(i, j)` entry of
`A₀A₁⋯A_{l-1}` as a sum over *paths* `i = q₀, q₁, …, q_l = j` of the products
`(A₀)_{q₀q₁}(A₁)_{q₁q₂}⋯`.  If no product `A₀⋯A_N` vanishes, then at every length there is a path
whose product is nonzero (`MatrixTNilpotent.exists_path`, an induction carrying an accumulated
left factor so that no "product of two nonzero elements is nonzero" fallacy is needed); since the
index set is finite and the property "extends to arbitrarily long nonzero paths" is inherited by
prefixes, a pigeonhole (`MatrixTNilpotent.exists_forall_of_antitone`) and a step-by-step choice
(`MatrixTNilpotent.exists_ext_succ`) produce a single infinite path, i.e. a sequence of entries of
`I` all of whose initial products are nonzero — contradicting left T-nilpotence of `I`. -/

namespace MatrixTNilpotent

section SeqProd

variable {M : Type*} [Monoid M]

/-- `seqProd f k l = f k * f (k+1) * ⋯ * f (k+l-1)`, the length-`l` product of a sequence starting
at index `k`, associated to the right. -/
def seqProd (f : ℕ → M) : ℕ → ℕ → M
  | _, 0 => 1
  | k, l + 1 => f k * seqProd f (k + 1) l

@[simp] theorem seqProd_zero (f : ℕ → M) (k : ℕ) : seqProd f k 0 = 1 := rfl

theorem seqProd_succ (f : ℕ → M) (k l : ℕ) :
    seqProd f k (l + 1) = f k * seqProd f (k + 1) l := rfl

theorem seqProd_one (f : ℕ → M) (k : ℕ) : seqProd f k 1 = f k := by
  rw [seqProd_succ, seqProd_zero, mul_one]

/-- Splitting a product at an intermediate point. -/
theorem seqProd_add (f : ℕ → M) (k a b : ℕ) :
    seqProd f k (a + b) = seqProd f k a * seqProd f (k + a) b := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, seqProd_succ, ih (k + 1), seqProd_succ,
        ← mul_assoc, show k + 1 + a = k + (a + 1) from by omega]

theorem seqProd_succ_last (f : ℕ → M) (k l : ℕ) :
    seqProd f k (l + 1) = seqProd f k l * f (k + l) := by
  rw [seqProd_add f k l 1, seqProd_one]

theorem seqProd_congr {f g : ℕ → M} (k l : ℕ) (h : ∀ t, k ≤ t → t < k + l → f t = g t) :
    seqProd f k l = seqProd g k l := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
      rw [seqProd_succ, seqProd_succ, h k le_rfl (by omega),
        ih (k + 1) fun t ht ht' => h t (by omega) (by omega)]

theorem seqProd_eq_listProd (f : ℕ → M) (k l : ℕ) :
    (List.ofFn fun i : Fin l => f (k + i)).prod = seqProd f k l := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
      rw [List.ofFn_succ, List.prod_cons, seqProd_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      have hfun : (fun i : Fin l => f (k + (i.val + 1))) = fun i : Fin l => f (k + 1 + i.val) := by
        funext i
        congr 1
        omega
      rw [hfun, ih (k + 1)]

theorem seqProd_eq_listProd_zero (f : ℕ → M) (l : ℕ) :
    (List.ofFn fun i : Fin l => f i).prod = seqProd f 0 l := by
  simpa using seqProd_eq_listProd f 0 l

end SeqProd

variable {R : Type u} [Ring R]

theorem mul_seqProd_ne_zero_of_le {f : ℕ → R} {x : R} {k a b : ℕ} (hab : a ≤ b)
    (h : x * seqProd f k b ≠ 0) : x * seqProd f k a ≠ 0 := by
  intro h0
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact h (by rw [seqProd_add, ← mul_assoc, h0, zero_mul])

/-- **Finite pigeonhole for an antitone family of predicates.** If `P i ·` is inherited by smaller
lengths and at every length some `i` satisfies it, then a single `i` works at every length.  (This
is the only place finiteness of the index set enters — it is König's lemma in the guise the tree of
paths needs.) -/
theorem exists_forall_of_antitone {ι : Type*} [Finite ι] {P : ι → ℕ → Prop}
    (hanti : ∀ i l, P i (l + 1) → P i l) (h : ∀ l, ∃ i, P i l) : ∃ i, ∀ l, P i l := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_contra hcon
  push Not at hcon
  choose L hL using hcon
  obtain ⟨i, hi⟩ := h (Finset.univ.sup L)
  have hdesc : ∀ b a : ℕ, a ≤ b → P i b → P i a := by
    intro b
    induction b with
    | zero => intro a ha hb; rwa [Nat.le_zero.mp ha]
    | succ b ih =>
        intro a ha hb
        rcases Nat.lt_or_ge a (b + 1) with h1 | h1
        · exact ih a (by omega) (hanti i b hb)
        · rwa [show a = b + 1 from by omega]
  exact hL i (hdesc _ (L i) (Finset.le_sup (Finset.mem_univ i)) hi)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **From a nonzero matrix entry to a nonzero path product.** The accumulated left factor `x` is
carried through the induction: without it one would only learn that two factors are individually
nonzero, which says nothing about their product. -/
theorem exists_path (A : ℕ → Matrix n n R) (l : ℕ) :
    ∀ (k : ℕ) (x : R) (i j : n), x * (seqProd A k l) i j ≠ 0 →
      ∃ q : ℕ → n, q k = i ∧ x * seqProd (fun t => A t (q t) (q (t + 1))) k l ≠ 0 := by
  classical
  induction l with
  | zero =>
      intro k x i j h
      rw [seqProd_zero, Matrix.one_apply] at h
      split_ifs at h with hij
      · exact ⟨fun _ => i, rfl, by simpa using h⟩
      · simp at h
  | succ l ih =>
      intro k x i j h
      rw [seqProd_succ, Matrix.mul_apply, Finset.mul_sum] at h
      obtain ⟨i', -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [← mul_assoc] at hi'
      obtain ⟨q, hqk, hq⟩ := ih (k + 1) (x * A k i i') i' j hi'
      refine ⟨Function.update q k i, by simp, ?_⟩
      have hupd : ∀ t, k + 1 ≤ t → Function.update q k i t = q t := fun t ht =>
        Function.update_of_ne (by omega) _ _
      rw [seqProd_succ, Function.update_self, hupd (k + 1) le_rfl, hqk, ← mul_assoc,
        seqProd_congr (f := fun t => A t (Function.update q k i t) (Function.update q k i (t + 1)))
          (g := fun t => A t (q t) (q (t + 1))) (k + 1) l
          fun t ht _ => by rw [hupd t ht, hupd (t + 1) (by omega)]]
      exact hq

/-- "`x` extends to arbitrarily long nonzero paths starting at index `k` in position `i`." -/
def Ext (A : ℕ → Matrix n n R) (k : ℕ) (i : n) (x : R) : Prop :=
  ∀ l : ℕ, ∃ q : ℕ → n, q k = i ∧ x * seqProd (fun t => A t (q t) (q (t + 1))) k l ≠ 0

omit [Fintype n] [DecidableEq n] in
/-- **The König step**: an extendable state has an extendable successor. -/
theorem exists_ext_succ [Finite n] (A : ℕ → Matrix n n R) (k : ℕ) (i : n) (x : R) (h : Ext A k i
    x) :
    ∃ i' : n, Ext A (k + 1) i' (x * A k i i') := by
  classical
  have : Fintype n := Fintype.ofFinite n
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ i' : n, ∃ l : ℕ, ∀ q : ℕ → n, q (k + 1) = i' →
      (x * A k i i') * seqProd (fun t => A t (q t) (q (t + 1))) (k + 1) l = 0 := by
    intro i'
    have hi' := hcon i'
    rw [Ext] at hi'
    push Not at hi'
    exact hi'
  choose L hL using hcon'
  obtain ⟨q, hqk, hq⟩ := h (Finset.univ.sup L + 1)
  rw [seqProd_succ, hqk, ← mul_assoc] at hq
  exact mul_seqProd_ne_zero_of_le (Finset.le_sup (Finset.mem_univ (q (k + 1)))) hq
    (hL (q (k + 1)) q rfl)

/-- **Left T-nilpotence passes to matrix rings**: if every sequence in `I` has a vanishing initial
product, so does every sequence in `Mₙ(I)`. -/
theorem tNilpotent_matrix {I : Ideal R}
    (hT : ∀ f : ℕ → R, (∀ i, f i ∈ I) →
      ∃ N : ℕ, (List.ofFn fun i : Fin (N + 1) => f i).prod = 0)
    (A : ℕ → Matrix n n R) (hA : ∀ i, A i ∈ I.matrix n) :
    ∃ N : ℕ, (List.ofFn fun i : Fin (N + 1) => A i).prod = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  -- No initial product of the `A`'s vanishes.
  have hmat : ∀ l : ℕ, seqProd A 0 l ≠ 0 := by
    have h1 : seqProd A 0 1 ≠ 0 := by
      have h := hcon 0
      rwa [← seqProd_eq_listProd_zero]
    intro l
    match l with
    | 0 =>
        have : Nontrivial (Matrix n n R) := nontrivial_of_ne _ _ h1
        simp
    | (l + 1) =>
        have := hcon l
        rwa [seqProd_eq_listProd_zero] at this
  -- At every length there is a nonzero path, and by pigeonhole a single starting position works.
  have hbase : ∃ i : n, Ext A 0 i 1 := by
    refine exists_forall_of_antitone (P := fun i l =>
      ∃ q : ℕ → n, q 0 = i ∧ (1 : R) * seqProd (fun t => A t (q t) (q (t + 1))) 0 l ≠ 0)
      (fun i l hl => ?_) (fun l => ?_)
    · obtain ⟨q, hq0, hq⟩ := hl
      exact ⟨q, hq0, mul_seqProd_ne_zero_of_le (Nat.le_succ l) hq⟩
    · obtain ⟨i, j, hij⟩ : ∃ i j : n, (1 : R) * (seqProd A 0 l) i j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hmat l (by ext i j; simpa using hc i j)
      obtain ⟨q, hq0, hq⟩ := exists_path A l 0 1 i j hij
      exact ⟨i, q, hq0, hq⟩
  obtain ⟨i₀, hi₀⟩ := hbase
  -- Step by step, build the infinite path.
  have hstep := exists_ext_succ (A := A)
  choose nxt hnxt using hstep
  let g : (k : ℕ) → {p : n × R // Ext A k p.1 p.2} := fun k =>
    Nat.rec (motive := fun k => {p : n × R // Ext A k p.1 p.2}) ⟨(i₀, 1), hi₀⟩
      (fun k p => ⟨(nxt k p.val.1 p.val.2 p.property, p.val.2 * A k p.val.1 (nxt k p.val.1 p.val.2
        p.property)),
        hnxt k p.val.1 p.val.2 p.property⟩) k
  set idx : ℕ → n := fun k => (g k).val.1 with hidx
  set acc : ℕ → R := fun k => (g k).val.2 with hacc
  have hrec : ∀ k, acc (k + 1) = acc k * A k (idx k) (idx (k + 1)) := fun k => rfl
  have hacc0 : acc 0 = 1 := rfl
  -- The accumulated products are exactly the initial products of the path entries.
  set b : ℕ → R := fun k => A k (idx k) (idx (k + 1)) with hb
  have hbmem : ∀ k, b k ∈ I := fun k => hA k _ _
  have haccseq : ∀ k, acc k = seqProd b 0 k := by
    intro k
    induction k with
    | zero => exact hacc0
    | succ k ih => rw [hrec k, ih, seqProd_succ_last, Nat.zero_add]
  have haccne : ∀ k, acc k ≠ 0 := by
    intro k
    obtain ⟨q, -, hq⟩ := (g k).property 0
    simpa using hq
  obtain ⟨N, hN⟩ := hT b hbmem
  rw [seqProd_eq_listProd_zero] at hN
  exact haccne (N + 1) (by rw [haccseq]; exact hN)

end MatrixTNilpotent

end DartLean
