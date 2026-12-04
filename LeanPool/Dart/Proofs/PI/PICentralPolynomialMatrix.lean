/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PICentralPolynomialTrace
public import Mathlib.LinearAlgebra.Alternating.Basic

/-! # Razmyslov's central value for matrix rings

McConnell–Robson, *Noncommutative Noetherian Rings*, 13.5.5–13.5.10.  Everything here is stated
for *values* in a ring `R` (tuples `v w : Fin t → R`, `z : R`); the polynomials themselves, as
elements of `FreeIntAlgebra`, are in `PICentralPolynomial.lean`.

* `capelli v w = ∑_σ sgn σ · v_{σ0} w₀ v_{σ1} w₁ ⋯ v_{σ(t-1)} w_{t-1}` (the Capelli polynomial
  `c_{2t}`, M–R 13.5.5);
* `razVal v w z`: Razmyslov's transform `∇ c_{2t}` (M–R 13.5.9).  Every monomial `u · v_{σk} · u'`
  of `c_{2t}` is rotated cyclically so that `v_{σk}` comes last, and `z` is inserted before it:
  `u' · u · z · v_{σk}`, summed over `k`.

Main results, for `R = Mₘ(A)` with `A` commutative and `t = |m|²`:

* `razVal_matrix`: `razVal v w z = (tr z · tr (capelli v w)) • 1` — central (M–R 13.5.9);
* `exists_capelli_eq`: some evaluation of `capelli` has trace `1` (M–R 13.5.7), so that
  `razVal_matrix_eq_one`: some evaluation of `razVal` equals `1`.
-/

@[expose] public section



namespace DartLean

namespace CentralPoly

open Equiv

variable {R : Type*} [Ring R] {t : ℕ}

/-! ### Ordered products over `Fin t` -/

theorem prod_ofFn_eq_take_mul (a : Fin t → R) (k : Fin t) :
    (List.ofFn a).prod =
      ((List.ofFn a).take k).prod * a k * ((List.ofFn a).drop (k + 1)).prod := by
  have hk : (k : ℕ) < (List.ofFn a).length := by simp
  conv_lhs => rw [← List.take_append_drop k (List.ofFn a), List.prod_append,
    List.drop_eq_getElem_cons hk, List.prod_cons]
  simp [mul_assoc]

omit [Ring R] in
theorem take_ofFn_update {α : Type*} (a : Fin t → α) (k : Fin t) (b : α) :
    (List.ofFn (Function.update a k b)).take k = (List.ofFn a).take k := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [Function.update_of_ne]
  intro h
  simp only [List.length_take, List.length_ofFn] at h1
  exact absurd (congrArg Fin.val h) (by simp; omega)

omit [Ring R] in
theorem drop_ofFn_update (a : Fin t → R) (k : Fin t) (b : R) :
    (List.ofFn (Function.update a k b)).drop (k + 1) = (List.ofFn a).drop (k + 1) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  rw [Function.update_of_ne]
  intro h
  exact absurd (congrArg Fin.val h) (by simp; omega)

theorem prod_ofFn_update (a : Fin t → R) (k : Fin t) (b : R) :
    (List.ofFn (Function.update a k b)).prod =
      ((List.ofFn a).take k).prod * b * ((List.ofFn a).drop (k + 1)).prod := by
  rw [prod_ofFn_eq_take_mul _ k, take_ofFn_update, drop_ofFn_update, Function.update_self]

theorem prod_ofFn_eq_zero_of_adj (F : Fin t → R) (j : ℕ) (hj : j + 1 < t)
    (h : F ⟨j, by omega⟩ * F ⟨j + 1, hj⟩ = 0) : (List.ofFn F).prod = 0 := by
  have h1 : j < (List.ofFn F).length := by simp; omega
  have h2 : j + 1 < (List.ofFn F).length := by simp; omega
  rw [← List.take_append_drop j (List.ofFn F), List.prod_append, List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2, List.prod_cons, List.prod_cons]
  simp only [List.getElem_ofFn]
  rw [← mul_assoc (F _), h, zero_mul, mul_zero]

/-! ### The Capelli polynomial and its Razmyslov transform, as values -/

/-- The factor sequence `v_{σ j} w_j` of the `σ`-monomial of the Capelli polynomial. -/
def capFac (v w : Fin t → R) (σ : Perm (Fin t)) (j : Fin t) : R := v (σ j) * w j

/-- The Capelli polynomial `c_{2t}(v; w) = ∑_σ sgn σ · v_{σ0} w₀ ⋯ v_{σ(t-1)} w_{t-1}`. -/
def capelli (v w : Fin t → R) : R :=
  ∑ σ : Perm (Fin t), Perm.sign σ • (List.ofFn (capFac v w σ)).prod

/-- The rotated monomial: `w_k · (∏_{j>k} v_{σj} w_j) · (∏_{j<k} v_{σj} w_j) · z · v_{σk}`. -/
def rotVal (v w : Fin t → R) (z : R) (σ : Perm (Fin t)) (k : Fin t) : R :=
  w k * ((List.ofFn (capFac v w σ)).drop (k + 1)).prod *
    ((List.ofFn (capFac v w σ)).take k).prod * z * v (σ k)

/-- Razmyslov's transform of the Capelli polynomial (McConnell–Robson 13.5.9). -/
def razVal (v w : Fin t → R) (z : R) : R :=
  ∑ σ : Perm (Fin t), Perm.sign σ • ∑ k, rotVal v w z σ k

/-- Moving the rotated monomial back: `rotVal · s` and the Capelli monomial with `v_{σk}` replaced
by `z v_{σk} s` differ by a cyclic rotation `XY ↦ YX`. -/
theorem rotVal_mul_eq (v w : Fin t → R) (z s : R) (σ : Perm (Fin t)) (k : Fin t) :
    ∃ X Y : R, rotVal v w z σ k * s = X * Y ∧
      Y * X = (List.ofFn (capFac (Function.update v (σ k) (z * v (σ k) * s)) w σ)).prod := by
  refine ⟨w k * ((List.ofFn (capFac v w σ)).drop (k + 1)).prod,
    ((List.ofFn (capFac v w σ)).take k).prod * z * v (σ k) * s, by simp only [rotVal, mul_assoc],
    ?_⟩
  have hupd : capFac (Function.update v (σ k) (z * v (σ k) * s)) w σ =
      Function.update (capFac v w σ) k (z * v (σ k) * s * w k) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [capFac]
    · simp [capFac, Function.update_of_ne hj, Function.update_of_ne (σ.injective.ne hj)]
  rw [hupd, prod_ofFn_update]
  simp only [mul_assoc]

/-! ### Values in `Mₘ(A)` -/

variable {A : Type*} [CommRing A] {m : Type*} [Fintype m] [DecidableEq m]

/-- The Capelli polynomial with `w` fixed, as an `A`-alternating map in `v`. -/
noncomputable def capelliAlt (w : Fin t → Matrix m m A) :
    Matrix m m A [⋀^Fin t]→ₗ[A] Matrix m m A :=
  MultilinearMap.alternatization
    ((MultilinearMap.mkPiAlgebraFin A t (Matrix m m A)).compLinearMap
      fun k => LinearMap.mulRight A (w k))

theorem capelliAlt_apply (v w : Fin t → Matrix m m A) : capelliAlt w v = capelli v w := by
  rw [capelliAlt, MultilinearMap.alternatization_apply, capelli]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  rfl

omit [DecidableEq m] in
theorem trace_zsmul_units (u : ℤˣ) (X : Matrix m m A) : (u • X).trace = u • X.trace := by
  rw [Units.smul_def, Units.smul_def, Matrix.trace_smul]

/-- **McConnell–Robson 13.5.9.** `tr (∇c(v, w, z) · s) = tr z · tr s · tr c(v, w)`. -/
theorem trace_razVal_mul (ht : Fintype.card m * Fintype.card m = t)
    (v w : Fin t → Matrix m m A) (z s : Matrix m m A) :
    (razVal v w z * s).trace = z.trace * s.trace * (capelli v w).trace := by
  set β : Matrix m m A →ₗ[A] Matrix m m A :=
    (LinearMap.mulLeft A z).comp (LinearMap.mulRight A s) with hβ
  have hβv : ∀ x, β x = z * x * s := fun x => by simp [hβ, mul_assoc]
  have key := AlternatingMap.sum_update_eq_trace_smul (Matrix.stdBasis A m m)
    (by simpa [Fintype.card_prod] using ht.symm) (capelliAlt w) β v
  rw [trace_mulLeft_comp_mulRight] at key
  simp only [capelliAlt_apply, hβv] at key
  rw [show z.trace * s.trace * (capelli v w).trace = ((z.trace * s.trace) • capelli v w).trace by
    rw [Matrix.trace_smul, smul_eq_mul], ← key, Matrix.trace_sum]
  simp only [capelli, Matrix.trace_sum, trace_zsmul_units]
  rw [razVal, Finset.sum_mul, Matrix.trace_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, trace_zsmul_units, Finset.sum_mul, Matrix.trace_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨X, Y, h1, h2⟩ := rotVal_mul_eq v w z s σ k
  rw [h1, Matrix.trace_mul_comm, h2]

/-- **McConnell–Robson 13.5.9.** Razmyslov's transform of the Capelli polynomial is
central-valued on `Mₘ(A)`, `t = |m|²`: `∇c(v, w, z) = (tr z · tr c(v, w)) • 1`. -/
theorem razVal_matrix (ht : Fintype.card m * Fintype.card m = t)
    (v w : Fin t → Matrix m m A) (z : Matrix m m A) :
    razVal v w z = (z.trace * (capelli v w).trace) • (1 : Matrix m m A) := by
  refine matrix_eq_of_forall_trace_mul_eq fun s => ?_
  rw [trace_razVal_mul ht, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### Nonvanishing (McConnell–Robson 13.5.7) -/

theorem val_finRotate_succ {n : ℕ} (j : Fin (n + 1)) :
    ((finRotate (n + 1)) j).val = (j.val + 1) % (n + 1) := by
  rw [finRotate_apply, Fin.val_add_one]
  split_ifs with h
  · subst h; simp
  · have := j.isLt
    have : (j : ℕ) ≠ n := fun e => h (Fin.ext (by simp [e]))
    rw [Nat.mod_eq_of_lt (by omega)]

omit [Fintype m] in
theorem prod_range'_single_chain [Fintype m] (f : ℕ → m) (j : ℕ) : ∀ i : ℕ,
    ((List.range' i (j + 1)).map fun k => Matrix.single (f k) (f (k + 1)) (1 : A)).prod =
      Matrix.single (f i) (f (i + j + 1)) 1 := by
  induction j with
  | zero => intro i; simp [List.range'_succ]
  | succ j ih =>
    intro i
    rw [List.range'_succ, List.map_cons, List.prod_cons, ih, Matrix.single_mul_single_same,
      mul_one]
    congr 2
    omega

/-- The matrix-unit evaluation of McConnell–Robson 13.5.7: with `(p k, q k)` running through all
of `m × m`, `v k = e_{p k, q k}` and `w k = e_{q k, p (k+1)}` (indices mod `t`), only the identity
permutation contributes to the Capelli polynomial, which evaluates to `e_{p 0, p 0}`. -/
theorem exists_capelli_eq (ht : Fintype.card m * Fintype.card m = t) (a : m) :
    ∃ v w : Fin t → Matrix m m A, ∃ b : m, capelli v w = Matrix.single b b 1 := by
  classical
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
    have : 0 < Fintype.card m := Fintype.card_pos_iff.2 ⟨a⟩
    exact ⟨t - 1, by rw [← ht]; have := Nat.mul_pos this this; omega⟩
  set e : Fin (t' + 1) ≃ m × m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ht])).symm
  set p : Fin (t' + 1) → m := fun k => (e k).1
  set q : Fin (t' + 1) → m := fun k => (e k).2
  set v : Fin (t' + 1) → Matrix m m A := fun k => Matrix.single (p k) (q k) 1
  set w : Fin (t' + 1) → Matrix m m A :=
    fun k => Matrix.single (q k) (p (finRotate (t' + 1) k)) 1
  refine ⟨v, w, p 0, ?_⟩
  -- the identity permutation
  have hone : (List.ofFn (capFac v w 1)).prod = Matrix.single (p 0) (p 0) 1 := by
    set P : ℕ → m := fun k => p ⟨k % (t' + 1), Nat.mod_lt _ (by omega)⟩
    have hl : List.ofFn (capFac v w 1) =
        (List.range' 0 (t' + 1)).map fun k => Matrix.single (P k) (P (k + 1)) (1 : A) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range', capFac,
        Perm.coe_one, id, v, w, Matrix.single_mul_single_same, mul_one, P]
      simp only [List.length_ofFn] at h1
      congr 2
      · exact Fin.ext (by simp [Nat.mod_eq_of_lt h1])
      · exact Fin.ext (by rw [val_finRotate_succ]; simp)
    rw [hl, prod_range'_single_chain]
    simp [P]
  -- every other permutation contributes `0`
  have hother : ∀ σ : Perm (Fin (t' + 1)), σ ≠ 1 → (List.ofFn (capFac v w σ)).prod = 0 := by
    intro σ hσ
    by_contra hne
    have hq : ∀ j, q (σ j) = q j := by
      intro j
      by_contra hj
      exact hne (List.prod_eq_zero (List.mem_ofFn.2 ⟨j, by
        simp [capFac, v, w, Matrix.single_mul_single_of_ne _ _ _ _ hj]⟩))
    have hfac : ∀ j, capFac v w σ j =
        Matrix.single (p (σ j)) (p (finRotate (t' + 1) j)) 1 := by
      intro j
      simp only [capFac, v, w]
      rw [← hq j, Matrix.single_mul_single_same, mul_one]
    have hp : ∀ j : ℕ, (hj : j + 1 < t' + 1) →
        p (σ ⟨j + 1, hj⟩) = p ⟨j + 1, hj⟩ := by
      intro j hj
      by_contra hpj
      apply hne
      refine prod_ofFn_eq_zero_of_adj _ j hj ?_
      rw [hfac, hfac, Matrix.single_mul_single_of_ne]
      intro h
      apply hpj
      rw [← h]
      congr 1
      exact Fin.ext (by rw [val_finRotate_succ]; simp [Nat.mod_eq_of_lt hj])
    have hfix : ∀ i : Fin (t' + 1), i.val ≠ 0 → σ i = i := by
      intro i hi
      obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
      have h1 := hp j (by omega)
      have h2 := hq i
      have hi' : i = ⟨j + 1, by omega⟩ := Fin.ext hj
      rw [← hi'] at h1
      exact e.injective (Prod.ext h1 h2)
    apply hσ
    ext i
    by_cases hi : i.val = 0
    · by_contra h0
      have hσ0 : (σ i).val ≠ 0 := by
        intro h
        exact h0 (by simp only [Perm.coe_one, id]; omega)
      have := hfix (σ i) hσ0
      exact h0 (by rw [σ.injective this]; rfl)
    · simp [hfix i hi]
  rw [capelli, Finset.sum_eq_single (1 : Perm (Fin (t' + 1)))]
  · rw [hone, Perm.sign_one, one_smul]
  · intro σ _ hσ
    rw [hother σ hσ, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Some evaluation of Razmyslov's central polynomial on `Mₘ(A)` (`m` nonempty) is `1`. -/
theorem exists_razVal_eq_one (ht : Fintype.card m * Fintype.card m = t) (a : m) :
    ∃ v w : Fin t → Matrix m m A, ∃ z : Matrix m m A, razVal v w z = 1 := by
  obtain ⟨v, w, b, h⟩ := exists_capelli_eq (A := A) ht a
  refine ⟨v, w, Matrix.single b b 1, ?_⟩
  rw [razVal_matrix ht, h, Matrix.trace_single_eq_same, mul_one, one_smul]

end CentralPoly

end DartLean
