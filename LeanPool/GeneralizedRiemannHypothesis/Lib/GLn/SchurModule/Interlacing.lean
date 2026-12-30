/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Finsupp.Pointwise
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.Bordering

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Leading exponent in a row interlaces; leading coefficient is again semi-invariant. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero
open MvPolynomial Finset Finsupp Algebra MonomialOrder

namespace PolyRep

variable {Φ m R} [CommRing R] {c : m → Φ} {x l f}
attribute [local simp] borelMul coeff_map mul_assoc algHom prod single_apply mul_pow ite_apply
attribute [local simp ←] map_pow map_prod C_pow Finsupp.sum.eq_1 pow_mul

/-- Let the exponents `n` and `γ` agree outside the columns `i` and `i + 1` and have the same sum
`n i + n (i + 1) = γ i + γ (i + 1)`, in the pointwise form that a comparison of coefficients
gives. If `n i ≤ γ i` and `n ≠ γ`, then `γ` is below `n` for `columnOrder`. -/
private lemma columnOrder_lt_of_forall_add_ite_eq {γ n : ℕ →₀ ℕ} {i : ℕ}
    (h_eq : ∀ a : ℕ, (if i + 1 = a then n i else 0) + ((if i = a then n (i + 1) else 0) + n a) =
      (if i + 1 = a then γ i else 0) + ((if i = a then γ (i + 1) else 0) + γ a))
    (h_le : n i ≤ γ i) (h_ne : n ≠ γ) : γ ≺[columnOrder] n := by
  have h_sum : n (i + 1) + n i = γ (i + 1) + γ i := by simpa using h_eq i
  have h_off (a : ℕ) (ha : a ≠ i) (ha' : a ≠ i + 1) : n a = γ a := by
    simpa [Ne.symm ha, Ne.symm ha'] using h_eq a
  -- `n i = γ i` would force `n = γ`, so `n i < γ i` and hence `γ (i + 1) < n (i + 1)`.
  have h_lt_i : n i < γ i := by
    refine h_le.lt_of_ne fun h_eq_i ↦ h_ne (Finsupp.ext fun a ↦ ?_)
    rcases eq_or_ne a i with rfl | ha
    · exact h_eq_i
    rcases eq_or_ne a (i + 1) with rfl | ha'
    · lia
    exact h_off a ha ha'
  have h_lt_succ : γ (i + 1) < n (i + 1) := by lia
  exact columnOrder_lt_of_eq_above (i + 1) n (fun a ha ↦ (h_off a (by lia) (by lia)).symm) h_lt_succ

/-- Interlacing: for f in ∇ of weight l, the leading exponent γ of f in the variables of row x
(order `PolyRep.columnOrder`; γ = 0 if f = 0) satisfies γ(i) ≤ l(c x, i) − l(c x, i+1), truncated at
0, for all i. -/
lemma degree_rowExpansion_mem_interlacing (hf : f ∈ nabla R c l) :
    columnOrder.degree (rowExpansion x f) ∈ interlacing (l.curry (c x)) := by
  classical
  -- Let `v, v'` be the columns `i, i + 1` of the colour of `x`. Semi-invariance under the block
  -- `!![s, -1; 0, T]` gives `f (s v + s T v', -v) = s ^ l i * T ^ l (i + 1) * f (v + T v', v')`.
  -- On the left `T` enters only as `s T`, so no term has more `T` than `s`. On the right, if
  -- `G X_x ^ γ` is the leading term of `f` in row `x`, then `G` is a coefficient of
  -- `T ^ (l (i + 1) + γ i) * s ^ l i`.
  set γ : ℕ →₀ ℕ := columnOrder.degree (rowExpansion x f)
  suffices h_bound : ∀ i : ℕ, γ i ≤ l.curry (c x) i - l.curry (c x) (i + 1) by
    refine Finset.mem_Icc.2 ⟨_root_.zero_le, Finsupp.le_def.2 ?_⟩
    simpa only [Finsupp.tsub_apply, Finsupp.comapDomain_apply] using h_bound
  intro i
  rw [Finsupp.curry_apply, Finsupp.curry_apply]
  by_contra! h_lt : l (c x, i) - l (c x, i + 1) < γ i
  -- As `γ ≠ 0`, the polynomial `rowExpansion x f` is not zero, nor is its leading coefficient `G`.
  have hG : (rowExpansion x f).coeff γ ≠ 0 := by grind [degree_zero, coeff_degree_eq_zero_iff]
  -- Coefficients lie in `P`, polynomials in `s` and `T`: `T` is `Polynomial.X` and `s` is `.C .X`.
  -- `θ` replaces `v` by `v + T v'` in the rows other than `x`.
  let P : Type _ := Polynomial (Polynomial (MatrixPoly {a // a ≠ x} R))
  let θ : MatrixPoly {a // a ≠ x} R →ₐ[R] P :=
    aeval fun y ↦ .CC (X y) + .X * .CC (single (c x, i) (X (y.1, i + 1)) (c y.1, y.2))
  have hθ (p : MatrixPoly {a // a ≠ x} R) : (θ p).coeff 0 = .C p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [P, θ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]
    | mul_X p y hp =>
      have h_X : (θ (X y)).coeff 0 = .C (X y) := by simp [P, θ]
      rw [map_mul, Polynomial.mul_coeff_zero, hp, h_X, map_mul]
  -- `Ψ` does the same in row `x`, at `v = 0` and `v' = X i * X (i + 1)`.
  let Ψ : MatrixPoly m R →ₐ[R] MvPolynomial ℕ P :=
    (aevalTower ((mapAlgHom θ).comp
        (algHom R (MatrixPoly {a // a ≠ x} R) (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R)))) fun j ↦
        (C Polynomial.X * X (i + 1)) ^ single i 1 j * X i ^ single (i + 1) 1 j * X j).comp
      (rowExpansion x).toAlgHom
  -- `b` is the identity matrix but for the block `!![s, -1; 0, T]`.
  let b : Φ × ℕ × ℕ → MvPolynomial ℕ P := fun (τ, j, k) ↦
    single j (C (.C .X ^ single (c x, i) 1 (τ, j) * .X ^ single (c x, i + 1) 1 (τ, j))) k -
      single (c x, i) (single (j + 1) 1 k) (τ, j)
  -- `Ψ` sends `X_x ^ γ` to `T ^ γ i` times the monomial of exponent `δ`.
  let δ : ℕ →₀ ℕ := single (i + 1) (γ i) + (single i (γ (i + 1)) + γ)
  -- Left side: the substitution factors through `scale : T ↦ s T`. An entry of `y b` (`y = Ψ ∘ X`)
  -- is `scale` of the entry of `y` plus the value at `T = 0` of the entry of `y b - y`.
  let scale : P →ₐ[R] P :=
    .restrictScalars R (Polynomial.aeval (R := Polynomial (MatrixPoly {a // a ≠ x} R)) (.C .X * .X))
  have h_factor : aeval (borelMul c b (Ψ ∘ X)) = (mapAlgHom scale).comp
      (aeval (mapAlgHom (Polynomial.aeval 0) ∘ (borelMul c b (Ψ ∘ X) - Ψ ∘ X) + Ψ ∘ X)) := by
    refine algHom_ext fun ⟨y, j⟩ ↦ ?_
    -- Casework on the row `y` and on the column `j` against `i` and `i + 1`; each case is a ring
    -- identity.
    by_cases hy : y = x
    · simp +zetaDelta only [ne_eq, single_apply, Prod.mk.injEq, ite_and, pow_ite, pow_one,
        pow_zero, mul_ite, ite_mul, one_mul, mul_one, Polynomial.X_mul_C, algHom, mul_assoc,
        rowExpansion, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_trans, hy, aeval_X,
        borelMul, Function.comp_apply, renameEquiv_apply, Equiv.coe_trans, Equiv.prodCongr_apply,
        Equiv.Perm.coe_one, rename_X, Prod.map_apply, Equiv.optionSubtypeNe_symm_apply,
        ↓reduceDIte, id_eq, optionProdEquiv_mk_none, sumAlgEquiv_X_inl, aevalTower_X, ↓reduceIte,
        mul_sub, mul_zero, sum_sub_distrib, Finset.sum_ite_eq', mem_range, lt_add_iff_pos_right,
        Order.lt_one_iff, Finset.sum_ite_eq, Order.lt_add_one_iff, Nat.left_eq_add, one_ne_zero,
        map_comp_sub, Pi.add_apply, Pi.sub_apply, mapAlgHom_apply, map_sub,
        AlgHom.coe_restrictScalars, map_add]
      split_ifs <;> subst_vars <;> simp_all [sub_eq_zero, mul_assoc] <;> ring
    · simp +zetaDelta only [ne_eq, single_apply, Prod.mk.injEq, ite_and, pow_ite, pow_one,
        pow_zero, mul_ite, ite_mul, one_mul, mul_one, Polynomial.X_mul_C, algHom, mul_assoc,
        rowExpansion, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_trans, aeval_X,
        borelMul, Function.comp_apply, renameEquiv_apply, Equiv.coe_trans, Equiv.prodCongr_apply,
        Equiv.Perm.coe_one, rename_X, Prod.map_apply, Equiv.optionSubtypeNe_symm_apply, hy,
        ↓reduceDIte, id_eq, optionProdEquiv_mk_some, sumAlgEquiv_X_inr, aevalTower_C,
        IsScalarTower.coe_toAlgHom', algebraMap_eq, mapAlgHom_apply, map_C, RingHom.coe_coe,
        mul_sub, mul_zero, sum_sub_distrib, Finset.sum_ite_eq', mem_range,
        lt_add_iff_pos_right, Order.lt_one_iff, ↓reduceIte, sum_ite_irrel, Finset.sum_ite_eq,
        Order.lt_add_one_iff, sum_const_zero, map_comp_sub, Pi.add_apply, Pi.sub_apply, map_sub,
        map_mul, map_add, Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_X, C_0,
        add_zero, AlgHom.coe_restrictScalars]
      split_ifs <;> subst_vars <;> first | omega | simp_all
      ring
  -- After `T ↦ s T` the coefficient of `T ^ a` is divisible by `s ^ a`.
  have h_scale (p : P) {a k : ℕ} (hk : k < a) : ((scale p).coeff a).coeff k = 0 := by
    simp [P, scale, ← Polynomial.comp_eq_aeval, Polynomial.coeff_mul_X_pow', hk.not_ge]
  have h_left : (((aeval (borelMul c b (Ψ ∘ X)) f).coeff δ).coeff (l (c x, i + 1) + γ i)).coeff
      (l (c x, i)) = 0 := by
    have h_deg_lt : l (c x, i) < l (c x, i + 1) + γ i := by lia
    rw [h_factor, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    exact h_scale _ h_deg_lt
  -- Right side: the weight factor, and the coefficient of `T ^ γ i` at `δ` in `Ψ f`.
  have h_weight :
      (l.prod fun p k ↦ b (p.1, p.2, p.2) ^ k) = C (.C .X ^ l (c x, i) * .X ^ l (c x, i + 1)) := by
    -- The flags stop `simp` from splitting the powers `s ^ [p = (c x, i)]` into cases, and from
    -- rewriting `C (a ^ n)` as `C a ^ n`.
    simp [b, prod_mul_distrib, -pow_ite, -Prod.mk.injEq, prod_pow_eq_pow_sum, ↓if_mem_support, prod,
      single_apply, mul_pow, ← pow_mul, -C_pow]
  have h_top : (((Ψ f).coeff δ).coeff (γ i)).coeff 0 = (rowExpansion x f).coeff γ := by
    -- Expand `f` along row `x` and apply `Ψ` term by term; only the term of `γ` contributes.
    have h_expand : (Ψ f).coeff δ = ∑ n ∈ (rowExpansion x f).support,
        θ ((rowExpansion x f).coeff n) *
          (.X ^ n i * (X (i + 1) ^ n i * (X i ^ n (i + 1) * monomial n 1) : MvPolynomial ℕ P).coeff
            δ) := by
      -- Flags as in `h_weight`.
      simp [Ψ, aevalTower, eval₂_eq, prod_mul_distrib, -pow_ite, prod_pow_eq_pow_sum,
        ↓if_mem_support, algHom, single_apply, mul_pow, ← map_pow, mul_assoc, ← pow_mul, ← map_prod,
        -C_pow]
    rw [h_expand, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single γ]
    · simp [P, δ, hθ, X_pow_eq_monomial, Polynomial.coeff_mul_X_pow']
    · -- Another exponent `n` reaching `δ` with `n i ≤ γ i` has `n i < γ i`, hence
      -- `γ (i + 1) < n (i + 1)` and equal entries beyond: it exceeds the leading exponent `γ`.
      intro n hn hne
      have h_not_lt : ¬ γ ≺[columnOrder] n := fun h_lt ↦
        MvPolynomial.mem_support_iff.mp hn (coeff_eq_zero_of_lt h_lt)
      -- The term of `n` is nonzero only if `n` reaches `δ` with `n i ≤ γ i`.
      suffices h_vanish : (∀ a : ℕ,
          (if a = i + 1 then γ i else 0) + ((if a = i then γ (i + 1) else 0) + γ a) =
            (if a = i + 1 then n i else 0) + ((if a = i then n (i + 1) else 0) + n a)) →
          n i ≤ γ i → ((θ ((rowExpansion x f).coeff n)).coeff (γ i - n i)).coeff 0 = 0 by
        simpa [P, δ, X_pow_eq_monomial, Polynomial.coeff_mul_X_pow', Finsupp.ext_iff,
          apply_ite (fun p : P ↦ p.coeff (γ i)),
          apply_ite (fun p : Polynomial (MatrixPoly {a // a ≠ x} R) ↦ p.coeff 0),
          DFunLike.ite_apply, single_apply, ite_apply, ite_eq_right_iff] using h_vanish
      intro h_shape h_le
      exact absurd (columnOrder_lt_of_forall_add_ite_eq
        (fun a ↦ by simpa only [eq_comm (a := a)] using (h_shape a).symm) h_le hne) h_not_lt
    · intro hγ
      exact absurd (MvPolynomial.mem_support_iff.mpr hG) hγ
  -- By semi-invariance the coefficient in `h_left` is the one in `h_top`, so `G = 0`.
  apply hG
  rw [← h_top, ← h_left, GRH.mem_nabla.mp hf (MvPolynomial ℕ P) b (Ψ ∘ X), h_weight, ← aeval_unique]
  -- `← map_pow` gathers powers inside `C`, which `C_pow` would undo.
  simp [P, Polynomial.coeff_X_pow_mul', ← map_pow, mul_assoc, -C_pow]

lemma HasLeadingTerm.leadingCoeff_mem_nabla (hf :
  f ∈ nabla R c ((columnOrder.degree (rowExpansion x f)).mapDomain (c x, ·) + l)) :
  columnOrder.leadingCoeff (rowExpansion x f) ∈ nabla R (c ∘ (↑)) l := by
  have H := GRH.mem_nabla.1 hf _ (C ∘ C ∘ @X R _ _) ((mapAlgHom (aeval X)).comp (rowExpansion
    x).toAlgHom ∘ @X R _ _); rw [← aeval_unique, (algHom_ext (by simp [rowExpansion]; aesop) :
    aeval _ = (aevalTower ((algHom ..).comp (aeval (borelMul (c ∘ (↑)) (C ∘ @X R _ _) X)))
    (borelMul c (C ∘ C ∘ @X R _ _) (X ·.2) ⟨x, ·⟩)).comp (rowExpansion x).toAlgHom)] at H
  refine (IsRegular.right · ((sum (fun n ↦ mul of_monomial (prod fun j ↦ by
    simpa only [pow_eq_prod_const] using! prod fun _ ↦ sum (fun _ ↦ mul of_monomial of_monomial) j
      (by grind [columnOrder_lt_of_eq_above j]))) _ ?_ ?_).2.symm.trans
      ((congrArg (AddMonoidAlgebra.coeff · _) H).trans ?_)))
    (by simpa using .monomial (.prod (by simp))) <;> simp_all [leadingCoeff, ↓prod_add_index',
    pow_add, ↓prod_mapDomain_index, ← C_mul', lt_iff_le_and_ne] <;> grind [columnOrder.le_degree]

end PolyRep

end GRH
