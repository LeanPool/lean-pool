/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.FourExponentials.ExistsIteratedDerivPresentation
public import LeanPool.FourExponentials.ExistsModByMonicLengthLe
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs

/-!
# Reduced presentations

In the setting of `FourExponentials.exists_iteratedDeriv_presentation`, let moreover
$Q\in\mathbb{Z}[X][Y]$ be
monic in $Y$ with $\varphi(Q)=0$.
There is $c\in\mathbb{N}$ such that for all $S,T,M,a,b,m\in\mathbb{N}$ there are $\Lambda\neq0$ with
$|\Lambda|\le c^{\,c(1+m+S+T(a+b))}$ and $R_{ijh\mu\nu}\in\mathbb{Z}[X][Y]$ ($i<S$, $j,h<T$,
$\mu<M$, $\nu<\deg_YQ$) of $Y$-degree less than $\deg_YQ$ and $X$-degree at most $M+c(1+m+S)$, and
of length at most
$$ c^{\,c(1+m+S+T(a+b))}\,(1+m+S+T+a+b)^{c(1+m+S)}, $$
such that for every integer array $q$
$$ \Lambda\,F_q^{(m)}(ay_1+by_2)
=\varphi\Bigl(\sum_{i,j,h,\mu,\nu}q(i,j,h,\mu,\nu)\,R_{ijh\mu\nu}\Bigr), $$
where $F_q$ is formed with $T$ in place of $2N$.

Source: A step of the proofs of [Wal73, Lemmes 4 and 7].

## References

* [Wal73] M. Waldschmidt, *Solution du huitième problème de Schneider*, J. Number Theory 5 (1973),
  191–202.

From `Diaz/Mirror/exists_iteratedDeriv_reduced_presentation.lean` of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) at `465147a`, where it mirrors the
proof accepted on Prove2Me as `FourExp.exists_iteratedDeriv_reduced_presentation`.
-/

@[expose] public section

namespace FourExponentials

namespace ExistsIteratedDerivReducedPresentation

open Polynomial

/-- The monomial `X^μ Y^ν` has length one. -/
lemma length_monomial (μ ν : ℕ) :
    ∑ k ∈ (C (X ^ μ) * X ^ ν : ℤ[X][X]).support,
      ∑ i ∈ ((C (X ^ μ) * X ^ ν : ℤ[X][X]).coeff k).support,
        (((C (X ^ μ) * X ^ ν : ℤ[X][X]).coeff k).coeff i).natAbs = 1 := by
  rw [C_mul_X_pow_eq_monomial, support_monomial _ (pow_ne_zero _ X_ne_zero), Finset.sum_singleton,
    coeff_monomial_same, support_X_pow, Finset.sum_singleton, coeff_X_pow_self]
  rfl

/-- Multiplying by `X^μ Y^ν` raises the `X`-degrees of the coefficients by at most `μ` and the
`Y`-degree by at most `ν`. -/
lemma monomial_mul_degrees (P : ℤ[X][X]) (μ ν : ℕ) {e n : ℕ}
    (he : ∀ k, (P.coeff k).natDegree ≤ e) (hn : P.natDegree ≤ n) :
    (∀ k, ((C (X ^ μ) * X ^ ν * P).coeff k).natDegree ≤ μ + e) ∧
      (C (X ^ μ) * X ^ ν * P).natDegree ≤ ν + n := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    refine natDegree_mul_le.trans ?_
    split_ifs
    · exact add_le_add (natDegree_X_pow_le μ) (he _)
    · rw [natDegree_zero, add_zero]
      exact (natDegree_X_pow_le μ).trans (Nat.le_add_right μ e)
  · calc (C (X ^ μ) * X ^ ν * P).natDegree
        ≤ (C (X ^ μ) * X ^ ν : ℤ[X][X]).natDegree + P.natDegree := natDegree_mul_le
      _ ≤ ((C (X ^ μ) : ℤ[X][X]).natDegree + (X ^ ν : ℤ[X][X]).natDegree) + P.natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ (0 + ν) + n := by
          gcongr
          · exact (natDegree_C _).le
          · exact natDegree_X_pow_le ν
      _ = ν + n := by ring

end ExistsIteratedDerivReducedPresentation

/-- Reduced presentations modulo `Q` of the derivatives of the auxiliary exponential polynomial at
the grid points, with `X`-degrees at most `M + c deg(S, T, a, m)`: the conclusion of
`reduce_presentation`, and the hypothesis of the steps that follow it in the column case. -/
abbrev ReducedPresentations (x₁ x₂ y₁ y₂ ω ω₁ : ℂ) (Q : Polynomial (Polynomial ℤ))
    (deg : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ S T M a b m : ℕ, ∃ Λ : ℂ, Λ ≠ 0 ∧
    ‖Λ‖ ≤ (c : ℝ) ^ (c * (1 + m + S + T * (a + b))) ∧
    ∃ R : Fin S → Fin T → Fin T → Fin M → Fin Q.natDegree → Polynomial (Polynomial ℤ),
      (∀ i j k μ ν, (R i j k μ ν).natDegree < Q.natDegree) ∧
      (∀ i j k μ ν, ∑ r ∈ (R i j k μ ν).support, ∑ h ∈ ((R i j k μ ν).coeff r).support,
          (((R i j k μ ν).coeff r).coeff h).natAbs ≤
        c ^ (c * (1 + m + S + T * (a + b))) * (1 + m + S + T + a + b) ^ (c * (1 + m + S))) ∧
      (∀ i j k μ ν r, ((R i j k μ ν).coeff r).natDegree ≤ M + c * deg S T a m) ∧
      ∀ q : Fin S → Fin T → Fin T → Fin M → Fin Q.natDegree → ℤ,
        Λ * iteratedDeriv m (fun z : ℂ => ∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T,
            (∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
              ((q i j k μ ν : ℤ) : ℂ) * ω ^ (μ : ℕ) * ω₁ ^ (ν : ℕ)) * z ^ (i : ℕ) *
              Complex.exp ((((j : ℕ) : ℂ) * x₁ + ((k : ℕ) : ℂ) * x₂) * z))
          ((a : ℂ) * y₁ + (b : ℂ) * y₂) =
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁
          (∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T, ∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
            Polynomial.C (Polynomial.C (q i j k μ ν)) * R i j k μ ν)

/-- A larger degree budget keeps reduced presentations. -/
theorem ReducedPresentations.mono {x₁ x₂ y₁ y₂ ω ω₁ : ℂ} {Q : Polynomial (Polynomial ℤ)}
    {deg deg' : ℕ → ℕ → ℕ → ℕ → ℕ} (h : ∀ S T a m, deg S T a m ≤ deg' S T a m)
    (hp : ReducedPresentations x₁ x₂ y₁ y₂ ω ω₁ Q deg) :
    ReducedPresentations x₁ x₂ y₁ y₂ ω ω₁ Q deg' := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨c, fun S T M a b m => ?_⟩
  obtain ⟨Λ, hΛ, hΛn, R, hRd, hRl, hRx, hR⟩ := hc S T M a b m
  exact ⟨Λ, hΛ, hΛn, R, hRd, hRl, fun i j k μ ν r =>
    (hRx i j k μ ν r).trans (Nat.add_le_add_left (Nat.mul_le_mul_left c (h S T a m)) M), hR⟩

open Polynomial ExistsIteratedDerivReducedPresentation in
/-- **Reduction modulo `Q`.** Presentations of the derivatives whose degrees in `X` and in `Y` are
at most `c deg(S, T, a, m)`, with `1 ≤ deg(S, T, a, m) ≤ 1 + m + S + T (a + b)`, give reduced
presentations modulo a monic `Q` with `φ(Q) = 0`: take `R_{ijkμν} = (X^μ Y^ν P_{ijk}) mod Q`.
Since `φ(Q) = 0`, `φ(R_{ijkμν}) = ω^μ ω₁^ν φ(P_{ijk})`. The product `X^μ Y^ν P_{ijk}` has
`Y`-degree at most `ν + c₄ deg` with `ν < deg Q`, so the reduction multiplies the length by at most
`C₀^(deg Q + c₄ deg)` and adds at most `C₀ (ν + c₄ deg)` to the `X`-degrees, which one constant
`c ≥ C₀, c₄` absorbs. -/
theorem reduce_presentation (x₁ x₂ y₁ y₂ ω ω₁ : ℂ) (Q : Polynomial (Polynomial ℤ)) (hQm : Q.Monic)
    (hQroot : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ Q = 0)
    (deg : ℕ → ℕ → ℕ → ℕ → ℕ) (hdeg1 : ∀ S T a m, 1 ≤ deg S T a m)
    (hdegX : ∀ S T a b m, deg S T a m ≤ 1 + m + S + T * (a + b))
    (hpres :
      ∃ c : ℕ, ∀ S T a b m : ℕ, ∃ Λ : ℂ, Λ ≠ 0 ∧ ‖Λ‖ ≤ (c : ℝ) ^ (c * (1 + m + S + T * (a + b))) ∧
        ∃ P : Fin S → Fin T → Fin T → Polynomial (Polynomial ℤ),
          (∀ i j k, ∑ r ∈ (P i j k).support, ∑ h ∈ ((P i j k).coeff r).support,
              (((P i j k).coeff r).coeff h).natAbs ≤
            c ^ (c * (1 + m + S + T * (a + b))) * (1 + m + S + T + a + b) ^ (c * (1 + m + S))) ∧
          (∀ i j k r, ((P i j k).coeff r).natDegree ≤ c * deg S T a m) ∧
          (∀ i j k, (P i j k).natDegree ≤ c * deg S T a m) ∧
          ∀ f : Fin S → Fin T → Fin T → ℂ,
            Λ * iteratedDeriv m (fun z : ℂ => ∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T,
                f i j k * z ^ (i : ℕ) * Complex.exp ((((j : ℕ) : ℂ) * x₁ + ((k : ℕ) : ℂ) * x₂) * z))
              ((a : ℂ) * y₁ + (b : ℂ) * y₂) =
            ∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T,
              f i j k *
                Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (P i j k)) :
    ReducedPresentations x₁ x₂ y₁ y₂ ω ω₁ Q deg := by
  obtain ⟨c₄, h4⟩ := hpres
  obtain ⟨C₀, h3⟩ := Transcendence.exists_modByMonic_length_le Q
  -- `Q ≠ 1`, since `φ(Q) = 0`
  have hQ1 : Q ≠ 1 := by
    rintro rfl
    rw [eval₂_one] at hQroot
    exact one_ne_zero hQroot
  refine ⟨C₀ + Q.natDegree + 2 * c₄ + C₀ * Q.natDegree + C₀ * c₄ + 1,
    fun S T M a b m => ?_⟩
  set c := C₀ + Q.natDegree + 2 * c₄ + C₀ * Q.natDegree + C₀ * c₄ + 1 with hc
  obtain ⟨Λ, hΛ, hΛn, P, hPl, hPx, hPy, hPid⟩ := h4 S T a b m
  set X' := 1 + m + S + T * (a + b) with hX'
  set Y' := 1 + m + S + T + a + b with hY'
  set Z' := deg S T a m with hZ'
  set Z := 1 + m + S with hZ
  have hZ'1 : 1 ≤ Z' := hdeg1 S T a m
  have hZX : Z' ≤ X' := hdegX S T a b m
  have hZY : 1 ≤ Y' := by omega
  have hc1 : 1 ≤ c := by omega
  refine ⟨Λ, hΛ, ?_, fun i j k μ ν => (C (X ^ (μ : ℕ)) * X ^ (ν : ℕ) * P i j k) %ₘ Q,
    fun i j k μ ν => natDegree_modByMonic_lt _ hQm hQ1, fun i j k μ ν => ?_,
    fun i j k μ ν r => ?_, fun q => ?_⟩
  · -- the factor `Λ`: `c₄^(c₄ X') ≤ c^(c X')`
    refine hΛn.trans ?_
    calc (c₄ : ℝ) ^ (c₄ * X') ≤ (c : ℝ) ^ (c₄ * X') :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : c₄ ≤ c)) _
      _ ≤ (c : ℝ) ^ (c * X') :=
          pow_le_pow_right₀ (by exact_mod_cast hc1) (Nat.mul_le_mul_right _ (by omega))
  · -- the length: `C₀^(deg Q + c₄ Z') c₄^(c₄ X') Y'^(c₄ Z) ≤ c^(c X') Y'^(c Z)`
    obtain ⟨hsx, hsy⟩ := monomial_mul_degrees (P i
        j k) μ ν (hPx i j k) (hPy i j k)
    have hν : (ν : ℕ) + c₄ * Z' ≤ Q.natDegree + c₄ * Z' := by have := ν.isLt; omega
    have hmul := Transcendence.length_mul_le
      (C (X ^ (μ : ℕ)) * X ^ (ν : ℕ)) (P i j k)
    rw [length_monomial, one_mul] at hmul
    refine ((h3 _ _ _ _ (hmul.trans (hPl i j k)) hsx (hsy.trans hν)).1).trans ?_
    have hexp1 : Q.natDegree + c₄ * Z' + c₄ * X' ≤ c * X' := by
      have h1 : Q.natDegree ≤ Q.natDegree * X' := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : c₄ * Z' ≤ c₄ * X' := Nat.mul_le_mul_left _ hZX
      have h3 := Nat.mul_le_mul_right X' (show Q.natDegree + c₄ + c₄ ≤ c by omega)
      rw [Nat.add_mul, Nat.add_mul] at h3
      omega
    calc C₀ ^ (Q.natDegree + c₄ * Z') * (c₄ ^ (c₄ * X') * Y' ^ (c₄ * Z))
        ≤ c ^ (Q.natDegree + c₄ * Z') * (c ^ (c₄ * X') * Y' ^ (c₄ * Z)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = c ^ (Q.natDegree + c₄ * Z' + c₄ * X') * Y' ^ (c₄ * Z) := by ring
      _ ≤ c ^ (c * X') * Y' ^ (c * Z) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hc1 hexp1)
            (Nat.pow_le_pow_right hZY (Nat.mul_le_mul_right _ (by omega)))
  · -- the `X`-degree: `μ + c₄ Z' + C₀ (ν + c₄ Z') ≤ M + c Z'`
    obtain ⟨hsx, hsy⟩ := monomial_mul_degrees (P i
        j k) μ ν (hPx i j k) (hPy i j k)
    have hmul := Transcendence.length_mul_le
      (C (X ^ (μ : ℕ)) * X ^ (ν : ℕ)) (P i j k)
    rw [length_monomial, one_mul] at hmul
    refine ((h3 _ _ _ _ (hmul.trans (hPl i j k)) hsx hsy).2 r).trans ?_
    have hμ : (μ : ℕ) ≤ M := μ.isLt.le
    have hν : (ν : ℕ) ≤ Q.natDegree := ν.isLt.le
    have h1 : C₀ * ((ν : ℕ) + c₄ * Z') ≤ C₀ * Q.natDegree * Z' + C₀ * c₄ * Z' := by
      have e1 : C₀ * (ν : ℕ) ≤ C₀ * Q.natDegree * Z' :=
        (Nat.mul_le_mul_left C₀ hν).trans (Nat.le_mul_of_pos_right _ hZ'1)
      have e2 : C₀ * ((ν : ℕ) + c₄ * Z') = C₀ * ν + C₀ * c₄ * Z' := by ring
      omega
    have h2 := Nat.mul_le_mul_right Z' (show c₄ + C₀ * Q.natDegree + C₀ * c₄ ≤ c by omega)
    rw [Nat.add_mul, Nat.add_mul] at h2
    omega
  · -- the identity: `φ((X^μ Y^ν P) mod Q) = ω^μ ω₁^ν φ(P)` because `φ(Q) = 0`
    have key := hPid (fun i j k => ∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
      ((q i j k μ ν : ℤ) : ℂ) * ω ^ (μ : ℕ) * ω₁ ^ (ν : ℕ))
    refine key.trans ?_
    have hφ : ∀ (P : ℤ[X][X]) (μ ν : ℕ),
        eval₂ (eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ ((C (X ^ μ) * X ^ ν * P) %ₘ Q) =
          ω ^ μ * ω₁ ^ ν * eval₂ (eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ P := by
      intro P μ ν
      have h := congrArg (eval₂ (eval₂RingHom (Int.castRingHom ℂ) ω) ω₁)
        (modByMonic_add_div (C (X ^ μ) * X ^ ν * P) Q)
      rw [eval₂_add, eval₂_mul, hQroot, zero_mul, add_zero] at h
      rw [h]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow, coe_eval₂RingHom]
    simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, hφ, coe_eval₂RingHom, Int.coe_castRingHom,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
    ring

/-- Write `φ(P) = P(ω, ω₁)`. Take `R_{ijkμν} = (X^μ Y^ν P_{ijk}) mod Q`, where `P_{ijk}` and `Λ`
come from the presentation of the derivatives with coefficients `f_{ijk} = ∑ q_{ijkμν} ω^μ ω₁^ν`.
Since `φ(Q) = 0`, `φ(R_{ijkμν}) = ω^μ ω₁^ν φ(P_{ijk})`, which gives the identity after summing
against `q_{ijkμν}`. The remainder has `Y`-degree below `deg Q`. The
product `X^μ Y^ν P_{ijk}` has length at most that of `P_{ijk}`, `X`-degrees at most
`μ + c₄ (1 + m + S)` and `Y`-degree at most `ν + c₄ (1 + m + S)` with `ν < deg Q`, so the
reduction modulo `Q` multiplies the length by at most `C₀^(deg Q + c₄ (1 + m + S))` and adds at
most `C₀ (ν + c₄ (1 + m + S))` to the `X`-degrees. All of this is absorbed into one constant
`c ≥ C₀, c₄`, using `1 + m + S ≤ 1 + m + S + T (a + b)`. -/
theorem exists_iteratedDeriv_reduced_presentation
    (x₁ x₂ y₁ y₂ : ℂ)
    (hexp : ∀ i j : Fin 2, IsAlgebraic ℚ (Complex.exp (![x₁, x₂] i * ![y₁, y₂] j)))
    (ω ω₁ : ℂ) (Q : Polynomial (Polynomial ℤ)) (hQm : Q.Monic)
    (hQroot : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ Q = 0)
    (D : Polynomial (Polynomial ℤ)) (E G : Fin 2 → Polynomial (Polynomial ℤ))
    (H : Fin 2 → Fin 2 → Polynomial (Polynomial ℤ))
    (hD : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D ≠ 0)
    (hE : ∀ i, ![x₁, x₂] i * Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (E i))
    (hG : ∀ j, ![y₁, y₂] j * Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (G j))
    (hH : ∀ i j, Complex.exp (![x₁, x₂] i * ![y₁, y₂] j) *
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (H i j)) :
    ∃ c : ℕ, ∀ S T M a b m : ℕ, ∃ Λ : ℂ, Λ ≠ 0 ∧
      ‖Λ‖ ≤ (c : ℝ) ^ (c * (1 + m + S + T * (a + b))) ∧
      ∃ R : Fin S → Fin T → Fin T → Fin M → Fin Q.natDegree → Polynomial (Polynomial ℤ),
        (∀ i j k μ ν, (R i j k μ ν).natDegree < Q.natDegree) ∧
        (∀ i j k μ ν, ∑ r ∈ (R i j k μ ν).support, ∑ h ∈ ((R i j k μ ν).coeff r).support,
            (((R i j k μ ν).coeff r).coeff h).natAbs ≤
          c ^ (c * (1 + m + S + T * (a + b))) * (1 + m + S + T + a + b) ^ (c * (1 + m + S))) ∧
        (∀ i j k μ ν r, ((R i j k μ ν).coeff r).natDegree ≤ M + c * (1 + m + S)) ∧
        ∀ q : Fin S → Fin T → Fin T → Fin M → Fin Q.natDegree → ℤ,
          Λ * iteratedDeriv m (fun z : ℂ => ∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T,
              (∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
                ((q i j k μ ν : ℤ) : ℂ) * ω ^ (μ : ℕ) * ω₁ ^ (ν : ℕ)) * z ^ (i : ℕ) *
                Complex.exp ((((j : ℕ) : ℂ) * x₁ + ((k : ℕ) : ℂ) * x₂) * z))
            ((a : ℂ) * y₁ + (b : ℂ) * y₂) =
          Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁
            (∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T, ∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
              Polynomial.C (Polynomial.C (q i j k μ ν)) * R i j k μ ν) :=
  reduce_presentation x₁ x₂ y₁ y₂ ω ω₁ Q hQm hQroot (fun S _ _ m => 1 + m + S)
    (fun S _ _ m => show 1 ≤ 1 + m + S by omega)
    (fun S T a b m => show 1 + m + S ≤ 1 + m + S + T * (a + b) by omega)
    (exists_iteratedDeriv_presentation x₁ x₂ y₁ y₂ hexp ω ω₁ D E G H hD hE hG hH)

end FourExponentials
