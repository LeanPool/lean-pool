/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.CommonDenominatorMultiples
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AffinePhaseBias

/-! # Dense Product Approximation -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_dependent_fin_cons {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = 𝔼 a : X 0, 𝔼 y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset (X 0))
        (Finset.univ : Finset (∀ i : Fin n, X i.succ)) (fun a y => F (Fin.cons a y)))

end Erdos3

end

section

namespace Erdos3

theorem dense_product_step_tolerance {B C H K ε : ℝ}
    (hC : 0 < C) (hH : 1 ≤ H) (hK : 0 < K)
    (hcoef : 384 * B ^ 2 * C ≤ K) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / K) :
    384*B^2*ε/H ≤ 1/C := by
  have hεK : K*ε ≤ 1 := by nlinarith [(le_div_iff₀ hK).mp hsmall]
  calc
    384*B^2*ε/H ≤ 384*B^2*ε := div_le_self (by positivity) hH
    _ ≤ (K/C)*ε := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mpr hcoef) hε
    _ = K*ε/C := by ring
    _ ≤ 1/C := div_le_div_of_nonneg_right hεK hC.le

theorem dense_product_error_composition {B C H K P ε : ℝ}
    (hH : 0 < H) (hP : 0 < P) (hcoef : 384 * B ^ 2 * C ≤ K) (hε : 0 ≤ ε) :
    C*(384*B^2*ε/H)/P ≤ K*ε/(H*P) := by
  calc
    C*(384*B^2*ε/H)/P = (384*B^2*C)*ε/(H*P) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hε)
      (mul_pos hH hP).le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_common_rational_approximations {I : Type*} [Fintype I]
    (θ : I → ℝ) {Q E : ℝ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ ∃ m : ℤ, |θ i - (m : ℝ) / q| ≤ E) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Q^Fintype.card I ∧
      ∃ a : I → ℤ, ∀ i, |θ i-(a i : ℝ)/D| ≤ E := by
  classical
  choose q hq hqQ m hm using h
  let D := ∏ i, q i
  let rest := fun i => ∏ j ∈ Finset.univ.erase i, q j
  have hrest (i : I) : 0 < rest i := Finset.prod_pos (fun j _ => hq j)
  have hD (i : I) : q i * rest i = D :=
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  have hDp : 0 < D := Finset.prod_pos (fun i _ => hq i)
  refine ⟨D,hDp,?_,(fun i => (rest i : ℤ)*m i),?_⟩
  · calc
      (D : ℝ) = ∏ i, (q i : ℝ) := by simp [D]
      _ ≤ ∏ _i : I, Q := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hqQ i)
      _ = Q^Fintype.card I := by simp
  · intro i
    have hqr : (0 : ℝ) < q i := by exact_mod_cast hq i
    have hrr : (0 : ℝ) < rest i := by exact_mod_cast hrest i
    have hd : (D : ℝ) = (q i : ℝ)*rest i := by exact_mod_cast (hD i).symm
    have he : (((rest i : ℤ)*m i : ℤ) : ℝ)/(D : ℝ) = (m i : ℝ)/q i := by
      push_cast
      rw [hd]
      field_simp
    rw [he]
    exact hm i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem sum_dependent_fin_cons {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M]
    (F : (∀ i, X i) → M) :
    (∑ x, F x) = ∑ a : X 0, ∑ y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    _ = ∑ p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.sum_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := Fintype.sum_prod_type _

theorem dependent_fin_cons_map {n : ℕ} {X E : Fin (n + 1) → Type*}
    (a : ∀ i, X i → E i) (x : X 0) (y : ∀ i : Fin n, X i.succ) :
    (fun i => a i (Fin.cons x y i)) = Fin.cons (a 0 x) (fun i => a i.succ (y i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem independent_rational_frequencies {D : Type*} [Fintype D]
    {J : D → Type*} (θ : ∀ d, J d → ℝ) (K : D → ℕ) (B E : D → ℝ)
    (h : ∀ d, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B d ∧
      ∃ (a : J d → ℤ) (ξ : J d → ℝ), (∀ j, |ξ j| ≤ E d) ∧
        ∀ j, θ d j = (a j : ℝ) / m + ξ j / K d) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ ∏ d, B d ∧
      ∃ (a : ∀ d, J d → ℤ) (ξ : ∀ d, J d → ℝ),
        (∀ d j, |ξ d j| ≤ E d) ∧ ∀ d j, θ d j = (a d j : ℝ) / M + ξ d j / K d := by
  classical
  choose m hm hB a ξ hξ hθ using h
  let M := ∏ d, m d
  let rest := fun d => ∏ e ∈ Finset.univ.erase d, m e
  have hrest (d) : 0 < rest d := Finset.prod_pos (fun e _ => hm e)
  have hM (d) : m d * rest d = M := Finset.mul_prod_erase Finset.univ m (Finset.mem_univ d)
  refine ⟨M, Finset.prod_pos (fun d _ => hm d), ?_,
    (fun d j => (rest d : ℤ) * a d j), ξ, hξ, ?_⟩
  · change ((∏ d, m d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hB d)
  · intro d j
    have hmR : (0 : ℝ) < m d := by exact_mod_cast hm d
    have hrR : (0 : ℝ) < rest d := by exact_mod_cast hrest d
    have hMR : (M : ℝ) = (m d : ℝ) * rest d := by exact_mod_cast (hM d).symm
    have he : (((rest d : ℤ) * a d j : ℤ) : ℝ) / M = (a d j : ℝ) / m d := by
      push_cast
      rw [hMR]
      field_simp
    rw [he]
    exact hθ d j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_common_rational_approximations_varying {I : Type*} [Fintype I]
    (θ Q E : I → ℝ)
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q i ∧ ∃ m : ℤ, |θ i - (m : ℝ) / q| ≤ E i) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ ∏ i, Q i ∧
      ∃ a : I → ℤ, ∀ i, |θ i - (a i : ℝ) / D| ≤ E i := by
  classical
  choose q hq hqQ m hm using h
  let D := ∏ i, q i
  let rest := fun i => ∏ j ∈ Finset.univ.erase i, q j
  have hrest (i : I) : 0 < rest i := Finset.prod_pos (fun j _ => hq j)
  have hD (i : I) : q i * rest i = D :=
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  have hDp : 0 < D := Finset.prod_pos (fun i _ => hq i)
  refine ⟨D, hDp, ?_, (fun i => (rest i : ℤ) * m i), ?_⟩
  · calc
      (D : ℝ) = ∏ i, (q i : ℝ) := by simp [D]
      _ ≤ ∏ i, Q i := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hqQ i)
  · intro i
    have hqr : (0 : ℝ) < q i := by exact_mod_cast hq i
    have hrr : (0 : ℝ) < rest i := by exact_mod_cast hrest i
    have hd : (D : ℝ) = (q i : ℝ) * rest i := by exact_mod_cast (hD i).symm
    have he : (((rest i : ℤ) * m i : ℤ) : ℝ) / (D : ℝ) = (m i : ℝ) / q i := by
      push_cast
      rw [hd]
      field_simp
    rw [he]
    exact hm i

end Erdos3

end

end OAI
