/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Record
public import LeanPool.OrdinaryChowla.Sample.Error
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite-parameter version of the initial dictionary theorem -/

@[expose] public section
open Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H B b r : ℕ}
    {f g : Obs} {θ U V δ ε η : ℝ} {u : Cut}

/-- Limiting weighted sum of squared errors on the starting block. -/
def risk (u : Cut) (b H : ℕ) (f : Obs) (W₀ : ℕ → ℝ)
    (a : ℕ → ℕ → Fin H → ℝ) : ℝ :=
  I u b (fun X n => ∑ i : Fin H, W₀ (n + i) * (f X (n + i) - a X n i) ^ 2)

private theorem risk_le (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g)
    (A : Finset ℕ) (U V : ℝ) (a : ℕ → ℕ → Fin H → ℝ)
    (ha : ∀ X n i, |a X n i| ≤ 1) (e : ℝ)
    (he : ∀ X n, (∑ i : Fin H, W A U V (n + i : ℕ) * (g X (n + i) - a X n i) ^ 2) ≤ e) :
    risk u b H f (fun n => W A U V n) a ≤
      2 * H * I u b (fun X n => W A U V n * (f X n - g X n) ^ 2) + b * (2 * e) := by
  let E : Obs := fun X n => W A U V n * (f X n - g X n) ^ 2
  let T := fun (i : Fin H) (X n : ℕ) => E X (n + i)
  let Z := fun (i : Fin H) (X n : ℕ) => W A U V (n + i : ℕ) * (f X (n + i) - a X n i) ^ 2
  have hE : Bdd E := (bdd_W A U V).mul (hf.bdd.sub hg.bdd).sq
  have hT (i : Fin H) (_ : i ∈ univ) : Bdd (T i) := hE.comp (· + i.val)
  have hZ (i : Fin H) (_ : i ∈ univ) : Bdd (Z i) :=
    ((bdd_W A U V).comp (· + i.val)).mul
      ((hf.bdd.comp (· + i.val)).sub ⟨1, fun X n => ha X n i⟩).sq
  refine (I_mono u b (bdd_sum univ Z hZ)
      (((bdd_const 2).mul (bdd_sum univ T hT)).add (bdd_const (2 * e))) ?_).trans_eq ?_
  · intro X n
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (he X n)
      (by norm_num : (0 : ℝ) ≤ 2)) _)
    dsimp only [Z, T, E]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hs (x y z : ℝ) : (x - z) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (y - z) ^ 2 := by
      nlinarith only [sq_nonneg (x + z - 2 * y)]
    apply (mul_le_mul_of_nonneg_left (hs _ (g X (n + i)) _) (W_nonneg ..)).trans_eq
    ring
  · rw [I_add _ _ ((bdd_const 2).mul (bdd_sum univ T hT)) (bdd_const _),
      I_const_mul _ _ _ (bdd_sum univ T hT), I_const, I_sum _ _ _ _ hT]
    have eT (i : Fin H) : I u b (T i) = I u b E := I_shift _ _ hE i.val
    simp only [eT, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, E]
    ring

/-- The chosen dictionary works against every sufficiently accurate fit,
even if the fit on the larger prefix was chosen after the dictionary. -/
theorem finite_start (h : Setup A D J Q H) (hg : Fit u b g ε) (hp : Public J g r)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) :
    ∃ book : Finset (Fin H → ℝ), ∃ a : ℕ → ℕ → Fin H → ℝ,
      (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
      book.card ≤ (H + 1) ^ ((r + 1) * (2 * Q)) * (9 * H + 1) ^ slots A D H U θ ∧
      ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2 * Q * b ≤ B →
        risk u (Q * b) H f (fun n => W A U V n) a ≤
          2 * H * (4 * Q * (δ + ε) + discarded u b A D J U V / mass A) +
          Q * b * (8 * H * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card))) := by
  obtain ⟨book, a, hm, hw, hc, he⟩ := sparse_dictionary h hg.bound hp hU hθ hθ' V
  refine ⟨book, a, hm, hw, hc, ?_⟩
  intro f δ B hf hB
  refine (risk_le u (Q * b) hf.bound (unit_clean A D J U hg.bound) A U V a
    (fun X n => hw _ (hm X n)) _ he).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (clean_error h hf hg hB hU V) (by positivity))
    (le_of_eq (by push_cast; ring))

end Chowla.Sample
