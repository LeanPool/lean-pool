/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Reverse.Cubes
public import LeanPool.OrdinaryChowla.LinearForms.Integer
public import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single distinct pattern from a mean of short Gowers powers

The starting point is summed on a finite interval containing every possible
nonzero summand. Translating the minimum vertex to zero and conjugating the
whole product if necessary preserves its real part. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {s K N L p j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The left margin covers even the largest displacement.
The denominator remains the original word length. -/
def energy (s K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L : ℤ)) N,
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p : ℤ) * j * t)) ^ (2 ^ s)) / N

/-- Starting at the minimum vertex gives the original function in the first slot. -/
def pattern (N : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, 𝔼 x ∈ range N,
    B x * ∏ i, conjugationPower (a i) (B ((x : ℤ) + p * (j : ℤ) * h i))

/-- The integer sequence vanishes outside the given window. -/
def Supported (N : ℕ) (B : ℤ → ℂ) : Prop :=
  ∀ x : ℤ, x ∉ window N → B x = 0

/-- Alternating conjugated product over a cube with directions scaled by `p * j`. -/
def cubeTerm (q : Cube s K) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (B (x + (p : ℤ) * j * vertex q ω))

/-- Mean real cube sum over dilations, normalized by the window length. -/
def cubeMean (N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (q : Cube s K) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L : ℤ)) N, (cubeTerm q B p j x).re) / N

private theorem norm_pow (hs : 0 < s) (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (K : ℕ) :
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p : ℤ) * j * t)) ^ (2 ^ s) =
      (∑ q : Cube s K, (cubeTerm q B p j x).re) / Nat.card (Cube s K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hf : LinearForms.Fits (4 * K + 1) (window K) := by
    refine LinearForms.fits_of_small ?_
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
    rw [abs_of_nonneg hy₁]
    omega
  rw [finiteSupportGowersNorm_eq_restricted hf.reflects,
    restrictedGowersNorm_imageExtension_pow hf.reflects, supportedCubeSum, Complex.re_sum]
  congr 1
  refine Fintype.sum_congr _ _ fun q => congrArg Complex.re ?_
  unfold mixedCubeProduct cubeTerm
  refine prod_congr rfl fun ω _ => ?_
  rw [vertex, cubeVertex, Int.toNat_of_nonneg (mem_Ico.mp (q.property ω)).1]

/-- Expand first, so a single cube can be chosen for every prime and start. -/
theorem energy_expand (hs : 0 < s) (K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) :
    energy s K N L S T B =
      (∑ q : Cube s K, cubeMean N L S T B q) / Nat.card (Cube s K) := by
  have hx (p j : ℕ) :
      (∑ x ∈ Ico (-(L : ℤ)) N, finiteSupportGowersNorm s (window K)
          (fun t => B (x + (p : ℤ) * j * t)) ^ (2 ^ s)) / (N : ℝ) =
        (∑ q : Cube s K, (∑ x ∈ Ico (-(L : ℤ)) N, (cubeTerm q B p j x).re) / (N : ℝ)) /
          Nat.card (Cube s K) := by
    simp_rw [norm_pow hs]
    rw [← sum_div, sum_comm, ← sum_div, div_right_comm]
  simp only [energy, hx, ← expect_div, expect_sum_comm, cubeMean]

private theorem conj_re (a : ℕ) (z : ℂ) : (conjugationPower a z).re = z.re := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change (star (conjugationPower a z)).re = z.re
    rw [Complex.star_def, Complex.conj_re, ha]

private theorem conj_add (a b : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower b z) = conjugationPower (a + b) z := by
  induction a with
  | zero => simp [conjugationPower]
  | succ a ha =>
    rw [Nat.succ_add]
    exact congrArg star ha

private theorem conj_twice (a : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower a z) = z := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change star (conjugationPower a (star (conjugationPower a z))) = z
    rw [conjugationPower_star, ha, star_star]

private theorem vertex_lt (q : Cube s K) (ω : Fin s → Bool) : vertex q ω < K := by
  have := mem_Ico.mp (q.property ω)
  unfold vertex cubeVertex
  omega

private theorem enumerate_min (hk : k + 1 = 2 ^ s) (q : Cube s K) :
    ∃ e : Fin (k + 1) ≃ (Fin s → Bool), ∀ ω, vertex q (e 0) ≤ vertex q ω := by
  obtain ⟨ω, _, hw⟩ := exists_min_image univ (vertex q) univ_nonempty
  let f : Fin (k + 1) ≃ (Fin s → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [hk])).symm
  refine ⟨f.trans (Equiv.swap (f 0) ω), fun v => ?_⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  exact hw v (mem_univ _)

private def shifts (q : Cube s K) (e : Fin (k + 1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  vertex q (e i.succ) - vertex q (e 0)

private def powers (e : Fin (k + 1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  booleanWeight (e 0) + booleanWeight (e i.succ)

private theorem translate_term (q : Cube s K) (e : Fin (k + 1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (B : ℤ → ℂ) (p j x : ℕ) :
    (cubeTerm q B p j ((x : ℤ) - (p : ℤ) * j * vertex q (e 0))).re =
      (B x * ∏ i, conjugationPower (powers e i)
        (B ((x : ℤ) + (p : ℤ) * j * shifts q e i))).re := by
  unfold cubeTerm
  rw [← e.prod_comp, Fin.prod_univ_succ, sub_add_cancel, ← conj_re (booleanWeight (e 0)),
    map_mul, map_prod, conj_twice]
  refine congrArg Complex.re (congrArg (B x * ·) (prod_congr rfl fun i _ => ?_))
  rw [powers, conj_add, shifts, Nat.cast_sub (he _)]
  congr 2
  ring

private theorem translate_sum (q : Cube s K) (e : Fin (k + 1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : p * j * K ≤ L) :
    (∑ x ∈ Ico (-(L : ℤ)) N, (cubeTerm q B p j x).re) / (N : ℝ) =
      (𝔼 x ∈ range N, B x * ∏ i, conjugationPower (powers e i)
        (B ((x : ℤ) + (p : ℤ) * j * shifts q e i))).re := by
  let d := (p : ℤ) * j * vertex q (e 0)
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : d ≤ L := by
    have := (Nat.mul_le_mul_left (p * j) (vertex_lt q (e 0)).le).trans hL
    unfold d
    exact_mod_cast this
  let u (x : ℕ) := (x : ℤ) - d
  have hu : Set.InjOn u (range N) := by
    intro a _ b _ heq
    unfold u at heq
    omega
  have hsub : (range N).image u ⊆ Ico (-(L : ℤ)) N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hzero (y : ℤ) (_ : y ∈ Ico (-(L : ℤ)) N) (hy : y ∉ (range N).image u) :
      (cubeTerm q B p j y).re = 0 := by
    have hn : y + d ∉ window N := by
      intro hm
      obtain ⟨ha, hb⟩ := mem_Ico.mp hm
      exact hy (mem_image.mpr ⟨(y + d).toNat, mem_range.mpr (by omega),
        by unfold u; omega⟩)
    have hz : cubeTerm q B p j y = 0 := by
      unfold cubeTerm
      apply prod_eq_zero (mem_univ (e 0))
      rw [hB _ hn, map_zero]
    rw [hz, Complex.zero_re]
  rw [← sum_subset hsub hzero, sum_image hu, Complex.re_expect, expect_eq_sum_div_card,
    card_range]
  exact congrArg (· / (N : ℝ)) (sum_congr rfl fun x _ => translate_term q e he B p j x)

theorem pattern_bound (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) : ‖pattern N S T B h a‖ ≤ 1 := by
  unfold pattern
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hS fun p _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hT fun j _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le ⟨0, mem_range.mpr hN⟩ fun x _ => ?_)
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB _)
  exact (prod_le_one₀ (fun i _ => norm_nonneg _)
      (fun i _ => (conjugationPower_norm _ _).trans_le (hB _)))

private theorem cubeMean_pattern (q : Cube s K) (e : Fin (k + 1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p * j * K ≤ L) :
    cubeMean N L S T B q = (pattern N S T B (shifts q e) (powers e)).re := by
  rw [cubeMean, pattern, Complex.re_expect]
  refine expect_congr rfl fun p hp => ?_
  rw [Complex.re_expect]
  exact expect_congr rfl fun j hj => translate_sum q e he hB (hL p hp j hj)

/-- The exact diagonal loss. This holds for any two finite nonempty step sets,
without any distribution or primality assumption. -/
theorem extract_pattern (hs : 0 < s) (hK : 0 < K) (hN : 0 < N) (hk : k + 1 = 2 ^ s)
    (hS : S.Nonempty) (hT : T.Nonempty) (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p * j * K ≤ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Cube s K) <
      energy s K N L S T B) :
    ∃ h a : Fin k → ℕ, Function.Injective h ∧ (∀ i, 0 < h i ∧ h i < K) ∧
      δ < ‖pattern N S T B h a‖ := by
  classical
  by_contra! h
  have hc (q : Cube s K) : cubeMean N L S T B q ≤ δ +
      (if ¬ Function.Injective (vertex q) then (1 : ℝ) else 0) := by
    obtain ⟨e, he⟩ := enumerate_min hk q
    rw [cubeMean_pattern q e he hsup hL]
    refine (Complex.re_le_norm _).trans ?_
    by_cases hi : Function.Injective (vertex q)
    · rw [ite_eq_right (not_not.mpr hi), add_zero]
      apply h
      · intro i j hij
        have hi₁ := he (e i.succ)
        have hj₁ := he (e j.succ)
        unfold shifts at hij
        exact Fin.succ_inj.mp (e.injective (hi (by omega)))
      · intro i
        have hn : vertex q (e i.succ) ≠ vertex q (e 0) :=
          fun h => Fin.succ_ne_zero i (e.injective (hi h))
        have hm := he (e i.succ)
        have ht := vertex_lt q (e i.succ)
        unfold shifts
        omega
    · rw [ite_eq_left hi]
      exact (pattern_bound hN hS hT hB _ _).trans (le_add_of_nonneg_left hδ)
  rw [energy_expand hs] at hlarge
  have hp := card_cube_pos s hK
  refine hlarge.not_ge ((div_le_div_of_nonneg_right
    (sum_le_sum (fun q _ => hc q)) hp.le).trans_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, sum_boole, add_div, mul_div_cancel_left₀ _ hp.ne']
  rfl

end Chowla.Extract
