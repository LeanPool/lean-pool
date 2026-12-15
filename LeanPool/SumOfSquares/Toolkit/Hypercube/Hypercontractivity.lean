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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Central

/-!
# Hypercontractivity on the hypercube

Functions on the hypercube `ι → Bool` (`SoS.Cube`) are written in the Fourier basis,
`f(x) = ∑_S f̂(S) χ_S(x)`, with indeterminate coefficients, and the noise operator is
`T_ρ f(x) = ∑_S ρ^{|S|} f̂(S) χ_S(x)`. `E_x` is the average over the `2^n` points, `n = |ι|`.

* **Hypercontractivity** (`SoS.Derives.hypercontractive`): for every real `ρ` with
  `(2s - 1) ρ² ≤ 1` and `s` functions `fᵢ` with coefficients `f̂ᵢ(S) = X (i, S)`,
  `E_x[∏ᵢ (T_ρ fᵢ)(x)²] ≤ ∏ᵢ E_x[fᵢ²]`, with `E_x[fᵢ²] = ∑_S f̂ᵢ(S)²`, from no hypotheses, in
  degree `2s` and size `2 · 4^{sn}`. As a sum of squares, for arbitrary polynomial coefficients:
  `SoS.Cube.isSumSq_hypercontractive`.
* **Bonami's lemma** (`SoS.Derives.bonami`): for `s` functions `fᵢ` of degrees at most `dᵢ`,
  `E_x[∏ᵢ fᵢ(x)²] ≤ (2s - 1)^{d₁ + ⋯ + d_s} ∏ᵢ E_x[fᵢ²]`, in degree `2s` and size
  `4 (2s - 1)^{s (d₁ + ⋯ + d_s)} 4^{sn}`: hypercontractivity at `ρ = 1/√(2s - 1)` with
  `f̂ᵢ(S) ↦ ρ^{-|S|} f̂ᵢ(S)`, then `∑_S (2s - 1)^{|S|} f̂ᵢ(S)² ≤ (2s - 1)^{dᵢ} ∑_S f̂ᵢ(S)²` in each
  factor.

By substitution (`SoS.Derives.subst`): `fᵢ = f` gives `‖T_ρ f‖_{2s}^{2s} ≤ ‖f‖₂^{2s}`, the
`(2, 2s)`-hypercontractive inequality, and `E[f⁴] ≤ 9^d E[f²]²` for `f` of degree `d`; truth
tables are substituted through their Fourier coefficients `SoS.Cube.coeff S`.

**Proof**, by induction on the coordinates. Adding a coordinate `e`, `fᵢ = hᵢ + xₑ gᵢ` with `gᵢ`,
`hᵢ` functions of the other coordinates, so `T_ρ fᵢ = H_tildeᵢ + ρ xₑ G_tildeᵢ` with `G_tildeᵢ =
T_ρ gᵢ`,
`H_tildeᵢ = T_ρ hᵢ`, and `E[fᵢ²] = E[gᵢ²] + E[hᵢ²]`. Expanding `∏ᵢ (E[gᵢ²] + E[hᵢ²])` over the
sets `R`
of indices that take `gᵢ`, the induction hypothesis for the `2^s` mixed families leaves one
point: `E_{xₑ}[∏ᵢ (H_tildeᵢ + ρ xₑ G_tildeᵢ)²] ≤ ∏ᵢ (G_tildeᵢ² + H_tildeᵢ²)`. Averaging over `xₑ
= ±1` keeps the
terms `∏_{i ∈ V} 2ρ G_tildeᵢ H_tildeᵢ ∏_{i ∉ V} (H_tildeᵢ² + ρ² G_tildeᵢ²)` with `|V|` even.
Pairing each half `T` of
`V` with `V \ T` (`2ab ≤ a² + b²`) bounds `∏_{i ∈ V} G_tildeᵢ H_tildeᵢ` by the average over the
halves of
`∏_{i ∈ T} G_tildeᵢ² ∏_{i ∈ V \ T} H_tildeᵢ²`; with `H_tildeᵢ² ≤ H_tildeᵢ² + ρ² G_tildeᵢ²` on `V
\ T` and collecting by `T`,
`∏_{i ∈ T} G_tildeᵢ² ∏_{i ∉ T} (H_tildeᵢ² + ρ² G_tildeᵢ²)` gets weight `C(s - t, t) (2ρ)^{2t} /
C(2t, t)`,
`t = |T|`, at most `(2 (s - 1) ρ²)^t ≤ (1 - ρ²)^t`; with the weights `(1 - ρ²)^t` the sum is
`∏ᵢ ((1 - ρ²) G_tildeᵢ² + H_tildeᵢ² + ρ² G_tildeᵢ²) = ∏ᵢ (G_tildeᵢ² + H_tildeᵢ²)`. The induction
is over arbitrary
polynomial coefficients, with the points of the cube over a set `D` of coordinates encoded as the
subsets `U = {i : xᵢ = true}` of `D`.

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [M. Kauers, R. O'Donnell, L.-Y. Tan, and Y. Zhou, *Hypercontractive inequalities via SOS, and the
  Frankl–Rödl graph*][KOTZ16]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-! ### One point -/

section OnePoint

variable {κ : Type*} {s : ℕ}

private theorem two_pow_le_centralBinom : ∀ m : ℕ, 2 ^ m ≤ m.centralBinom
  | 0 => by simp
  | m + 1 => by
    have h := Nat.succ_mul_centralBinom_succ m
    have ih := two_pow_le_centralBinom m
    refine Nat.le_of_mul_le_mul_left
      (?_ : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * (m + 1).centralBinom) (Nat.succ_pos m)
    rw [h, pow_succ]
    nlinarith

/-- The weight of `T`: `N (2ρ)^{2t} / C(2t, t) ≤ (1 - ρ²)^t` for `N ≤ C(s - t, t)`. -/
private theorem weight_le {t N : ℕ} {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (ht : t ≤ s) (hN : N ≤ (s - t).choose t) :
    (N : ℝ) * ((2 * ρ) ^ (2 * t) / ((2 * t).choose t : ℕ)) ≤ (1 - ρ ^ 2) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp only [Nat.choose_zero_right] at hN
    simpa using (show (N : ℝ) ≤ 1 by exact_mod_cast hN)
  have hc : (2 : ℝ) ^ t ≤ ((2 * t).choose t : ℕ) := by
    have := two_pow_le_centralBinom t
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hst : (0 : ℝ) ≤ s - t := by
    rw [sub_nonneg]
    exact_mod_cast ht
  have hN' : (N : ℝ) ≤ ((s : ℝ) - t) ^ t := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast hN.trans (Nat.choose_le_pow _ _)
  have h₁ : (2 * ρ) ^ (2 * t) / ((2 * t).choose t : ℕ) ≤ (2 * ρ ^ 2) ^ t := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
    calc (2 * ρ) ^ (2 * t) = (2 * ρ ^ 2) ^ t * 2 ^ t := by
          rw [pow_mul, ← mul_pow]
          ring
      _ ≤ (2 * ρ ^ 2) ^ t * ((2 * t).choose t : ℕ) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
  have h₂ : 2 * ((s : ℝ) - t) * ρ ^ 2 ≤ 1 - ρ ^ 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht0
    nlinarith [sq_nonneg ρ]
  calc (N : ℝ) * ((2 * ρ) ^ (2 * t) / ((2 * t).choose t : ℕ))
      ≤ ((s : ℝ) - t) ^ t * (2 * ρ ^ 2) ^ t :=
        mul_le_mul hN' h₁ (div_nonneg (by rw [pow_mul]; positivity) (by positivity))
          (by positivity)
    _ = (2 * ((s : ℝ) - t) * ρ ^ 2) ^ t := by
        rw [← mul_pow]
        ring
    _ ≤ (1 - ρ ^ 2) ^ t := pow_le_pow_left₀ (by positivity) h₂ t

/-- Averaging over `x = ±1`: `∏ᵢ (Hᵢ + ρ Gᵢ)² + ∏ᵢ (Hᵢ - ρ Gᵢ)²` is twice the sum over the even
sets `V` of `∏_{i ∈ V} 2ρ Gᵢ Hᵢ ∏_{i ∉ V} (Hᵢ² + ρ² Gᵢ²)`. -/
private theorem sum_two_points (G H : Fin s → MvPolynomial κ ℝ) (ρ : ℝ) :
    ∏ i, (H i + C ρ * G i) ^ 2 + ∏ i, (H i - C ρ * G i) ^ 2 =
      2 * ∑ V with Even V.card, (∏ i ∈ V, C (2 * ρ) * (G i * H i)) *
        ∏ i ∈ Vᶜ, (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) := by
  have h₁ : ∀ i, (H i + C ρ * G i) ^ 2 =
      C (2 * ρ) * (G i * H i) + (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) := fun i ↦ by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have h₂ : ∀ i, (H i - C ρ * G i) ^ 2 =
      -(C (2 * ρ) * (G i * H i)) + (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) := fun i ↦ by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  simp_rw [h₁, h₂, Fintype.prod_add, prod_neg, ← sum_add_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun V _ ↦ ?_
  rcases Nat.even_or_odd V.card with h | h
  · rw [ite_eq_left h, h.neg_one_pow]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), h.neg_one_pow]
    ring

/-- **AM–GM over the halves**: `C(2m, m) ∏_{i ∈ V} Gᵢ Hᵢ ≤ ∑_T ∏_{i ∈ T} Gᵢ² ∏_{i ∈ V \ T} Hᵢ²`
over the halves `T` of `V`, `|V| = 2m`: the difference is `½ ∑_T (p_T - p_{V \ T})²` with
`p_T = ∏_{i ∈ T} Gᵢ ∏_{i ∈ V \ T} Hᵢ`. -/
private theorem isSumSq_halves (G H : Fin s → MvPolynomial κ ℝ) {V : Finset (Fin s)} {m : ℕ}
    (hV : V.card = 2 * m) :
    IsSumSq (∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 -
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i) := by
  set p : Finset (Fin s) → MvPolynomial κ ℝ := fun T ↦ (∏ i ∈ T, G i) * ∏ i ∈ V \ T, H i
  have hmem : ∀ T ∈ V.powersetCard m, T ⊆ V ∧ T.card = m := fun T hT ↦ mem_powersetCard.1 hT
  have hsdiff : ∀ T ∈ V.powersetCard m, V \ T ∈ V.powersetCard m := fun T hT ↦ by
    obtain ⟨hTV, hT⟩ := hmem T hT
    exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset hTV, hV, hT]; omega⟩
  have hsq : ∀ T ∈ V.powersetCard m, p T ^ 2 = (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 :=
    fun T _ ↦ by simp only [p, mul_pow, prod_pow]
  have hpq : ∀ T ∈ V.powersetCard m, p T * p (V \ T) = ∏ i ∈ V, G i * H i := fun T hT ↦ by
    have hTV := (hmem T hT).1
    simp only [p, Finset.sdiff_sdiff_eq_self hTV, prod_mul_distrib]
    rw [← prod_sdiff hTV (f := G), ← prod_sdiff hTV (f := H)]
    ring
  have hinv : ∑ T ∈ V.powersetCard m, p (V \ T) ^ 2 = ∑ T ∈ V.powersetCard m, p T ^ 2 :=
    sum_nbij' (V \ ·) (V \ ·) hsdiff hsdiff
      (fun T hT ↦ Finset.sdiff_sdiff_eq_self (hmem T hT).1)
      (fun T hT ↦ Finset.sdiff_sdiff_eq_self (hmem T hT).1) fun _ _ ↦ rfl
  have h₁ : ∑ T ∈ V.powersetCard m, (p T - p (V \ T)) ^ 2 =
      ∑ T ∈ V.powersetCard m, p T ^ 2 + ∑ T ∈ V.powersetCard m, p (V \ T) ^ 2 -
        2 * ∑ T ∈ V.powersetCard m, p T * p (V \ T) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ ↦ by ring
  have h₂ : ∑ T ∈ V.powersetCard m, p T * p (V \ T) =
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i := by
    rw [sum_congr rfl hpq, sum_const, nsmul_eq_mul, card_powersetCard, hV]
  rw [hinv, h₂, sum_congr rfl hsq] at h₁
  have e : ∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 -
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i =
      C (1 / 2) * ∑ T ∈ V.powersetCard m, (p T - p (V \ T)) ^ 2 := by
    rw [h₁]
    linear_combination (-(∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 -
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i)) * C_half_mul_two
  rw [e]
  exact (isSumSq_C (by norm_num)).mul (IsSumSq.sum_sq _ _)

/-- One even set `V`: `∏_{i ∈ V} 2ρ Gᵢ Hᵢ ∏_{i ∉ V} αᵢ`, `αᵢ = Hᵢ² + ρ² Gᵢ²`, is at most
`(2ρ)^{|V|} / C(|V|, |V|/2)` times the sum over the halves `T` of `V` of
`∏_{i ∈ T} Gᵢ² ∏_{i ∉ T} αᵢ`. -/
private theorem isSumSq_even (G H : Fin s → MvPolynomial κ ℝ) (ρ : ℝ) {V : Finset (Fin s)}
    (hV : Even V.card) :
    IsSumSq (C ((2 * ρ) ^ V.card / (V.card.choose (V.card / 2) : ℕ)) *
        ∑ T ∈ V.powersetCard (V.card / 2),
          (∏ i ∈ T, G i ^ 2) * ∏ i ∈ Tᶜ, (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) -
      (∏ i ∈ V, C (2 * ρ) * (G i * H i)) * ∏ i ∈ Vᶜ, (H i ^ 2 + C (ρ ^ 2) * G i ^ 2)) := by
  set m := V.card / 2
  have hm : V.card = 2 * m := (Nat.two_mul_div_two_of_even hV).symm
  set α : Fin s → MvPolynomial κ ℝ := fun i ↦ H i ^ 2 + C (ρ ^ 2) * G i ^ 2
  set Q := ∏ i ∈ Vᶜ, α i
  set GH := ∏ i ∈ V, G i * H i
  set S₁ := ∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ Tᶜ, α i
  set S₂ := ∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2
  set b := ((2 * m).choose m : MvPolynomial κ ℝ)
  have hα : ∀ i, IsSumSq (α i) := fun i ↦
    (IsSumSq.sq _).add ((isSumSq_C (sq_nonneg ρ)).mul (IsSumSq.sq _))
  have hαH : ∀ i, IsSumSq (α i - H i ^ 2) := fun i ↦ by
    simpa [α] using (isSumSq_C (sq_nonneg ρ)).mul (IsSumSq.sq (G i))
  have hsplit : ∀ T ⊆ V, ∏ i ∈ Tᶜ, α i = (∏ i ∈ V \ T, α i) * Q := fun T hTV ↦ by
    rw [← prod_sdiff (compl_subset_compl.2 hTV)]
    congr 2
    ext i
    simp only [mem_sdiff, mem_compl, not_not]
    tauto
  -- Lowering `αᵢ` to `Hᵢ²` on `V \ T`.
  have hA : IsSumSq (S₁ - S₂ * Q) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine IsSumSq.sum fun T hT ↦ ?_
    rw [hsplit T (mem_powersetCard.1 hT).1]
    have e : (∏ i ∈ T, G i ^ 2) * ((∏ i ∈ V \ T, α i) * Q) -
        (∏ i ∈ T, G i ^ 2) * (∏ i ∈ V \ T, H i ^ 2) * Q =
        (∏ i ∈ T, G i ^ 2) * (∏ i ∈ V \ T, α i - ∏ i ∈ V \ T, H i ^ 2) * Q := by ring
    rw [e]
    exact ((IsSumSq.prod fun i _ ↦ IsSumSq.sq _).mul (isSumSq_prod_sub_prod _
      (fun i _ ↦ IsSumSq.sq _) fun i _ ↦ hαH i)).mul (IsSumSq.prod fun i _ ↦ hα i)
  have hB : IsSumSq (S₂ - b * GH) := isSumSq_halves G H hm
  have hβ : ∏ i ∈ V, C (2 * ρ) * (G i * H i) = C ((2 * ρ) ^ V.card) * GH := by
    rw [prod_mul_distrib, prod_const, map_pow]
  have hb : ((V.card.choose m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc : C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * b = C ((2 * ρ) ^ V.card) := by
    rw [show b = C ((V.card.choose m : ℕ) : ℝ) by rw [map_natCast, hm], ← C_mul,
      div_mul_cancel₀ _ hb]
  have hc0 : 0 ≤ (2 * ρ) ^ V.card / (V.card.choose m : ℕ) := by
    rw [hm, pow_mul]
    positivity
  have e : C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * S₁ -
      (∏ i ∈ V, C (2 * ρ) * (G i * H i)) * Q =
      C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * (S₁ - S₂ * Q) +
        C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * (S₂ - b * GH) * Q := by
    linear_combination (GH * Q) * hc - Q * hβ
  rw [e]
  exact ((isSumSq_C hc0).mul hA).add (((isSumSq_C hc0).mul hB).mul
    (IsSumSq.prod fun i _ ↦ hα i))

/-- Collecting by the half `T`: the even sets `V ⊇ T` with `|V| = 2|T|`. -/
private theorem sum_even_eq (Y : Finset (Fin s) → MvPolynomial κ ℝ) (c : ℕ → ℝ) :
    ∑ V : Finset (Fin s) with Even V.card, C (c V.card) *
        ∑ T ∈ V.powersetCard (V.card / 2), Y T =
      ∑ T, (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card •
        (C (c (2 * T.card)) * Y T) := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := univ)
    (s' := fun T ↦ univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card)]
  · refine sum_congr rfl fun T _ ↦ ?_
    rw [sum_congr rfl fun V hV ↦ by rw [(mem_filter.1 hV).2.2], sum_const]
  · intro V T
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, and_true, Nat.even_iff]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, by omega⟩
    · rintro ⟨h₂, h₃⟩
      exact ⟨by omega, h₂, by omega⟩

/-- The number of `V ⊇ T` with `|V| = 2|T|` is at most `C(s - |T|, |T|)`. -/
private theorem card_supsets_le (T : Finset (Fin s)) :
    (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card ≤
      (s - T.card).choose T.card := by
  calc (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card
      ≤ (Tᶜ.powersetCard T.card).card := by
        refine card_le_card_of_injOn (· \ T) (fun V hV ↦ ?_) fun V₁ hV₁ V₂ hV₂ h ↦ ?_
        · obtain ⟨hTV, hV⟩ := (mem_filter.1 (mem_coe.1 hV)).2
          refine mem_coe.2 (mem_powersetCard.2 ⟨fun i hi ↦ ?_, ?_⟩)
          · exact mem_compl.2 (mem_sdiff.1 hi).2
          · rw [card_sdiff_of_subset hTV, hV]
            omega
        · have h₁ := (mem_filter.1 (mem_coe.1 hV₁)).2.1
          have h₂ := (mem_filter.1 (mem_coe.1 hV₂)).2.1
          rw [← sdiff_union_of_subset h₁, ← sdiff_union_of_subset h₂]
          exact congrArg (· ∪ T) h
    _ = (s - T.card).choose T.card := by
        rw [card_powersetCard, card_compl, Fintype.card_fin]

/-- **One point**: `E_x[∏ᵢ (Hᵢ + ρ x Gᵢ)²] ≤ ∏ᵢ (Gᵢ² + Hᵢ²)` over `x = ±1`, for
`(2s - 1) ρ² ≤ 1`, as twice it. -/
private theorem isSumSq_onePoint (G H : Fin s → MvPolynomial κ ℝ) {ρ : ℝ}
    (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1) :
    IsSumSq (2 * ∏ i, (G i ^ 2 + H i ^ 2) -
      (∏ i, (H i + C ρ * G i) ^ 2 + ∏ i, (H i - C ρ * G i) ^ 2)) := by
  set α : Fin s → MvPolynomial κ ℝ := fun i ↦ H i ^ 2 + C (ρ ^ 2) * G i ^ 2
  set Y : Finset (Fin s) → MvPolynomial κ ℝ := fun T ↦ (∏ i ∈ T, G i ^ 2) * ∏ i ∈ Tᶜ, α i
  set c : ℕ → ℝ := fun k ↦ (2 * ρ) ^ k / (k.choose (k / 2) : ℕ)
  set N : Finset (Fin s) → ℕ := fun T ↦
    (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card
  have hY : ∀ T, IsSumSq (Y T) := fun T ↦ (IsSumSq.prod fun i _ ↦ IsSumSq.sq _).mul
    (IsSumSq.prod fun i _ ↦ (IsSumSq.sq _).add ((isSumSq_C (sq_nonneg ρ)).mul (IsSumSq.sq _)))
  -- `∏ᵢ (Gᵢ² + Hᵢ²) = ∑_T (1 - ρ²)^{|T|} ∏_{i ∈ T} Gᵢ² ∏_{i ∉ T} αᵢ`.
  have hf : ∏ i, (G i ^ 2 + H i ^ 2) = ∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T := by
    have h : ∀ i, G i ^ 2 + H i ^ 2 = C (1 - ρ ^ 2) * G i ^ 2 + α i := fun i ↦ by
      simp only [α, map_sub, map_one, map_pow]
      ring
    simp_rw [h, Fintype.prod_add, prod_mul_distrib, prod_const, ← map_pow, mul_assoc]
    rfl
  -- The weights.
  have he : IsSumSq (∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T -
      ∑ T, N T • (C (c (2 * T.card)) * Y T)) := by
    rw [← sum_sub_distrib]
    refine IsSumSq.sum fun T _ ↦ ?_
    have e : C ((1 - ρ ^ 2) ^ T.card) * Y T - N T • (C (c (2 * T.card)) * Y T) =
        C ((1 - ρ ^ 2) ^ T.card - N T * c (2 * T.card)) * Y T := by
      rw [nsmul_eq_mul, map_sub, map_mul, map_natCast]
      ring
    rw [e]
    refine (isSumSq_C (sub_nonneg.2 ?_)).mul (hY T)
    have hc : c (2 * T.card) = (2 * ρ) ^ (2 * T.card) / ((2 * T.card).choose T.card : ℕ) := by
      simp only [c, Nat.mul_div_cancel_left _ two_pos]
    rw [hc]
    exact weight_le hρ (card_le_univ T |>.trans_eq (Fintype.card_fin s))
      (card_supsets_le T)
  rw [sum_two_points, hf]
  set E := ∑ V : Finset (Fin s) with Even V.card,
    (∏ i ∈ V, C (2 * ρ) * (G i * H i)) * ∏ i ∈ Vᶜ, α i
  set B := ∑ V : Finset (Fin s) with Even V.card,
    C (c V.card) * ∑ T ∈ V.powersetCard (V.card / 2), Y T
  have hbc : IsSumSq (B - E) := by
    rw [← sum_sub_distrib]
    exact IsSumSq.sum fun V hV ↦ isSumSq_even G H ρ (mem_filter.1 hV).2
  have e : 2 * ∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T - 2 * E =
      2 * ((∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T - ∑ T, N T • (C (c (2 * T.card)) * Y T)) +
        (B - E)) := by
    rw [show B = _ from sum_even_eq Y c]
    ring
  rw [e]
  exact (IsSumSq.ofNat 2).mul (he.add hbc)

end OnePoint

/-! ### Induction on the coordinates -/

section Induction

variable {ι κ : Type*} [DecidableEq ι] {s : ℕ}

/-- `∏ᵢ (fᵢ + gᵢ) = ∑_R ∏ᵢ [i ∈ R ? fᵢ : gᵢ]`. -/
private theorem prod_add_eq_sum_ite {R : Type*} [CommSemiring R] (f g : Fin s → R) :
    ∏ i, (f i + g i) = ∑ T : Finset (Fin s), ∏ i, if i ∈ T then f i else g i := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← prod_mul_prod_compl T]
  congr 1
  · exact prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_compl.1 hi)]

/-- `T_ρ f(x) = ∑_{S ⊆ D} ρ^{|S|} (-1)^{|S ∩ U|} a_S`, at the point `x` with `-1` exactly on
`U`. -/
private noncomputable def walsh (ρ : ℝ) (D : Finset ι) (a : Finset ι → MvPolynomial κ ℝ)
    (U : Finset ι) : MvPolynomial κ ℝ :=
  ∑ S ∈ D.powerset, (-1) ^ (S ∩ U).card * C (ρ ^ S.card) * a S

/-- `E[f²] = ∑_{S ⊆ D} a_S²`. -/
private noncomputable def norm2 (D : Finset ι) (a : Finset ι → MvPolynomial κ ℝ) :
    MvPolynomial κ ℝ :=
  ∑ S ∈ D.powerset, a S ^ 2

/-- Adding a coordinate `e`: `T_ρ f = T_ρ h + ρ xₑ T_ρ g`, at `xₑ = 1` and at `xₑ = -1`. -/
private theorem walsh_insert (ρ : ℝ) {e : ι} {D : Finset ι} (he : e ∉ D)
    (a : Finset ι → MvPolynomial κ ℝ) {V : Finset ι} (hV : V ⊆ D) :
    walsh ρ (insert e D) a V = walsh ρ D a V + C ρ * walsh ρ D (fun S ↦ a (insert e S)) V ∧
      walsh ρ (insert e D) a (insert e V) =
        walsh ρ D a V - C ρ * walsh ρ D (fun S ↦ a (insert e S)) V := by
  have hS : ∀ S ∈ D.powerset, e ∉ S := fun S hS h ↦ he (mem_powerset.1 hS h)
  have heV : e ∉ V := fun h ↦ he (hV h)
  have hcard : ∀ S ∈ D.powerset, C (ρ ^ (insert e S).card) = (C ρ * C (ρ ^ S.card) :
      MvPolynomial κ ℝ) := fun S hS' ↦ by
    rw [card_insert_of_notMem (hS S hS'), pow_succ, map_mul, mul_comm]
  constructor
  · rw [walsh, sum_powerset_insert he, walsh, walsh, mul_sum]
    congr 1
    refine sum_congr rfl fun S hS' ↦ ?_
    rw [insert_inter_of_notMem heV, hcard S hS']
    ring
  · rw [walsh, sum_powerset_insert he, sub_eq_add_neg, walsh, walsh, mul_sum, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun S hS' ↦ by rw [inter_insert_of_notMem (hS S hS')]
    · refine sum_congr rfl fun S hS' ↦ ?_
      rw [← insert_inter_distrib, card_insert_of_notMem fun h ↦ hS S hS' (mem_inter.1 h).1,
        pow_succ, hcard S hS']
      ring

private theorem norm2_insert {e : ι} {D : Finset ι} (he : e ∉ D)
    (a : Finset ι → MvPolynomial κ ℝ) :
    norm2 (insert e D) a = norm2 D a + norm2 D (fun S ↦ a (insert e S)) := by
  rw [norm2, sum_powerset_insert he]
  rfl

/-- **The core**: `E_x[∏ᵢ (T_ρ fᵢ)(x)²] ≤ ∏ᵢ E[fᵢ²]`, as `2^{|D|}` times it, for arbitrary
polynomial coefficients. -/
private theorem isSumSq_core {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (D : Finset ι) :
    ∀ a : Fin s → Finset ι → MvPolynomial κ ℝ, IsSumSq (2 ^ D.card * ∏ i, norm2 D (a i) -
      ∑ U ∈ D.powerset, ∏ i, walsh ρ D (a i) U ^ 2) := by
  induction D using Finset.induction_on with
  | empty =>
    intro a
    have e : (2 ^ (∅ : Finset ι).card * ∏ i, norm2 ∅ (a i) -
        ∑ U ∈ (∅ : Finset ι).powerset, ∏ i, walsh ρ ∅ (a i) U ^ 2 : MvPolynomial κ ℝ) = 0 := by
      simp [norm2, walsh]
    rw [e]
    exact IsSumSq.zero
  | insert e D he ih =>
    intro a
    -- `fᵢ = hᵢ + xₑ gᵢ`, and the mixed families `b R`.
    set a' : Fin s → Finset ι → MvPolynomial κ ℝ := fun i S ↦ a i (insert e S)
    set b : Finset (Fin s) → Fin s → Finset ι → MvPolynomial κ ℝ :=
      fun R i ↦ if i ∈ R then a' i else a i
    set G : Fin s → Finset ι → MvPolynomial κ ℝ := fun i ↦ walsh ρ D (a' i)
    set H : Fin s → Finset ι → MvPolynomial κ ℝ := fun i ↦ walsh ρ D (a i)
    have hU : ∑ U ∈ (insert e D).powerset, ∏ i, walsh ρ (insert e D) (a i) U ^ 2 =
        ∑ V ∈ D.powerset, (∏ i, (H i V + C ρ * G i V) ^ 2 + ∏ i, (H i V - C ρ * G i V) ^ 2) := by
      rw [sum_powerset_insert he, ← sum_add_distrib]
      refine sum_congr rfl fun V hV ↦ ?_
      congr 1 <;> refine prod_congr rfl fun i _ ↦ ?_
      · rw [(walsh_insert ρ he (a i) (mem_powerset.1 hV)).1]
      · rw [(walsh_insert ρ he (a i) (mem_powerset.1 hV)).2]
    have hN : ∏ i, norm2 (insert e D) (a i) = ∑ R, ∏ i, norm2 D (b R i) := by
      simp_rw [norm2_insert he, add_comm (norm2 D (a _)), prod_add_eq_sum_ite]
      refine sum_congr rfl fun R _ ↦ prod_congr rfl fun i _ ↦ ?_
      simp only [b]
      split_ifs <;> rfl
    have hP : ∀ V, ∏ i, (G i V ^ 2 + H i V ^ 2) = ∑ R, ∏ i, walsh ρ D (b R i) V ^ 2 := by
      intro V
      rw [prod_add_eq_sum_ite]
      refine sum_congr rfl fun R _ ↦ prod_congr rfl fun i _ ↦ ?_
      simp only [b, G, H]
      split_ifs <;> rfl
    have h₁ : ∑ R, (2 ^ D.card * ∏ i, norm2 D (b R i) -
        ∑ U ∈ D.powerset, ∏ i, walsh ρ D (b R i) U ^ 2) =
        2 ^ D.card * ∑ R, ∏ i, norm2 D (b R i) -
          ∑ V ∈ D.powerset, ∏ i, (G i V ^ 2 + H i V ^ 2) := by
      rw [sum_sub_distrib, ← mul_sum, sum_comm]
      exact congrArg _ (sum_congr rfl fun V _ ↦ (hP V).symm)
    have key : 2 ^ (insert e D).card * ∏ i, norm2 (insert e D) (a i) -
        ∑ U ∈ (insert e D).powerset, ∏ i, walsh ρ (insert e D) (a i) U ^ 2 =
        2 * ∑ R, (2 ^ D.card * ∏ i, norm2 D (b R i) -
          ∑ U ∈ D.powerset, ∏ i, walsh ρ D (b R i) U ^ 2) +
        ∑ V ∈ D.powerset, (2 * ∏ i, (G i V ^ 2 + H i V ^ 2) -
          (∏ i, (H i V + C ρ * G i V) ^ 2 + ∏ i, (H i V - C ρ * G i V) ^ 2)) := by
      rw [h₁, sum_sub_distrib, ← mul_sum, card_insert_of_notMem he, hU, hN, pow_succ]
      ring
    rw [key]
    exact ((IsSumSq.ofNat 2).mul (IsSumSq.sum fun R _ ↦ ih (b R))).add
      (IsSumSq.sum fun V _ ↦ isSumSq_onePoint (fun i ↦ G i V) (fun i ↦ H i V) hρ)

end Induction

/-! ### On the hypercube `ι → Bool` -/

section Cube

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι]

/-- **Hypercontractivity on the hypercube, as a sum of squares**, for `(2s - 1) ρ² ≤ 1`: for `s`
functions `fᵢ(x) = ∑_S aᵢ(S) χ_S(x)` with arbitrary polynomial coefficients `aᵢ(S)`,
`∏ᵢ ∑_S aᵢ(S)² - E_x[∏ᵢ (T_ρ fᵢ)(x)²]` is a sum of squares. -/
theorem Cube.isSumSq_hypercontractive {s : ℕ} {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (a : Fin s → Finset ι → MvPolynomial κ ℝ) :
    IsSumSq (∏ i, ∑ S : Finset ι, a i S ^ 2 - C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
      ∑ x : ι → Bool, ∏ i, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S) ^ 2) := by
  have hcore := isSumSq_core hρ (univ : Finset ι) a
  have hnorm : ∀ i, norm2 (univ : Finset ι) (a i) = ∑ S : Finset ι, a i S ^ 2 := fun i ↦ by
    simp only [norm2, powerset_univ]
  have hwalsh : ∀ x i, walsh ρ (univ : Finset ι) (a i) (Cube.equivFinset x) =
      ∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S := fun x i ↦ by
    simp only [walsh, powerset_univ, Cube.neg_one_pow_card_inter_equivFinset]
    exact sum_congr rfl fun S _ ↦ by rw [← map_mul, mul_comm (Cube.chi S x)]
  rw [card_univ, Cube.sum_powerset_univ] at hcore
  simp only [hnorm, hwalsh] at hcore
  have hc : C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 : MvPolynomial κ ℝ) ^ Fintype.card ι = 1 := by
    rw [← map_ofNat C 2, ← map_pow, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  have e : ∏ i, ∑ S : Finset ι, a i S ^ 2 - C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
      ∑ x : ι → Bool, ∏ i, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S) ^ 2 =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 ^ Fintype.card ι * ∏ i, ∑ S : Finset ι, a i S ^ 2 -
        ∑ x : ι → Bool, ∏ i, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S) ^ 2) := by
    linear_combination (-(∏ i, ∑ S : Finset ι, a i S ^ 2)) * hc
  rw [e]
  exact (isSumSq_C (by positivity)).mul hcore

end Cube

namespace Derives

/-- **Hypercontractivity on the hypercube** `E_x[∏ᵢ (T_ρ fᵢ)(x)²] ≤ ∏ᵢ E_x[fᵢ²]`, for every real
`ρ` with `(2s - 1) ρ² ≤ 1`: for `s` functions `fᵢ(x) = ∑_S f̂ᵢ(S) χ_S(x)` on the cube
`ι → Bool` with indeterminate coefficients `f̂ᵢ(S) = X (i, S)`,
`T_ρ fᵢ(x) = ∑_S ρ^{|S|} f̂ᵢ(S) χ_S(x)`, `E_x[fᵢ²] = ∑_S f̂ᵢ(S)²`, and `E_x` the average over the
`2^n` points, `n = |ι|`: from no hypotheses, in degree `2s` and size `2 · 4^{sn}`.

Known; SoS proofs in [OZ13, Theorem 4.4] (two functions) and, for any number of functions, [KOTZ16,
Theorem 3.4] (for `ρ ≥ 0`); here also `ρ < 0`. -/
theorem hypercontractive {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) {ρ : ℝ}
    (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0 (2 * 4 ^ (s * Fintype.card ι))
      (∏ i : Fin s, ∑ S : Finset ι, X (i, S) ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool,
          ∏ i : Fin s, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * X (i, S)) ^ 2) := by
  set R := MvPolynomial (Fin s × Finset ι) ℝ
  set n := Fintype.card ι
  set N : Fin s → R := fun i ↦ ∑ S : Finset ι, X (i, S) ^ 2
  set W : (ι → Bool) → Fin s → R := fun x i ↦
    ∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * X (i, S)
  have hprod : ∀ f : Fin s → R, (∀ i, (f i).totalDegree ≤ 2) →
      (∏ i, f i).totalDegree ≤ 2 * s := fun f hf ↦
    (totalDegree_prod_le_of_le _ fun i _ ↦ hf i).trans_eq
      (by rw [card_univ, Fintype.card_fin, mul_comm])
  have hWdeg : ∀ x i, (W x i).totalDegree ≤ 1 := fun x i ↦
    totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
  have hNnorm : ∀ i, coeffNorm1 (N i) ≤ 2 ^ n := fun i ↦
    (coeffNorm1_sum_le_card_mul _ _ fun S _ ↦ (coeffNorm1_X_pow _ 2).le).trans_eq (by
      rw [card_univ, Fintype.card_finset, mul_one]
      norm_cast)
  have hWnorm : ∀ x i, coeffNorm1 (W x i) ≤ 2 ^ n := fun x i ↦ by
    have hs : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (Fin.pos i)
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have hρ1 : |ρ| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans_eq ?_
    · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_mul, Cube.chi_eq_neg_one_pow, abs_pow,
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact pow_le_one₀ (abs_nonneg ρ) hρ1
    · rw [card_univ, Fintype.card_finset, mul_one]
      norm_cast
  refine of_isSumSq ∅ (Cube.isSumSq_hypercontractive hρ fun i S ↦ X (i, S)) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le (hprod N fun i ↦ ?_) ?_)
    · exact totalDegree_finsetSum_le fun S _ ↦ (totalDegree_X_pow _ _).le
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦ hprod _ fun i ↦
        (totalDegree_pow_le_of_le 2 (hWdeg x i)).trans_eq (mul_one 2))
  · have h₁ : coeffNorm1 (∏ i, N i) ≤ (4 ^ n) ^ s :=
      calc coeffNorm1 (∏ i, N i) ≤ ∏ i, coeffNorm1 (N i) := coeffNorm1_prod_le _ _
        _ ≤ ∏ _i : Fin s, (4 : ℝ) ^ n := prod_le_prod₀ (fun i _ ↦ coeffNorm1_nonneg _)
            fun i _ ↦ (hNnorm i).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
        _ = (4 ^ n) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
    have h₂ : coeffNorm1 (C ((2 ^ n : ℝ)⁻¹) * ∑ x, ∏ i, W x i ^ 2) ≤ (4 ^ n) ^ s := by
      rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
      have hx : ∀ x, coeffNorm1 (∏ i, W x i ^ 2) ≤ (4 ^ n) ^ s := fun x ↦ by
        have hi : ∀ i, coeffNorm1 (W x i ^ 2) ≤ 4 ^ n := fun i ↦
          (coeffNorm1_pow_le_of_le (hWnorm x i) 2).trans_eq (by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num)
        calc coeffNorm1 (∏ i, W x i ^ 2) ≤ ∏ i, coeffNorm1 (W x i ^ 2) := coeffNorm1_prod_le _ _
          _ ≤ ∏ _i : Fin s, (4 : ℝ) ^ n :=
              prod_le_prod₀ (fun i _ ↦ coeffNorm1_nonneg _) fun i _ ↦ hi i
          _ = (4 ^ n) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
      calc (2 ^ n : ℝ)⁻¹ * coeffNorm1 (∑ x, ∏ i, W x i ^ 2)
          ≤ (2 ^ n : ℝ)⁻¹ * (((univ : Finset (ι → Bool)).card : ℝ) * (4 ^ n) ^ s) :=
            mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _ fun x _ ↦ hx x)
              (by positivity)
        _ = (4 ^ n) ^ s := by
            rw [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
              ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (by rw [mul_comm s n, pow_mul]; ring)

/-- Monotonicity in each factor of Bonami's lemma, for `r ≥ 1`:
`∏ᵢ ∑_{|S| ≤ dᵢ} r^{|S|} f̂ᵢ(S)² ≤ ∏ᵢ r^{dᵢ} ∑_{|S| ≤ dᵢ} f̂ᵢ(S)²`, from no hypotheses, in degree
`2s` and size `2 r^{d₁ + ⋯ + d_s} 2^{sn}`, `n = |ι|`. -/
private theorem bonami_mono {ι : Type*} [Fintype ι] {s : ℕ} (d : Fin s → ℕ)
    {r : ℝ} (hr1 : 1 ≤ r) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      (2 * r ^ (∑ i, d i) * (2 ^ Fintype.card ι) ^ s)
      (∏ i : Fin s, C (r ^ d i) * ∑ S with S.card ≤ d i, X (i, S) ^ 2 -
        ∏ i : Fin s, ∑ S with S.card ≤ d i, C (r ^ S.card) * X (i, S) ^ 2) := by
  set R := MvPolynomial (Fin s × Finset ι) ℝ
  set A : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, C (r ^ S.card) * X (i, S) ^ 2
  set B : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, X (i, S) ^ 2
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hAs : ∀ i ∈ (univ : Finset (Fin s)), IsSumSq (A i) := fun i _ ↦
    IsSumSq.sum fun S _ ↦ (isSumSq_C (pow_nonneg hr0 _)).mul (IsSumSq.sq _)
  have hBA : ∀ i ∈ (univ : Finset (Fin s)), IsSumSq (C (r ^ d i) * B i - A i) := fun i _ ↦ by
    have e : C (r ^ d i) * B i - A i =
        ∑ S with S.card ≤ d i, C (r ^ d i - r ^ S.card) * X (i, S) ^ 2 := by
      simp only [A, B, mul_sum, ← sum_sub_distrib, map_sub]
      exact sum_congr rfl fun S _ ↦ by ring
    rw [e]
    exact IsSumSq.sum fun S hS ↦ (isSumSq_C (sub_nonneg.2
      (pow_le_pow_right₀ hr1 (mem_filter.1 hS).2))).mul (IsSumSq.sq _)
  have hcard : ∀ i,
      ((univ.filter fun S : Finset ι ↦ S.card ≤ d i).card : ℝ) ≤ 2 ^ Fintype.card ι := fun i ↦ by
    have := card_filter_le (univ : Finset (Finset ι)) fun S ↦ S.card ≤ d i
    rw [card_univ, Fintype.card_finset] at this
    exact_mod_cast this
  have hAn : ∀ i, coeffNorm1 (A i) ≤ r ^ d i * 2 ^ Fintype.card ι := fun i ↦ by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := r ^ d i) fun S hS ↦ ?_).trans ?_
    · rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (pow_nonneg hr0 _)]
      exact pow_le_pow_right₀ hr1 (mem_filter.1 hS).2
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hcard i) (pow_nonneg hr0 _)
  have hBn : ∀ i, coeffNorm1 (C (r ^ d i) * B i) ≤ r ^ d i * 2 ^ Fintype.card ι := fun i ↦ by
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    refine mul_le_mul_of_nonneg_left ((coeffNorm1_sum_le_card_mul _ _ (b := 1)
      fun S _ ↦ (coeffNorm1_X_pow _ 2).le).trans ?_) (pow_nonneg hr0 _)
    rw [mul_one]
    exact hcard i
  have hprod : ∀ f : Fin s → R, (∀ i, (f i).totalDegree ≤ 2) →
      (∏ i, f i).totalDegree ≤ 2 * s := fun f hf ↦
    (totalDegree_prod_le_of_le _ fun i _ ↦ hf i).trans_eq
      (by rw [card_univ, Fintype.card_fin, mul_comm])
  have hAd : ∀ i, (A i).totalDegree ≤ 2 := fun i ↦ totalDegree_finsetSum_le fun S _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ _).le
  have hBd : ∀ i, (C (r ^ d i) * B i).totalDegree ≤ 2 := fun i ↦ (totalDegree_C_mul_le _ _).trans
    (totalDegree_finsetSum_le fun S _ ↦ (totalDegree_X_pow _ _).le)
  have hpn : ∀ f : Fin s → R, (∀ i, coeffNorm1 (f i) ≤ r ^ d i * 2 ^ Fintype.card ι) →
      coeffNorm1 (∏ i, f i) ≤ r ^ (∑ i, d i) * (2 ^ Fintype.card ι) ^ s := fun f hf ↦
    calc coeffNorm1 (∏ i, f i) ≤ ∏ i, coeffNorm1 (f i) := coeffNorm1_prod_le _ _
      _ ≤ ∏ i, (r ^ d i * 2 ^ Fintype.card ι) :=
          prod_le_prod₀ (fun i _ ↦ coeffNorm1_nonneg _) fun i _ ↦ hf i
      _ = r ^ (∑ i, d i) * (2 ^ Fintype.card ι) ^ s := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
  exact of_isSumSq ∅ (isSumSq_prod_sub_prod univ hAs hBA)
    ((totalDegree_sub _ _).trans (max_le (hprod _ hBd) (hprod _ hAd)))
    ((coeffNorm1_sub_le_of_le (hpn _ hBn) (hpn _ hAn)).trans_eq (by ring))

/-- **Bonami's lemma** `E_x[∏ᵢ fᵢ(x)²] ≤ (2s - 1)^{d₁ + ⋯ + d_s} ∏ᵢ E_x[fᵢ²]` for `s` functions
`fᵢ(x) = ∑_{|S| ≤ dᵢ} f̂ᵢ(S) χ_S(x)` of degree at most `dᵢ` on the cube `ι → Bool`, with
indeterminate coefficients `f̂ᵢ(S) = X (i, S)` and `E_x[fᵢ²] = ∑_{|S| ≤ dᵢ} f̂ᵢ(S)²`: from no
hypotheses, in degree `2s` and size `4 (2s - 1)^{s (d₁ + ⋯ + d_s)} 4^{sn}`, `n = |ι|`.

Known; SoS proof in [BBHKSZ12, Lemma 5.1] (two functions); for any number of functions it follows
from [KOTZ16, Theorem 3.4]. -/
theorem bonami {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) (d : Fin s → ℕ) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      (4 * (2 * s - 1 : ℝ) ^ (s * ∑ i, d i) * 4 ^ (s * Fintype.card ι))
      (C ((2 * s - 1 : ℝ) ^ ∑ i, d i) * ∏ i : Fin s, ∑ S with S.card ≤ d i, X (i, S) ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool,
          ∏ i : Fin s, (∑ S with S.card ≤ d i, C (Cube.chi S x) * X (i, S)) ^ 2) := by
  set R := MvPolynomial (Fin s × Finset ι) ℝ
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine (zero _ _ _ (by norm_num)).congr ?_
    simp only [univ_eq_empty, prod_empty, sum_empty, pow_zero, map_one, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← map_ofNat C 2, ← map_pow, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, sub_self]
  set r : ℝ := 2 * s - 1 with hr
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    linarith
  set q : ℝ := Real.sqrt r
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hr1
  have hq2 : q ^ 2 = r := Real.sq_sqrt (by linarith)
  set ρ : ℝ := q⁻¹
  have hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1 := by
    rw [← hr, inv_pow, hq2, mul_inv_cancel₀ (by positivity)]
  have hρq : ∀ m : ℕ, ρ ^ m * q ^ m = 1 := fun m ↦ by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  set D := ∑ i, d i
  have hdD : ∀ i, d i ≤ D := fun i ↦ single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)
  -- Hypercontractivity at `ρ = 1/√(2s - 1)`, substituting `f̂ᵢ(S) ↦ ρ^{-|S|} f̂ᵢ(S)` on `|S| ≤ dᵢ`.
  set φ : Fin s × Finset ι → R := fun j ↦ if j.2.card ≤ d j.1 then C (q ^ j.2.card) * X j else 0
  have hφd : ∀ j, (φ j).totalDegree ≤ 1 := fun j ↦ by
    simp only [φ]
    split_ifs
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
    · simp
  have hφn : ∀ j, coeffNorm1 (φ j) ≤ q ^ D := fun j ↦ by
    simp only [φ]
    split_ifs with h
    · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ hq1 (h.trans (hdD j.1))
    · rw [coeffNorm1_zero]
      positivity
  have h1 := (hypercontractive (ι := ι) s hρ).subst φ (e := 1) hφd (one_le_pow₀ hq1) hφn
  set A : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, C (r ^ S.card) * X (i, S) ^ 2
  set B : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, X (i, S) ^ 2
  set F : (ι → Bool) → Fin s → R := fun x i ↦ ∑ S with S.card ≤ d i, C (Cube.chi S x) * X (i, S)
  have hA : ∀ i, ∑ S : Finset ι, φ (i, S) ^ 2 = A i := fun i ↦ by
    simp only [A, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [φ]
    split_ifs
    · rw [mul_pow, ← map_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hq2]
    · rw [zero_pow two_ne_zero]
  have hF : ∀ x i, ∑ S : Finset ι, C ρ ^ S.card * C (Cube.chi S x) * φ (i, S) = F x i :=
    fun x i ↦ by
    simp only [F, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [φ]
    split_ifs
    · rw [← map_pow, show ∀ a b c : ℝ, ∀ y : R, C a * C b * (C c * y) = C (a * c) * (C b * y) by
        intro a b c y; rw [C_mul]; ring, hρq, C_1, one_mul]
    · rw [mul_zero]
  have h1' : Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      (r ^ (s * D) * (2 * 4 ^ (s * Fintype.card ι)))
      (∏ i, A i - C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, ∏ i, F x i ^ 2) := by
    refine ((h1.of_subset (by simp)).mono (by rw [mul_one])
      (le_of_eq ?_)).congr ?_
    · rw [← pow_mul, show D * (2 * s) = 2 * (s * D) by ring, pow_mul, hq2]
    · simp only [map_sub, map_prod, map_sum, map_pow, map_mul, aeval_X, aeval_C, algebraMap_eq,
        hA, hF]
  -- Monotonicity: `∏ᵢ Aᵢ ≤ ∏ᵢ (2s - 1)^{dᵢ} Bᵢ`.
  refine ((h1'.add (bonami_mono d hr1)).mono_size ?_).congr ?_
  · have hD : r ^ D ≤ r ^ (s * D) := pow_le_pow_right₀ hr1 (Nat.le_mul_of_pos_left D hs)
    have h4 : ((2 : ℝ) ^ Fintype.card ι) ^ s ≤ 4 ^ (s * Fintype.card ι) := by
      rw [← pow_mul, mul_comm (Fintype.card ι) s]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have := mul_le_mul hD h4 (by positivity) (by positivity)
    linarith
  · rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
    ring

end Derives

end SoS
