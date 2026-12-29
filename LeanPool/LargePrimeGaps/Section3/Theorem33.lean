/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section3.Layout

/-!
# Theorem 3.3: the rational interpolation determinant

Data: integers `κ ≥ r₁ ≥ 1`, `r₀ ≥ 1`, `N = r₀ + r₁`, nodes
`0 < v_lo ≤ v_0 < ⋯ < v_{N-1} ≤ v_hi`, and `a_i v_i ^ κ + d_i = m` with `0 ≤ d_i ≤ δ`;
`Δ = det [v_i ^ α (α < r₀) | a_i v_i ^ γ (γ < r₁)]` (`interpMat`).

`interpolation_det_bound` (**Theorem 3.3**): under (NV),
`(1 + τ) r₁ N (N - 1) ^ (r₁ - 1) δ v_hi ^ (N - 1) < m` with `τ = (v_hi / v_lo) ^ (r₀ (κ - r₁))`,
we have `Δ ≠ 0` and (R): `sf(N - 1) v_lo ^ (r₁ (κ + r₀)) < 2 V(v) m ^ r₁ Π`.

The proof follows the paper, using Lemma 3.1 (`gen_vandermonde_bounds`) and Lemma 3.2
(`superfactorial_mul_le_abs_det_interpMat`):

* rows are multiplied by `v_i ^ κ` and the last `r₁` columns divided by `m`, so the matrix
  becomes `U + P` with `U = [v ^ e₀(j)]` (the main term `D₀`) and `P` the perturbation
  `-(d_i / m) v_i ^ γ` in the second block (`scaled_det_interpMat_eq`, Step 1);
* `det (U + P) - det U` is expanded over sets of columns (`det_add_cols`); each term is bounded by
  iterated column expansion (`abs_det_subMat_le`), Lemma 3.1 for the remaining generalised
  Vandermonde minors, `V(v_{I^c}) ≤ V(v)`, Step 3 (`sigma_compl_le`) and the exponent count
  (`exp_compl_le`) (`perturbation_bound`, Steps 2–4). The sum over sets is evaluated exactly as
  `(1 + w) ^ r₁ - 1 ≤ e^z - 1`, which gives the paper's bound `τ (e^z - 1)`; non-vanishing uses
  `e^{-z} ≥ 1 - z`;
* the upper bound (2) for `D₀` uses `w_i = 1 / v_i` and the reflected exponent set
  (`abs_det_mainTerm_upper`).
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Matrix Real

/-- The perturbation `P` of the paper (nonzero in the second block only). -/
noncomputable def perturbationMat (r0 κ : ℕ) {N : ℕ} (m : ℝ) (d : Fin N → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => if (j : ℕ) < r0 then 0 else -(d i / m) * x i ^ mainExponent κ r0 j

/-- The product of the column scalings of `scaled_det_interpMat_eq`: `1` on the first block, `m` on
the second. -/
theorem prod_secondBlock_scaling {r0 r1 : ℕ} (m : ℝ) :
    ∏ j : Fin (r0 + r1), (if (j : ℕ) < r0 then (1 : ℝ) else m) = m ^ r1 := by
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (r0 + r1))))
    (fun j => (j : ℕ) < r0)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  omega

/-- Rows times `v i ^ κ`, second block divided by `m`:
`(∏ v i ^ κ) Δ = m ^ r₁ det (U + P)`. -/
theorem scaled_det_interpMat_eq {r0 r1 κ m : ℕ} (hm : 1 ≤ m) (v a d : Fin (r0 + r1) → ℕ)
    (had : ∀ i, a i * v i ^ κ + d i = m) :
    (∏ i, ((v i : ℝ)) ^ κ) * ((interpMat r0 r1 (fun i => (v i : ℤ)) (fun i => (a i : ℤ))).det : ℝ) =
      (m : ℝ) ^ r1 * (genVandermonde (fun i => (v i : ℝ)) (mainExponent κ r0) +
        perturbationMat r0 κ m (fun i => (d i : ℝ)) (fun i => (v i : ℝ))).det := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hcast :=
      (Int.castRingHom ℝ).map_det (interpMat r0 r1 (fun i => (v i : ℤ)) (fun i => (a i : ℤ)))
  rw [eq_intCast, RingHom.mapMatrix_apply] at hcast
  rw [hcast, ← prod_secondBlock_scaling (r0 := r0) (r1 := r1) (m : ℝ),
    ← det_mul_row (fun j : Fin (r0 + r1) => if (j : ℕ) < r0 then (1 : ℝ) else m),
    ← det_mul_column (fun i => ((v i : ℝ)) ^ κ)]
  congr 1
  ext i j
  have hadi : (a i : ℝ) * (v i : ℝ) ^ κ + d i = m := by exact_mod_cast had i
  simp only [of_apply]
  rw [Matrix.add_apply]
  simp only [of_apply, map_apply, interpMat, genVandermonde, perturbationMat, mainExponent,
    eq_intCast]
  split_ifs with h
  · push_cast
    ring
  · push_cast
    field_simp
    linear_combination (v i : ℝ) ^ ((j : ℕ) - r0) * hadi

/-- One term of the expansion: for a nonempty set `T` of columns of the
second block, the determinant with the columns `T` taken from `P` is at most
`τ σ₀ v_lo ^ |μ₀| V(v) · w ^ |T|`, `w = N (δ / m) (N - 1) ^ (r₁ - 1) v_hi ^ (N - 1)`. -/
theorem perturbation_term_bound {r0 r1 κ : ℕ} (hr1 : 1 ≤ r1) (hκ : r1 ≤ κ)
    {x : Fin (r0 + r1) → ℝ} {vlo vhi δ m : ℝ} {d : Fin (r0 + r1) → ℝ}
    (hlo : 0 < vlo) (hhi : 1 ≤ vhi) (hm : 0 < m) (hxinj : Function.Injective x)
    (hx1 : ∀ i j, i ≠ j → 1 ≤ |x j - x i|) (hxb : ∀ i, vlo ≤ x i ∧ x i ≤ vhi)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ δ) (T : Finset (Fin (r0 + r1)))
    (hT : T ⊆ secondBlock r0 (r0 + r1)) :
    |(of fun i j =>
        if j ∈ Tᶜ then genVandermonde x (mainExponent κ r0) i j
        else perturbationMat r0 κ m d x i j).det| ≤
      ((vhi / vlo) ^ (r0 * (κ - r1)) * sigma (mainExponentSet κ r0 r1) *
          vlo ^ muSize (mainExponentSet κ r0 r1) * vandermondeProd x) *
      (((r0 + r1 : ℕ) : ℝ) * (δ / m) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
        vhi ^ (r0 + r1 - 1)) ^ T.card := by
  set F : Fin (r0 + r1) → Fin (r0 + r1) → ℝ :=
    fun i j =>
      if j ∈ T then perturbationMat r0 κ m d x i j else genVandermonde x (mainExponent κ r0) i j
    with hFdef
  have hmat :
      (of fun i j =>
          if j ∈ Tᶜ then genVandermonde x (mainExponent κ r0) i j
          else perturbationMat r0 κ m d x i j)
      = subMat F id id := by
    ext i j
    simp only [of_apply, subMat, F, mem_compl, id]
    split_ifs <;> rfl
  have hx0 : ∀ i, 0 ≤ x i := fun i => hlo.le.trans (hxb i).1
  have hδ : 0 ≤ δ := (hd ⟨r0, by omega⟩).1.trans (hd ⟨r0, by omega⟩).2
  have hη : 0 ≤ δ / m := div_nonneg hδ hm.le
  have hW : ∀ t : Fin (r0 + r1), 0 ≤ vhi ^ mainExponent κ r0 t := fun t =>
      pow_nonneg (by linarith) _
  have hF : ∀ i, ∀ t ∈ T, |F i t| ≤ δ / m * vhi ^ mainExponent κ r0 t := by
    intro i t ht
    have ht2 := hT ht
    rw [secondBlock, mem_filter] at ht2
    have hnt : ¬ (t : ℕ) < r0 := by omega
    simp only [F, ht, ↓reduceIte, perturbationMat, of_apply, hnt]
    rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (hd i).1, abs_of_pos hm,
      abs_of_nonneg (pow_nonneg (hx0 i) _)]
    exact mul_le_mul (div_le_div_of_nonneg_right (hd i).2 hm.le)
      (pow_le_pow_left₀ (hx0 i) (hxb i).2 _) (pow_nonneg (hx0 i) _) hη
  have H : ∀ (k : ℕ) (ρ c : Fin k → Fin (r0 + r1)), StrictMono ρ → Function.Injective c →
      univ.image c = Tᶜ → |(subMat F ρ c).det| ≤
        sigma (Tᶜ.image (mainExponent κ r0)) * vhi ^ muSize (Tᶜ.image (mainExponent κ r0)) *
            vandermondeProd x := by
    intro k ρ c hρ hc himg
    have hcT : ∀ j, c j ∉ T := fun j h => by
      have : c j ∈ univ.image c := mem_image_of_mem _ (mem_univ _)
      rw [himg, mem_compl] at this
      exact this h
    have hsub : subMat F ρ c = genVandermonde (x ∘ ρ) (mainExponent κ r0 ∘ c) := by
      ext i j
      simp [subMat, F, hcT, genVandermonde]
    rw [hsub]
    have hsch := (gen_vandermonde_bounds k (x ∘ ρ) (mainExponent κ r0 ∘ c) vlo vhi hlo
      (hxinj.comp hρ.injective) ((mainExponent_injective hκ).comp hc) fun i => hxb (ρ i)).2
    have himg' : univ.image (mainExponent κ r0 ∘ c) = Tᶜ.image (mainExponent κ r0) := by
      rw [← image_image, himg]
    rw [himg'] at hsch
    refine hsch.trans (mul_le_mul_of_nonneg_left (vandermondeProd_comp_le x hx1 hρ) ?_)
    exact mul_nonneg (sigma_nonneg _) (pow_nonneg (by linarith) _)
  have hfilt : (univ.image (id : Fin (r0 + r1) → Fin (r0 + r1))).filter (· ∈ T) = T := by
    ext; simp
  have hfilt' : (univ.image (id : Fin (r0 + r1) → Fin (r0 + r1))).filter (· ∉ T) = Tᶜ := by
    ext; simp
  have key :=
      abs_det_subMat_le F T Tᶜ (fun t : Fin (r0 + r1) => vhi ^ mainExponent κ r0 t) hη hW hF H
    T.card (r0 + r1) id id strictMono_id Function.injective_id (by rw [hfilt]) hfilt'
  rw [hfilt] at key
  rw [hmat]
  refine key.trans ?_
  -- the numerical comparison
  have f1 : ((T.card.factorial : ℕ) : ℝ) * ((r0 + r1).choose T.card : ℝ) ≤
      ((r0 + r1 : ℕ) : ℝ) ^ T.card := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.descFactorial_le_pow (r0 + r1) T.card
  have f2 : ∏ t ∈ T, vhi ^ mainExponent κ r0 t = vhi ^ (∑ t ∈ T, mainExponent κ r0 t) :=
      prod_pow_eq_pow_sum _ _ _
  have f3 := sigma_compl_le hr1 hκ T hT
  have f4 : vhi ^ (∑ t ∈ T, mainExponent κ r0 t) * vhi ^ muSize (Tᶜ.image (mainExponent κ r0)) ≤
      vhi ^ muSize (mainExponentSet κ r0 r1) * (vhi ^ (r0 + r1 - 1)) ^ T.card := by
    rw [← pow_add, ← pow_mul, ← pow_add, mul_comm (r0 + r1 - 1) T.card]
    exact pow_le_pow_right₀ hhi (exp_compl_le hκ T)
  have f5 : vhi ^ muSize (mainExponentSet κ r0 r1) =
      (vhi / vlo) ^ (r0 * (κ - r1)) * vlo ^ muSize (mainExponentSet κ r0 r1) := by
    rw [muSize_mainExponentSet hκ, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hlo.ne')]
  have hs0 := sigma_nonneg (Tᶜ.image (mainExponent κ r0))
  have hV := vandermondeProd_nonneg x
  have hvhi0 : (0 : ℝ) ≤ vhi := by linarith
  calc (T.card.factorial : ℝ) * ((r0 + r1).choose T.card) * (δ / m) ^ T.card *
        (∏ t ∈ T, vhi ^ mainExponent κ r0 t) *
        (sigma (Tᶜ.image (mainExponent κ r0)) * vhi ^
            muSize (Tᶜ.image (mainExponent κ r0)) * vandermondeProd x)
      = ((T.card.factorial : ℝ) * ((r0 + r1).choose T.card)) * (δ / m) ^ T.card *
          sigma (Tᶜ.image (mainExponent κ r0)) *
          (vhi ^ (∑ t ∈ T, mainExponent κ r0 t) * vhi ^ muSize (Tᶜ.image (mainExponent κ r0))) *
              vandermondeProd x := by
        rw [f2]; ring
    _ ≤ ((r0 + r1 : ℕ) : ℝ) ^ T.card * (δ / m) ^ T.card *
          (sigma (mainExponentSet κ r0 r1) * (((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1)) ^ T.card) *
          (vhi ^ muSize (mainExponentSet κ r0 r1) * (vhi ^ (r0 + r1 - 1)) ^ T.card) *
              vandermondeProd x := by
        gcongr
        exact mul_nonneg (by positivity) (mul_nonneg (sigma_nonneg _) (by positivity))
    _ = _ := by rw [f5]; ring

/-- Steps 2–4 of Theorem 3.3: `|det (U + P) - det U| ≤ τ σ₀ v_lo ^ |μ₀| V(v) ((1 + w) ^ r₁ - 1)`.
-/
theorem perturbation_bound {r0 r1 κ : ℕ} (hr1 : 1 ≤ r1) (hκ : r1 ≤ κ)
    {x : Fin (r0 + r1) → ℝ} {vlo vhi δ m : ℝ} {d : Fin (r0 + r1) → ℝ}
    (hlo : 0 < vlo) (hhi : 1 ≤ vhi) (hm : 0 < m) (hxinj : Function.Injective x)
    (hx1 : ∀ i j, i ≠ j → 1 ≤ |x j - x i|) (hxb : ∀ i, vlo ≤ x i ∧ x i ≤ vhi)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ δ) :
    |(genVandermonde x (mainExponent κ r0) + perturbationMat r0 κ m d x).det -
        (genVandermonde x (mainExponent κ r0)).det| ≤
      ((vhi / vlo) ^ (r0 * (κ - r1)) * sigma (mainExponentSet κ r0 r1) *
          vlo ^ muSize (mainExponentSet κ r0 r1) * vandermondeProd x) *
      ((1 + ((r0 + r1 : ℕ) : ℝ) * (δ / m) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
        vhi ^ (r0 + r1 - 1)) ^ r1 - 1) := by
  set U := genVandermonde x (mainExponent κ r0)
  set P := perturbationMat r0 κ m d x
  set M0 := (vhi / vlo) ^ (r0 * (κ - r1)) * sigma (mainExponentSet κ r0 r1) *
    vlo ^ muSize (mainExponentSet κ r0 r1) * vandermondeProd x
  set w := ((r0 + r1 : ℕ) : ℝ) * (δ / m) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
    vhi ^ (r0 + r1 - 1)
  set f : Finset (Fin (r0 + r1)) → ℝ :=
    fun s => (of fun i j => if j ∈ s then U i j else P i j).det with hf
  have hsum : (U + P).det = f univ + ∑ T ∈ univ.erase ∅, f Tᶜ := by
    have h1 : (U + P).det = ∑ s, f s := det_add_cols U P
    have h2 : ∑ s, f s = ∑ T, f Tᶜ :=
      (Equiv.sum_comp (Function.Involutive.toPerm _ compl_involutive) f).symm
    have h3 : ∑ T, f Tᶜ = f (∅ : Finset (Fin (r0 + r1)))ᶜ + ∑ T ∈ univ.erase ∅, f Tᶜ :=
      (add_sum_erase _ _ (mem_univ _)).symm
    rw [h1, h2, h3, compl_empty]
  have hU : f univ = U.det := by
    simp only [f, mem_univ, ↓reduceIte]
    rfl
  rw [hsum, hU, add_sub_cancel_left]
  have hterm : ∀ T ∈ univ.erase (∅ : Finset (Fin (r0 + r1))),
      |f Tᶜ| ≤ if T ⊆ secondBlock r0 (r0 + r1) then M0 * w ^ T.card else 0 := by
    intro T _
    split_ifs with hT
    · exact perturbation_term_bound hr1 hκ hlo hhi hm hxinj hx1 hxb hd T hT
    · obtain ⟨j, hjT, hjb⟩ := not_subset.1 hT
      have hj : (j : ℕ) < r0 := by
        by_contra h
        exact hjb (mem_filter.2 ⟨mem_univ _, by omega⟩)
      have h0 : f Tᶜ = 0 := by
        refine det_eq_zero_of_column_eq_zero j fun i => ?_
        simp [U, P, perturbationMat, hjT, hj]
      rw [h0, abs_zero]
  have hw0 : 0 ≤ w := by
    have hδ : 0 ≤ δ := (hd ⟨r0, by omega⟩).1.trans (hd ⟨r0, by omega⟩).2
    have : (0 : ℝ) ≤ vhi := by linarith
    positivity
  calc |∑ T ∈ univ.erase ∅, f Tᶜ| ≤ ∑ T ∈ univ.erase ∅, |f Tᶜ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ univ.erase ∅, if T ⊆ secondBlock r0 (r0 + r1) then M0 * w ^ T.card else 0 :=
        sum_le_sum hterm
    _ = ∑ T ∈ (secondBlock r0 (r0 + r1)).powerset.erase ∅, M0 * w ^ T.card := by
        rw [← sum_filter]
        congr 1
        ext T
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_powerset]
    _ = M0 * ((1 + w) ^ r1 - 1) := by
        rw [← mul_sum, sum_erase_eq_sub (empty_mem_powerset _), card_empty, pow_zero]
        congr 2
        have h := sum_pow_mul_eq_add_pow w 1 (secondBlock r0 (r0 + r1))
        simp only [one_pow, mul_one, card_secondBlock] at h
        rw [h, add_comm]

/-- The upper bound (2) for the main term, through `w_i = 1 / v_i` and the reflected exponent
set `F = (κ + r₀ - 1) - E₀`, in the form
`|D| ∏ v_i ^ (N - 1) ≤ ∏ v_i ^ (κ + r₀ - 1) · σ₀ v_lo ^ (-r₁ (κ - r₁)) V(v)`. -/
theorem abs_det_mainTerm_upper {r0 r1 κ : ℕ} (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hκ : r1 ≤ κ)
    {x : Fin (r0 + r1) → ℝ} {vlo vhi : ℝ} (hlo : 0 < vlo) (hxinj : Function.Injective x)
    (hxb : ∀ i, vlo ≤ x i ∧ x i ≤ vhi) :
    |(genVandermonde x (mainExponent κ r0)).det| * ∏ i, x i ^ (r0 + r1 - 1) ≤
      (∏ i, x i ^ (κ + r0 - 1)) *
          (sigma (mainExponentSet κ r0 r1) * vlo⁻¹ ^ (r1 * (κ - r1)) * vandermondeProd x) := by
  have hx0 : ∀ i, 0 < x i := fun i => hlo.trans_le (hxb i).1
  have hhi : 0 < vhi := hlo.trans_le ((hxb ⟨0, by omega⟩).1.trans (hxb ⟨0, by omega⟩).2)
  set c := κ + r0 - 1
  set wv : Fin (r0 + r1) → ℝ := fun i => (x i)⁻¹
  set f : Fin (r0 + r1) → ℕ := fun j => c - mainExponent κ r0 j
  have hle := mainExponent_le hr0 hκ
  have hmat : genVandermonde x (mainExponent κ r0) = of fun i j => x i ^ c *
      genVandermonde wv f i j := by
    ext i j
    simp only [genVandermonde, of_apply, wv, f, inv_pow]
    have h : mainExponent κ r0 j ≤ c := hle j
    have hxi := (hx0 i).ne'
    rw [show x i ^ c = x i ^ (c - mainExponent κ r0 j) * x i ^ mainExponent κ r0 j by
      rw [← pow_add, Nat.sub_add_cancel h]]
    field_simp
  have hdet : (genVandermonde x (mainExponent κ r0)).det = (∏ i, x i ^ c) *
      (genVandermonde wv f).det := by
    rw [hmat, det_mul_column]
  have hfinj : Function.Injective f := fun a b h => by
    have h1 := hle a
    have h2 := hle b
    simp only [f] at h
    exact mainExponent_injective hκ (by omega)
  have hsch := (gen_vandermonde_bounds (r0 + r1) wv f vhi⁻¹ vlo⁻¹ (inv_pos.2 hhi)
    (inv_injective.comp hxinj) hfinj
    fun i => ⟨inv_anti₀ (hx0 i) (hxb i).2, inv_anti₀ hlo (hxb i).1⟩).2
  have himg : univ.image f = (mainExponentSet κ r0 r1).image (c - ·) := by
    rw [mainExponentSet, image_image]
    rfl
  have hle' : ∀ e ∈ mainExponentSet κ r0 r1, e ≤ c := by
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    exact hle j
  rw [himg, sigma_image_sub hle', muSize_reflect hr0 hr1 hκ] at hsch
  have hvi := vandermondeProd_inv x hx0
  have hP0 : 0 ≤ ∏ i, x i ^ c := prod_nonneg fun i _ => pow_nonneg (hx0 i).le _
  have hQ0 : 0 ≤ ∏ i, x i ^ (r0 + r1 - 1) := prod_nonneg fun i _ => pow_nonneg (hx0 i).le _
  rw [hdet, abs_mul, abs_of_nonneg hP0, ← hvi]
  calc (∏ i, x i ^ c) * |(genVandermonde wv f).det| * ∏ i, x i ^ (r0 + r1 - 1)
      ≤ (∏ i, x i ^ c) *
          (sigma (mainExponentSet κ r0 r1) * vlo⁻¹ ^ (r1 * (κ - r1)) * vandermondeProd wv) *
          ∏ i, x i ^ (r0 + r1 - 1) := by gcongr
    _ = _ := by ring

/-- `V(x) > 0` for nodes at mutual distance `≥ 1`. -/
theorem vandermondeProd_pos {n : ℕ} {x : Fin n → ℝ} (hx1 : ∀ i j, i ≠ j → 1 ≤ |x j - x i|) :
    0 < vandermondeProd x :=
  prod_pos fun i _ => prod_pos fun j hj =>
    lt_of_lt_of_le one_pos (hx1 i j (ne_of_lt (mem_filter.1 hj).2))

/-- Integer nodes at mutual distance at least `1`. -/
theorem one_le_abs_sub_of_injective {n : ℕ} {v : Fin n → ℕ} (hv : Function.Injective v)
    (i j : Fin n) (hij : i ≠ j) : 1 ≤ |((v j : ℕ) : ℝ) - (v i : ℝ)| := by
  have h0 : (v j : ℤ) - v i ≠ 0 := sub_ne_zero.2 fun h => hij (hv (by exact_mod_cast h.symm))
  have h1 : (1 : ℤ) ≤ |(v j : ℤ) - v i| := Int.one_le_abs h0
  have h2 : ((|(v j : ℤ) - v i| : ℤ) : ℝ) = |((v j : ℕ) : ℝ) - (v i : ℝ)| := by
    push_cast
    rfl
  rw [← h2]
  exact_mod_cast h1

/-- **Theorem 3.3**. Under (NV), `Δ ≠ 0` and
`sf(N - 1) v_lo ^ (r₁ (κ + r₀)) < 2 V(v) m ^ r₁ Π`. -/
theorem interpolation_det_bound {r0 r1 κ m δ vlo vhi : ℕ} (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1)
    (hκ : r1 ≤ κ) (v a d : Fin (r0 + r1) → ℕ) (hlo : 0 < vlo) (hv : StrictMono v)
    (hvb : ∀ i, vlo ≤ v i ∧ v i ≤ vhi) (hm : 1 ≤ m) (hd : ∀ i, d i ≤ δ)
    (had : ∀ i, a i * v i ^ κ + d i = m)
    (hNV : (1 + ((vhi : ℝ) / vlo) ^ (r0 * (κ - r1))) * r1 * ((r0 + r1 : ℕ) : ℝ) *
      ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) * δ * (vhi : ℝ) ^ (r0 + r1 - 1) < m) :
    (interpMat r0 r1 (fun i => (v i : ℤ)) (fun i => (a i : ℤ))).det ≠ 0 ∧
      (superfactorial (r0 + r1 - 1) : ℝ) * (vlo : ℝ) ^ (r1 * (κ + r0)) <
        2 * vandermondeProd (fun i => (v i : ℝ)) * (m : ℝ) ^ r1 * piProd κ r0 r1 := by
  set x : Fin (r0 + r1) → ℝ := fun i => (v i : ℝ) with hxdef
  set U := genVandermonde x (mainExponent κ r0)
  set P := perturbationMat r0 κ (m : ℝ) (fun i => (d i : ℝ)) x
  set Δ := (interpMat r0 r1 (fun i => (v i : ℤ)) (fun i => (a i : ℤ))).det
  have hlo' : (0 : ℝ) < vlo := by exact_mod_cast hlo
  have hxb : ∀ i, (vlo : ℝ) ≤ x i ∧ x i ≤ vhi := fun i =>
    ⟨show (vlo : ℝ) ≤ (v i : ℝ) by exact_mod_cast (hvb i).1,
      show (v i : ℝ) ≤ vhi by exact_mod_cast (hvb i).2⟩
  have hx0 : ∀ i, 0 < x i := fun i => hlo'.trans_le (hxb i).1
  have hxinj : Function.Injective x := fun i j h => hv.injective (by
    have h' : (v i : ℝ) = v j := h
    exact_mod_cast h')
  have hx1 : ∀ i j, i ≠ j → 1 ≤ |x j - x i| := one_le_abs_sub_of_injective hv.injective
  have hhi1 : (1 : ℝ) ≤ vhi := by
    have := (hvb ⟨0, by omega⟩)
    exact_mod_cast (show 1 ≤ vhi by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hdR : ∀ i, 0 ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ δ := fun i =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast hd i⟩
  set τ := ((vhi : ℝ) / vlo) ^ (r0 * (κ - r1)) with hτdef
  set σ0 := sigma (mainExponentSet κ r0 r1)
  set V := vandermondeProd x
  set L := σ0 * (vlo : ℝ) ^ muSize (mainExponentSet κ r0 r1) * V with hLdef
  set w := ((r0 + r1 : ℕ) : ℝ) * ((δ : ℝ) / m) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
    (vhi : ℝ) ^ (r0 + r1 - 1) with hwdef
  set z := (r1 : ℝ) * w with hzdef
  have hpert := perturbation_bound hr1 hκ hlo' hhi1 hm' hxinj hx1 hxb hdR
  have hlow : L ≤ |U.det| :=
      (gen_vandermonde_bounds (r0 + r1) x (mainExponent κ r0) vlo vhi hlo' hxinj
          (mainExponent_injective hκ)
    hxb).1
  have hτ0 : 0 < τ := pow_pos (div_pos (by linarith) hlo') _
  have hV : 0 < V := vandermondeProd_pos hx1
  have hL : 0 < L := mul_pos (mul_pos (sigma_mainExponentSet_pos) (pow_pos hlo' _)) hV
  have hw0 : 0 ≤ w := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hexp : (1 + w) ^ r1 ≤ exp z := by
    calc (1 + w) ^ r1 ≤ (exp w) ^ r1 :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp w]) r1
      _ = exp z := (exp_natCast_mul r1 w).symm
  have hz : (1 + τ) * z < 1 := by
    have : (1 + τ) * z = (1 + τ) * r1 * ((r0 + r1 : ℕ) : ℝ) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
        δ * (vhi : ℝ) ^ (r0 + r1 - 1) / m := by
      rw [hzdef, hwdef]
      field_simp
    rw [this, div_lt_one hm']
    exact hNV
  have hρ : τ * (exp z - 1) < 1 := by
    have h1 : 1 - z ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
    have h2 : τ < (1 + τ) * exp (-z) := by nlinarith
    have h3 : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos z, exp_pos (-z)]
  have hρ0 : 0 ≤ τ * (exp z - 1) := mul_nonneg hτ0.le (by linarith [add_one_le_exp z])
  have hdiff : |(U + P).det - U.det| ≤ τ * (exp z - 1) * |U.det| := by
    refine hpert.trans ?_
    calc τ * σ0 * (vlo : ℝ) ^ muSize (mainExponentSet κ r0 r1) * V * ((1 + w) ^ r1 - 1)
        = τ * L * ((1 + w) ^ r1 - 1) := by ring
      _ ≤ τ * L * (exp z - 1) := by gcongr
      _ = τ * (exp z - 1) * L := by ring
      _ ≤ τ * (exp z - 1) * |U.det| := mul_le_mul_of_nonneg_left hlow hρ0
  have hUpos : 0 < |U.det| := hL.trans_le hlow
  have hAlow : 0 < |(U + P).det| := by
    have := abs_sub_abs_le_abs_sub U.det (U + P).det
    rw [abs_sub_comm] at this
    nlinarith
  have hAup : |(U + P).det| < 2 * |U.det| := by
    have := abs_sub_abs_le_abs_sub (U + P).det U.det
    nlinarith
  have hrel := scaled_det_interpMat_eq (κ := κ) hm v a d had
  have hPx : 0 < ∏ i, x i ^ κ := prod_pos fun i _ => pow_pos (hx0 i) _
  have hΔ : Δ ≠ 0 := by
    intro h0
    have : (m : ℝ) ^ r1 * (U + P).det = 0 := by
      rw [← hrel]
      simp [Δ, h0]
    rcases mul_eq_zero.1 this with h | h
    · exact (pow_pos hm' r1).ne' h
    · rw [h, abs_zero] at hAlow
      exact lt_irrefl 0 hAlow
  refine ⟨hΔ, ?_⟩
  -- the inequality (R)
  set G : ℝ := ((superfactorial (r0 - 1) * superfactorial (r1 - 1) : ℕ) : ℝ) with hGdef
  have hG0 : 0 < G := by
    rw [hGdef]
    exact_mod_cast Nat.mul_pos (superfactorial_pos _) (superfactorial_pos _)
  have hGΔ : G ≤ |(Δ : ℝ)| := by
    have h := superfactorial_mul_le_abs_det_interpMat hr0 hr1 _ _ hΔ
    rw [hGdef, ← Int.cast_abs]
    exact_mod_cast h
  have hup := abs_det_mainTerm_upper hr0 hr1 hκ hlo' hxinj hxb
  set Q1 := ∏ i, x i ^ (r0 + r1 - 1)
  set R := ∏ i, x i ^ (κ - r1)
  set Rr := ∏ i, x i ^ r1
  set K := σ0 * (vlo : ℝ)⁻¹ ^ (r1 * (κ - r1)) * V
  have hQ1 : 0 < Q1 := prod_pos fun i _ => pow_pos (hx0 i) _
  have hR : 0 < R := prod_pos fun i _ => pow_pos (hx0 i) _
  have hQc : ∏ i, x i ^ (κ + r0 - 1) = R * Q1 := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    omega
  have hPxR : ∏ i, x i ^ κ = R * Rr := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    omega
  have hRr : (vlo : ℝ) ^ ((r0 + r1) * r1) ≤ Rr := by
    calc (vlo : ℝ) ^ ((r0 + r1) * r1) = ∏ _i : Fin (r0 + r1), (vlo : ℝ) ^ r1 := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ Rr := prod_le_prod₀ (fun _ _ => by positivity)
          fun i _ => pow_le_pow_left₀ hlo'.le (hxb i).1 r1
  have hUK : |U.det| ≤ R * K := by
    rw [hQc] at hup
    have : |U.det| * Q1 ≤ (R * K) * Q1 := by linarith [hup]
    exact le_of_mul_le_mul_right this hQ1
  have hrelabs : (∏ i, x i ^ κ) * |(Δ : ℝ)| = (m : ℝ) ^ r1 * |(U + P).det| := by
    have h := congrArg abs hrel
    rwa [abs_mul, abs_mul, abs_of_pos hPx, abs_of_pos (pow_pos hm' r1)] at h
  have hmr : 0 < (m : ℝ) ^ r1 := pow_pos hm' r1
  have step1 : R * Rr * G < R * (2 * (m : ℝ) ^ r1 * K) := by
    calc R * Rr * G = (∏ i, x i ^ κ) * G := by rw [hPxR]
      _ ≤ (∏ i, x i ^ κ) * |(Δ : ℝ)| := mul_le_mul_of_nonneg_left hGΔ hPx.le
      _ = (m : ℝ) ^ r1 * |(U + P).det| := hrelabs
      _ < (m : ℝ) ^ r1 * (2 * |U.det|) := mul_lt_mul_of_pos_left hAup hmr
      _ ≤ (m : ℝ) ^ r1 * (2 * (R * K)) := by gcongr
      _ = R * (2 * (m : ℝ) ^ r1 * K) := by ring
  have step2 : Rr * G < 2 * (m : ℝ) ^ r1 * K := by
    rw [mul_assoc] at step1
    exact lt_of_mul_lt_mul_left step1 hR.le
  have step3 : (vlo : ℝ) ^ ((r0 + r1) * r1) * G < 2 * (m : ℝ) ^ r1 * K :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hRr hG0.le) step2
  have hexp' : (vlo : ℝ) ^ (r1 * (κ + r0)) =
      (vlo : ℝ) ^ (r1 * (κ - r1)) * (vlo : ℝ) ^ ((r0 + r1) * r1) := by
    rw [← pow_add]
    congr 1
    obtain ⟨t, rfl⟩ : ∃ t, κ = r1 + t := ⟨κ - r1, by omega⟩
    rw [show r1 + t - r1 = t by omega]
    ring
  have hvv : (vlo : ℝ) ^ (r1 * (κ - r1)) * (vlo : ℝ)⁻¹ ^ (r1 * (κ - r1)) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hlo'.ne', one_pow]
  have step4 : (vlo : ℝ) ^ (r1 * (κ + r0)) * G < 2 * (m : ℝ) ^ r1 * σ0 * V := by
    rw [hexp', mul_assoc]
    calc (vlo : ℝ) ^ (r1 * (κ - r1)) * ((vlo : ℝ) ^ ((r0 + r1) * r1) * G)
        < (vlo : ℝ) ^ (r1 * (κ - r1)) * (2 * (m : ℝ) ^ r1 * K) :=
          mul_lt_mul_of_pos_left step3 (pow_pos hlo' _)
      _ = 2 * (m : ℝ) ^ r1 * σ0 * V * ((vlo : ℝ) ^ (r1 * (κ - r1)) *
            (vlo : ℝ)⁻¹ ^ (r1 * (κ - r1))) := by ring
      _ = 2 * (m : ℝ) ^ r1 * σ0 * V := by rw [hvv, mul_one]
  have hsig := sigma_mainExponentSet (r0 := r0) hκ
  have hsf : (0 : ℝ) < superfactorial (r0 + r1 - 1) := by exact_mod_cast superfactorial_pos _
  have step5 : (superfactorial (r0 + r1 - 1) : ℝ) * (vlo : ℝ) ^ (r1 * (κ + r0)) * G <
      2 * V * (m : ℝ) ^ r1 * piProd κ r0 r1 * G := by
    calc (superfactorial (r0 + r1 - 1) : ℝ) * (vlo : ℝ) ^ (r1 * (κ + r0)) * G
        = (superfactorial (r0 + r1 - 1) : ℝ) * ((vlo : ℝ) ^ (r1 * (κ + r0)) * G) := by ring
      _ < (superfactorial (r0 + r1 - 1) : ℝ) * (2 * (m : ℝ) ^ r1 * σ0 * V) :=
          mul_lt_mul_of_pos_left step4 hsf
      _ = 2 * V * (m : ℝ) ^ r1 * (σ0 * superfactorial (r0 + r1 - 1)) := by ring
      _ = 2 * V * (m : ℝ) ^ r1 * piProd κ r0 r1 * G := by
          rw [hsig, hGdef]
          push_cast
          ring
  exact lt_of_mul_lt_mul_right step5 hG0.le

end LargePrimeGaps
