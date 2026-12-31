/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.FlagIntegral
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import LeanPool.LiebPermanentalDominance.Lieb.Rep.Bialternant
import Mathlib.Analysis.Matrix.PosDef

/-!
# The sharp squarefree fraction

For `p ⊢ n` and a PSD matrix `A`, `f^p I_p(A) ≤ s_p(α) ∏_i λ_i! / λ_i^{λ_i}`, where `α` is the
spectrum of `A`.

## Proof

Fix `W : M_{d × N}(ℂ)` and heights `r_0 ≤ ⋯ ≤ r_{m-1} ≤ d`. Write `wt(h, S) = |det W_{[h], S}|²`,
`Z(h, C) = ∑_{S ⊆ C} wt(h, S)` (Cauchy–Binet: a Gram determinant) and let `D(r, C)` be the sum
over ordered partitions `(S_0, …, S_{m-1})` of `C` of `∏_j wt(r_j, S_j)`. When `∑ r_j = |C|`,
`D(r, C) ≤ K(r) ∏_j Z(r_j, C)` with `K(r) = ((m-1)/m)^{(m-1) r_0} K(r_1, …)`.

* Tilting column `i` by `exp(t_i / 2)` multiplies `D` by `exp(t(C))`. The potential
  `Ψ(t) = ∏_j Z_j(t) / exp(t(C))` is bounded below by `D`, and a coordinate step at a column with
  total leverage `∑_j l_{ji} < 1 - ε` lowers it by the factor `(1 - ε) e^ε < 1`. So some tilt has
  `Ψ(t) ≤ Ψ(0)` and all total leverages at least `1 - ε`.
* With leverage `l_{ji} = 1 - Z_j(C ∖ i) / Z_j(C)`, the matrix determinant lemma and the
  variational formula `b^* G^{-1} b = max_x (2 Re x^* b - x^* G x)` give
  `Z_j(C ∖ T) / Z_j(C) ≤ ∏_{i ∈ T} (1 - l_{ji})` and the nesting `l_{0i} ≤ l_{ji}`.
* Peeling off `S_0 = T`, induction, AM–GM and `ε → 0` give the recursion for `K`.

The product `K` telescopes to `∏_i λ_i! / λ_i^{λ_i}`, and the flag integral of
`Lieb.PermCap.FlagIntegral` integrates the one-flag bound to the sharp
squarefree fraction inequality.
-/

public section

namespace Lieb

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace SquarefreeFraction

variable {n d N : ℕ}

/-- The weight `|det W_{[h], S}|²` of a column set `S` of size `h`, and `0` otherwise. -/
noncomputable def wt (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (S : Finset (Fin N)) : ℝ :=
  if hh : h ≤ d ∧ S.card = h then
    ‖(W.submatrix (Fin.castLE hh.1) (fun k => S.orderEmbOfFin hh.2 k)).det‖ ^ 2
  else 0

/-- The total weight `∑_{S ⊆ C} wt(h, S)`, a Gram determinant by Cauchy–Binet. -/
noncomputable def Z (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (C : Finset (Fin N)) : ℝ :=
  ∑ S ∈ C.powerset, wt W h S

/-- The weighted sum over ordered partitions `(S_0, …, S_{m-1})` of `C`. -/
noncomputable def D (W : Matrix (Fin d) (Fin N) ℂ) :
    (m : ℕ) → (Fin m → ℕ) → Finset (Fin N) → ℝ
  | 0, _, C => if C = ∅ then 1 else 0
  | m + 1, r, C => ∑ T ∈ C.powerset, wt W (r 0) T * D W m (fun j => r j.succ) (C \ T)

/-- Scale column `i` by `exp(t_i / 2)`. -/
noncomputable def tilt (t : Fin N → ℝ) (W : Matrix (Fin d) (Fin N) ℂ) :
    Matrix (Fin d) (Fin N) ℂ :=
  Matrix.of fun a i => W a i * (Real.exp (t i / 2) : ℂ)

/-- The recursive constant `K(r) = ((m-1)/m)^{(m-1) r_0} K(r_1, …, r_{m-1})`. -/
noncomputable def K : (m : ℕ) → (Fin m → ℕ) → ℝ
  | 0, _ => 1
  | m + 1, r => ((m : ℝ) / (m + 1)) ^ (m * r 0) * K m (fun j => r j.succ)

/-! ### Weights and tilting -/

theorem wt_nonneg (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (S : Finset (Fin N)) :
    0 ≤ wt W h S := by
  unfold wt
  split_ifs <;> positivity

theorem wt_eq_zero_of_card_ne (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} {S : Finset (Fin N)}
    (hS : S.card ≠ h) : wt W h S = 0 := by
  unfold wt
  split_ifs with hh
  · exact absurd hh.2 hS
  · rfl

theorem Z_nonneg (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (C : Finset (Fin N)) : 0 ≤ Z W h C :=
  sum_nonneg fun _ _ => wt_nonneg _ _ _

theorem Z_mono (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) {C C' : Finset (Fin N)} (hC : C' ⊆ C) :
    Z W h C' ≤ Z W h C :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.2 hC) fun _ _ _ => wt_nonneg _ _ _

theorem Z_eq_erase_add (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (C : Finset (Fin N)) (i : Fin N) :
    Z W h C = Z W h (C.erase i) + ∑ S ∈ C.powerset with i ∈ S, wt W h S := by
  rw [Z, ← sum_filter_not_add_sum_filter C.powerset (fun S => i ∈ S), Z]
  congr 2
  ext S
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact mem_erase.2 ⟨fun hxi => h2 (hxi ▸ hx), h1 hx⟩
  · intro h1
    exact ⟨fun x hx => (mem_erase.1 (h1 hx)).2, fun hi => (mem_erase.1 (h1 hi)).1 rfl⟩

theorem sum_orderEmbOfFin {h : ℕ} (S : Finset (Fin N)) (hS : S.card = h) (f : Fin N → ℝ) :
    ∑ k : Fin h, f (S.orderEmbOfFin hS k) = ∑ i ∈ S, f i := by
  conv_rhs => rw [← map_orderEmbOfFin_univ S hS, sum_map]
  rfl

theorem wt_tilt (t : Fin N → ℝ) (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (S : Finset (Fin N)) :
    wt (tilt t W) h S = wt W h S * Real.exp (∑ i ∈ S, t i) := by
  unfold wt
  split_ifs with hh
  · set e := fun k => S.orderEmbOfFin hh.2 k
    have hM : (tilt t W).submatrix (Fin.castLE hh.1) e =
        Matrix.of fun a k => (Real.exp (t (e k) / 2) : ℂ) *
          (W.submatrix (Fin.castLE hh.1) e) a k := by
      ext a k
      simp [tilt, mul_comm]
    rw [hM, det_mul_row, norm_mul, mul_pow, norm_prod, mul_comm]
    congr 1
    simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_sum, ← Real.exp_natCast_mul, ← sum_orderEmbOfFin S hh.2, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · simp

theorem Z_tilt (t : Fin N → ℝ) (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (C : Finset (Fin N)) :
    Z (tilt t W) h C = ∑ S ∈ C.powerset, wt W h S * Real.exp (∑ i ∈ S, t i) := by
  simp [Z, wt_tilt]

theorem tilt_add (t s : Fin N → ℝ) (W : Matrix (Fin d) (Fin N) ℂ) :
    tilt (t + s) W = tilt s (tilt t W) := by
  ext a i
  simp only [tilt, of_apply, Pi.add_apply, add_div, Real.exp_add, Complex.ofReal_mul]
  ring

theorem tilt_zero (W : Matrix (Fin d) (Fin N) ℂ) : tilt 0 W = W := by
  ext a i
  simp [tilt]

theorem Z_tilt_single (W : Matrix (Fin d) (Fin N) ℂ) (h : ℕ) (C : Finset (Fin N)) (i : Fin N)
    (δ : ℝ) :
    Z (tilt (Pi.single i δ) W) h C =
      Z W h (C.erase i) + Real.exp δ * (Z W h C - Z W h (C.erase i)) := by
  have hZ := Z_eq_erase_add W h C i
  rw [show Z W h C - Z W h (C.erase i) = ∑ S ∈ C.powerset with i ∈ S, wt W h S by linarith,
    Z_tilt, Finset.mul_sum]
  simp_rw [sum_pi_single']
  rw [← sum_filter_not_add_sum_filter C.powerset (fun S => i ∈ S)]
  have hfil : C.powerset.filter (fun S => i ∉ S) = (C.erase i).powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      exact mem_erase.2 ⟨fun hxi => h2 (hxi ▸ hx), h1 hx⟩
    · intro h1
      exact ⟨fun x hx => (mem_erase.1 (h1 hx)).2, fun hi => (mem_erase.1 (h1 hi)).1 rfl⟩
  congr 1
  · rw [Z, ← hfil]
    refine sum_congr rfl fun S hS => ?_
    simp only [mem_filter] at hS
    simp [hS.2]
  · refine sum_congr rfl fun S hS => ?_
    simp only [mem_filter] at hS
    simp [hS.2, mul_comm]

/-! ### The partition sum -/

theorem D_nonneg (W : Matrix (Fin d) (Fin N) ℂ) :
    ∀ (m : ℕ) (r : Fin m → ℕ) (C : Finset (Fin N)), 0 ≤ D W m r C
  | 0, _, C => by
    simp only [D]
    split_ifs <;> norm_num
  | m + 1, r, C => sum_nonneg fun _ _ => mul_nonneg (wt_nonneg _ _ _) (D_nonneg W m _ _)

theorem D_tilt (t : Fin N → ℝ) (W : Matrix (Fin d) (Fin N) ℂ) :
    ∀ (m : ℕ) (r : Fin m → ℕ) (C : Finset (Fin N)),
      D (tilt t W) m r C = Real.exp (∑ i ∈ C, t i) * D W m r C
  | 0, _, C => by
    simp only [D]
    split_ifs with hC
    · simp [hC]
    · simp
  | m + 1, r, C => by
    simp only [D, wt_tilt, D_tilt t W m, Finset.mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [← sum_sdiff (mem_powerset.1 hT), Real.exp_add]
    ring

theorem D_le_prod_Z (W : Matrix (Fin d) (Fin N) ℂ) :
    ∀ (m : ℕ) (r : Fin m → ℕ) (C : Finset (Fin N)), D W m r C ≤ ∏ j, Z W (r j) C
  | 0, _, C => by
    simp only [D, univ_eq_empty, prod_empty]
    split_ifs <;> norm_num
  | m + 1, r, C => by
    simp only [D]
    calc ∑ T ∈ C.powerset, wt W (r 0) T * D W m (fun j => r j.succ) (C \ T)
        ≤ ∑ T ∈ C.powerset, wt W (r 0) T * ∏ j : Fin m, Z W (r j.succ) C := by
          refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _ _)
          exact (D_le_prod_Z W m _ _).trans (prod_le_prod₀ (fun _ _ => Z_nonneg _ _ _)
            fun _ _ => Z_mono _ _ sdiff_subset)
      _ = ∏ j, Z W (r j) C := by rw [← sum_mul, Fin.prod_univ_succ, Z]

/-! ### Gram matrices and leverage -/

/-- The Gram matrix of the first `h` rows of the columns of `W` in `C`. -/
noncomputable def G (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) (C : Finset (Fin N)) :
    Matrix (Fin h) (Fin h) ℂ :=
  (colGramSum W C).submatrix (Fin.castLE hh) (Fin.castLE hh)

/-- Column `i` of the first `h` rows of `W`. -/
def col (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) (i : Fin N) : Fin h → ℂ :=
  fun a => W (Fin.castLE hh a) i

theorem det_G (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) (C : Finset (Fin N)) :
    (G W hh C).det = ((Z W h C : ℝ) : ℂ) := by
  rw [G, det_submatrix_colGramSum_eq_sum]
  have h1 : Z W h C = ∑ S : {s : Finset (Fin N) // s.card = h},
      if S.val ⊆ C then wt W h S.val else 0 := by
    rw [← Finset.sum_subtype (univ.filter fun s : Finset (Fin N) => s.card = h)
      (fun s => by simp) (fun s => if s ⊆ C then wt W h s else 0), sum_filter, Z]
    rw [← sum_filter_add_sum_filter_not univ (fun s : Finset (Fin N) => s ⊆ C)]
    have h2 : univ.filter (fun s : Finset (Fin N) => s ⊆ C) = C.powerset := by
      ext s
      simp
    rw [h2]
    have h3 : ∑ s ∈ univ.filter (fun s : Finset (Fin N) => ¬ s ⊆ C),
        (if s.card = h then (if s ⊆ C then wt W h s else 0) else 0) = 0 :=
      sum_eq_zero fun s hs => by
        simp only [mem_filter] at hs
        simp [hs.2]
    rw [h3, add_zero]
    refine sum_congr rfl fun s hs => ?_
    have hsC := mem_powerset.1 hs
    by_cases hc : s.card = h
    · simp [hc, hsC]
    · simp [hc, wt_eq_zero_of_card_ne W hc]
  rw [h1, Complex.ofReal_sum]
  refine Fintype.sum_congr _ _ fun S => ?_
  split_ifs
  · simp [wt, hh, S.property]
  · simp

theorem G_posSemidef (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) (C : Finset (Fin N)) :
    (G W hh C).PosSemidef := by
  refine PosSemidef.submatrix ?_ _
  exact posSemidef_sum _ fun i _ => posSemidef_vecMulVec_self_star _

theorem G_sdiff_add (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d)
    {C C' : Finset (Fin N)} (hC : C' ⊆ C) :
    G W hh C = G W hh C' + G W hh (C \ C') := by
  ext a b
  simp only [G, submatrix_apply, Matrix.add_apply, colGramSum]
  rw [← sum_sdiff hC]
  simp only [Matrix.add_apply]
  ring

theorem G_erase_add (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d)
    {C : Finset (Fin N)} {i : Fin N} (hi : i ∈ C) :
    G W hh C = G W hh (C.erase i) + vecMulVec (col W hh i) (star (col W hh i)) := by
  ext a b
  simp only [G, submatrix_apply, Matrix.add_apply, colGramSum]
  rw [← sum_erase_add _ _ hi]
  simp [Matrix.add_apply, vecMulVec_apply, col]

theorem re_star_dotProduct_comm {n : Type*} [Fintype n] (u v : n → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  exact sum_congr rfl fun _ _ => by ring

/-- The variational bound `2 Re x^* b - x^* X x ≤ y^* b` for `X ≽ 0` and `X y = b`. -/
theorem variational {n : Type*} [Fintype n] {X : Matrix n n ℂ} (hX : X.PosSemidef)
    {y b : n → ℂ} (hy : X *ᵥ y = b) (x : n → ℂ) :
    2 * (star x ⬝ᵥ b).re - (star x ⬝ᵥ X *ᵥ x).re ≤ (star y ⬝ᵥ b).re := by
  have h0 := (Complex.nonneg_iff.1 (hX.dotProduct_mulVec_nonneg (x - y))).1
  have hb : star b = star y ᵥ* X := by rw [← hy, star_mulVec, hX.1.eq]
  have hyx : star y ⬝ᵥ X *ᵥ x = star b ⬝ᵥ x := by rw [hb, dotProduct_mulVec]
  have key : star (x - y) ⬝ᵥ X *ᵥ (x - y) =
      star x ⬝ᵥ X *ᵥ x - star x ⬝ᵥ b - star b ⬝ᵥ x + star y ⬝ᵥ b := by
    rw [mulVec_sub, hy, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hyx]
    ring
  rw [key] at h0
  simp only [Complex.add_re, Complex.sub_re] at h0
  rw [re_star_dotProduct_comm b x] at h0
  linarith

/-- The matrix determinant lemma `det(X - b b^*) = det X (1 - b^* y)` for `X y = b`. -/
theorem det_sub_vecMulVec {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : IsUnit X.det) (b : n → ℂ) :
    (X - vecMulVec b (star b)).det = X.det * (1 - star b ⬝ᵥ X⁻¹ *ᵥ b) := by
  have hXb : X *ᵥ (X⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv _ hX, one_mulVec]
  have h0' : ∀ y, X *ᵥ y = b → X * vecMulVec (-y) (star b) = -vecMulVec b (star b) := by
    intro y hy
    ext a c
    rw [Matrix.neg_apply, vecMulVec_apply, ← congrFun hy a]
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.neg_apply, mulVec, dotProduct, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h0 := h0' _ hXb
  have h1 : X - vecMulVec b (star b) = X * (1 + vecMulVec (-(X⁻¹ *ᵥ b)) (star b)) := by
    rw [Matrix.mul_add, Matrix.mul_one, h0, sub_eq_add_neg]
  rw [h1, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg,
    sub_eq_add_neg]

/-- The leverage `Re b^* G^{-1} b` of column `i` in the first `h` rows. -/
noncomputable def lev (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) (C : Finset (Fin N))
    (i : Fin N) : ℝ :=
  (star ((G W hh C)⁻¹ *ᵥ col W hh i) ⬝ᵥ col W hh i).re

theorem Z_erase_eq (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) {C : Finset (Fin N)}
    {i : Fin N} (hi : i ∈ C) (hZ : Z W h C ≠ 0) :
    Z W h (C.erase i) = Z W h C * (1 - lev W hh C i) := by
  have hU : IsUnit (G W hh C).det := by
    rw [det_G]
    exact Ne.isUnit (by exact_mod_cast hZ)
  have h1 := det_sub_vecMulVec hU (col W hh i)
  have hE : G W hh C - vecMulVec (col W hh i) (star (col W hh i)) = G W hh (C.erase i) := by
    rw [G_erase_add W hh hi, add_sub_cancel_right]
  rw [hE, det_G, det_G] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re] at h2
  rw [h2, lev, re_star_dotProduct_comm]

theorem mulVec_lev (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d) {C : Finset (Fin N)}
    (hZ : Z W h C ≠ 0) (i : Fin N) :
    G W hh C *ᵥ ((G W hh C)⁻¹ *ᵥ col W hh i) = col W hh i := by
  have hU : IsUnit (G W hh C).det := by
    rw [det_G]
    exact Ne.isUnit (by exact_mod_cast hZ)
  rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]

/-- Leverage decreases as columns are added: `l_C(i) ≤ l_{C'}(i)` for `C' ⊆ C`. -/
theorem lev_le_of_subset (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d)
    {C C' : Finset (Fin N)} (hC : C' ⊆ C) (hZ : Z W h C ≠ 0) (hZ' : Z W h C' ≠ 0) (i : Fin N) :
    lev W hh C i ≤ lev W hh C' i := by
  set y := (G W hh C)⁻¹ *ᵥ col W hh i
  have hy := mulVec_lev W hh hZ i
  have hv := variational (G_posSemidef W hh C') (mulVec_lev W hh hZ' i) y
  have hq : (star y ⬝ᵥ G W hh C' *ᵥ y).re ≤ (star y ⬝ᵥ G W hh C *ᵥ y).re := by
    rw [G_sdiff_add W hh hC, add_mulVec, dotProduct_add, Complex.add_re]
    have := (Complex.nonneg_iff.1 ((G_posSemidef W hh (C \ C')).dotProduct_mulVec_nonneg y)).1
    linarith
  have hyy : star y ⬝ᵥ G W hh C *ᵥ y = star y ⬝ᵥ col W hh i := by rw [hy]
  rw [hyy] at hq
  unfold lev
  linarith

theorem Z_erase_mul_le (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d)
    {C C' : Finset (Fin N)} (hC : C' ⊆ C) {i : Fin N} (hi : i ∈ C') :
    Z W h (C'.erase i) * Z W h C ≤ Z W h C' * Z W h (C.erase i) := by
  by_cases hZ' : Z W h C' = 0
  · have h0 : Z W h (C'.erase i) = 0 :=
      le_antisymm (hZ' ▸ Z_mono W h (erase_subset i C')) (Z_nonneg _ _ _)
    rw [h0, hZ', zero_mul, zero_mul]
  · have hpos' : 0 < Z W h C' := lt_of_le_of_ne (Z_nonneg _ _ _) (Ne.symm hZ')
    have hpos : 0 < Z W h C := hpos'.trans_le (Z_mono W h hC)
    rw [Z_erase_eq W hh hi hZ', Z_erase_eq W hh (hC hi) hpos.ne']
    have := lev_le_of_subset W hh hC hpos.ne' hZ' i
    nlinarith [mul_pos hpos hpos']

/-- Extend a vector on `Fin h₀` by zero along `e`. -/
def extendVec {h₀ h : ℕ} (e : Fin h₀ → Fin h) (y : Fin h₀ → ℂ) : Fin h → ℂ :=
  fun a => ∑ k, if e k = a then y k else 0

theorem star_extendVec_dotProduct {h₀ h : ℕ} (e : Fin h₀ → Fin h) (y : Fin h₀ → ℂ)
    (v : Fin h → ℂ) : star (extendVec e y) ⬝ᵥ v = star y ⬝ᵥ (v ∘ e) := by
  simp only [dotProduct, Pi.star_apply, extendVec, star_sum, apply_ite star, star_zero,
    Finset.sum_mul, ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp

theorem mulVec_extendVec {h₀ h : ℕ} (e : Fin h₀ → Fin h) (y : Fin h₀ → ℂ)
    (X : Matrix (Fin h) (Fin h) ℂ) : (X *ᵥ extendVec e y) ∘ e = X.submatrix e e *ᵥ y := by
  ext k
  simp only [Function.comp_apply, mulVec, dotProduct, extendVec, Finset.mul_sum, mul_ite,
    mul_zero, submatrix_apply]
  rw [Finset.sum_comm]
  simp

/-- Leverage increases with the number of rows. -/
theorem lev_le_of_le (W : Matrix (Fin d) (Fin N) ℂ) {h₀ h : ℕ} (h0h : h₀ ≤ h) (hh : h ≤ d)
    (C : Finset (Fin N)) (hZ0 : Z W h₀ C ≠ 0) (hZ : Z W h C ≠ 0) (i : Fin N) :
    lev W (h0h.trans hh) C i ≤ lev W hh C i := by
  set e : Fin h₀ → Fin h := Fin.castLE h0h
  set y₀ := (G W (h0h.trans hh) C)⁻¹ *ᵥ col W (h0h.trans hh) i
  have hG : G W (h0h.trans hh) C = (G W hh C).submatrix e e := by
    simp only [G, submatrix_submatrix]
    rfl
  have hb : col W (h0h.trans hh) i = col W hh i ∘ e := rfl
  have hy₀ := mulVec_lev W (h0h.trans hh) hZ0 i
  have hv := variational (G_posSemidef W hh C) (mulVec_lev W hh hZ i) (extendVec e y₀)
  rw [star_extendVec_dotProduct, star_extendVec_dotProduct, mulVec_extendVec, ← hG, hy₀,
    ← hb] at hv
  unfold lev
  linarith

theorem Z_erase_mul_le_of_le (W : Matrix (Fin d) (Fin N) ℂ) {h₀ h : ℕ} (h0h : h₀ ≤ h)
    (hh : h ≤ d) {C : Finset (Fin N)} {i : Fin N} (hi : i ∈ C) :
    Z W h (C.erase i) * Z W h₀ C ≤ Z W h₀ (C.erase i) * Z W h C := by
  by_cases hZ0 : Z W h₀ C = 0
  · rw [hZ0, mul_zero]
    exact mul_nonneg (Z_nonneg _ _ _) (Z_nonneg _ _ _)
  by_cases hZ : Z W h C = 0
  · have h0 : Z W h (C.erase i) = 0 :=
      le_antisymm (hZ ▸ Z_mono W h (erase_subset i C)) (Z_nonneg _ _ _)
    rw [h0, hZ, zero_mul, mul_zero]
  have hp0 : 0 < Z W h₀ C := lt_of_le_of_ne (Z_nonneg _ _ _) (Ne.symm hZ0)
  have hp : 0 < Z W h C := lt_of_le_of_ne (Z_nonneg _ _ _) (Ne.symm hZ)
  rw [Z_erase_eq W hh hi hZ, Z_erase_eq W (h0h.trans hh) hi hZ0]
  have := lev_le_of_le W h0h hh C hZ0 hZ i
  nlinarith [mul_pos hp hp0]

/-- **Hadamard-type bound**: `Z(C ∖ T) / Z(C) ≤ ∏_{i ∈ T} Z(C ∖ i) / Z(C)`. -/
theorem Z_sdiff_div_le (W : Matrix (Fin d) (Fin N) ℂ) {h : ℕ} (hh : h ≤ d)
    {C : Finset (Fin N)} (hZ : 0 < Z W h C) (T : Finset (Fin N)) (hT : T ⊆ C) :
    Z W h (C \ T) / Z W h C ≤ ∏ i ∈ T, (Z W h (C.erase i) / Z W h C) := by
  induction T using Finset.induction_on with
  | empty => simp [hZ.ne']
  | insert i T hiT ih =>
    have hiC : i ∈ C := hT (mem_insert_self i T)
    have ih' := ih ((subset_insert i T).trans hT)
    have hset : C \ insert i T = (C \ T).erase i := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    have hb := Z_erase_mul_le W hh (sdiff_subset (s := C) (t := T))
      (mem_sdiff.2 ⟨hiC, hiT⟩)
    rw [prod_insert hiT, hset]
    have hr : 0 ≤ Z W h (C.erase i) / Z W h C := div_nonneg (Z_nonneg _ _ _) hZ.le
    calc Z W h ((C \ T).erase i) / Z W h C
        ≤ (Z W h (C \ T) / Z W h C) * (Z W h (C.erase i) / Z W h C) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hZ (mul_pos hZ hZ)]
          nlinarith
      _ ≤ (∏ i ∈ T, (Z W h (C.erase i) / Z W h C)) * (Z W h (C.erase i) / Z W h C) :=
          mul_le_mul_of_nonneg_right ih' hr
      _ = _ := mul_comm _ _

/-! ### The conditioning step -/

/-- AM–GM: `∏_{j < m} z_j ≤ ((∑ z_j) / m)^m`. -/
theorem prod_le_avg_pow {m : ℕ} (hm : m ≠ 0) (z : Fin m → ℝ) (hz : ∀ j, 0 ≤ z j) :
    ∏ j, z j ≤ ((∑ j, z j) / m) ^ m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (m : ℝ)⁻¹) z
    (fun _ _ => inv_nonneg.2 hmR.le) (by simp [hmR.ne']) (fun j _ => hz j)
  have h1 : ∏ j, z j = (∏ j, z j ^ ((m : ℝ)⁻¹)) ^ m := by
    rw [← prod_pow]
    exact prod_congr rfl fun j _ => (Real.rpow_inv_natCast_pow (hz j) hm).symm
  rw [h1]
  refine pow_le_pow_left₀ (prod_nonneg fun j _ => Real.rpow_nonneg (hz j) _) ?_ m
  rw [← Finset.mul_sum] at h
  rwa [div_eq_inv_mul]

/-- The per-coordinate bound: with `ρ_{j+1} ≤ ρ_0` and `∑_j ρ_j ≤ m + ε`,
`∏_{j < m} ρ_{j+1} ≤ ((m + ε) / (m + 1))^m`. -/
theorem prod_succ_le {m : ℕ} (ρ : Fin (m + 1) → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hnest : ∀ j : Fin m, ρ j.succ ≤ ρ 0) {ε : ℝ} (hsum : ∑ j, ρ j ≤ m + ε) :
    ∏ j : Fin m, ρ j.succ ≤ ((m + ε) / (m + 1)) ^ m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine (prod_le_avg_pow hm.ne' _ fun j => hρ _).trans ?_
  have hs0 : 0 ≤ ∑ j : Fin m, ρ j.succ := sum_nonneg fun j _ => hρ _
  refine pow_le_pow_left₀ (div_nonneg hs0 hmR.le) ?_ m
  rw [Fin.sum_univ_succ] at hsum
  have hs : ∑ j : Fin m, ρ j.succ ≤ m * ρ 0 := by
    calc ∑ j : Fin m, ρ j.succ ≤ ∑ _j : Fin m, ρ 0 := sum_le_sum fun j _ => hnest j
      _ = m * ρ 0 := by simp
  rw [div_le_div_iff₀ hmR (by linarith)]
  nlinarith

theorem K_nonneg : ∀ (m : ℕ) (r : Fin m → ℕ), 0 ≤ K m r
  | 0, _ => zero_le_one
  | m + 1, r => mul_nonneg (pow_nonneg (by positivity) _) (K_nonneg m _)

/-- **The conditioning bound** at a balanced matrix: conditioning on `S_0 = T`, the other samples
avoid `T` with probability at most `((m + ε)/(m + 1))^{m r_0}`. -/
theorem sum_wt_mul_prod_Z_le (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin (m + 1) → ℕ)
    (hr : Monotone r) (hd : ∀ j, r j ≤ d) (C : Finset (Fin N)) (hZ : ∀ j, 0 < Z W (r j) C)
    {ε : ℝ} (hbal : ∀ i ∈ C, 1 - ε ≤ ∑ j, (1 - Z W (r j) (C.erase i) / Z W (r j) C)) :
    ∑ T ∈ C.powerset, wt W (r 0) T * ∏ j : Fin m, Z W (r j.succ) (C \ T) ≤
      ((m + ε) / (m + 1)) ^ (m * r 0) * ∏ j, Z W (r j) C := by
  set q : ℝ := (m + ε) / (m + 1)
  set ρ : Fin N → Fin (m + 1) → ℝ := fun i j => Z W (r j) (C.erase i) / Z W (r j) C
  have hρ0 : ∀ i j, 0 ≤ ρ i j := fun i j => div_nonneg (Z_nonneg _ _ _) (hZ j).le
  have hcoord : ∀ i ∈ C, ∏ j : Fin m, ρ i j.succ ≤ q ^ m := by
    intro i hi
    refine prod_succ_le (ρ i) (hρ0 i) (fun j => ?_) ?_
    · have := Z_erase_mul_le_of_le W (hr (Fin.zero_le j.succ)) (hd j.succ) hi
      simp only [ρ]
      rw [div_le_div_iff₀ (hZ _) (hZ _)]
      linarith
    · have h := hbal i hi
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h
      push_cast at h
      linarith
  have hT : ∀ T ∈ C.powerset, wt W (r 0) T * ∏ j : Fin m, Z W (r j.succ) (C \ T) ≤
      wt W (r 0) T * (q ^ (m * r 0) * ∏ j : Fin m, Z W (r j.succ) C) := by
    intro T hT
    have hTC := mem_powerset.1 hT
    by_cases hc : T.card = r 0
    · refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _ _)
      calc ∏ j : Fin m, Z W (r j.succ) (C \ T)
          ≤ ∏ j : Fin m, (Z W (r j.succ) C * ∏ i ∈ T, ρ i j.succ) := by
            refine prod_le_prod₀ (fun j _ => Z_nonneg _ _ _) fun j _ => ?_
            have := Z_sdiff_div_le W (hd j.succ) (hZ j.succ) T hTC
            rwa [div_le_iff₀ (hZ j.succ), mul_comm] at this
        _ = (∏ j : Fin m, Z W (r j.succ) C) * ∏ i ∈ T, ∏ j : Fin m, ρ i j.succ := by
            rw [prod_mul_distrib, prod_comm]
        _ ≤ (∏ j : Fin m, Z W (r j.succ) C) * ∏ _i ∈ T, q ^ m := by
            refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => Z_nonneg _ _ _)
            exact prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => hρ0 _ _)
              fun i hi => hcoord i (hTC hi)
        _ = q ^ (m * r 0) * ∏ j : Fin m, Z W (r j.succ) C := by
            rw [prod_const, hc, ← pow_mul, mul_comm]
    · simp [wt_eq_zero_of_card_ne W hc]
  refine (sum_le_sum hT).trans (le_of_eq ?_)
  rw [← sum_mul, Fin.prod_univ_succ, Z]
  ring

/-! ### Balancing by coordinate descent -/

/-- The potential `Ψ(t) = ∏_j Z_j(t) / exp(t(C))`. -/
noncomputable def pot (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin m → ℕ) (C : Finset (Fin N))
    (t : Fin N → ℝ) : ℝ :=
  (∏ j, Z (tilt t W) (r j) C) * Real.exp (-∑ i ∈ C, t i)

theorem D_le_pot (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin m → ℕ) (C : Finset (Fin N))
    (t : Fin N → ℝ) : D W m r C ≤ pot W r C t := by
  have h := D_le_prod_Z (tilt t W) m r C
  rw [D_tilt] at h
  unfold pot
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

theorem Z_tilt_pos (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin m → ℕ) (C : Finset (Fin N))
    (hD : 0 < D W m r C) (t : Fin N → ℝ) (j : Fin m) : 0 < Z (tilt t W) (r j) C := by
  refine lt_of_le_of_ne (Z_nonneg _ _ _) fun h0 => ?_
  have h := D_le_pot W r C t
  unfold pot at h
  rw [prod_eq_zero (mem_univ j) h0.symm, zero_mul] at h
  linarith

/-- One coordinate step lowers the potential by the factor `(1 - ε) e^ε`. -/
theorem pot_step (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin m → ℕ) (C : Finset (Fin N))
    (hD : 0 < D W m r C) (t : Fin N → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {i : Fin N}
    (hi : i ∈ C)
    (hlt : ∑ j, (1 - Z (tilt t W) (r j) (C.erase i) / Z (tilt t W) (r j) C) < 1 - ε) :
    pot W r C (t + Pi.single i (-Real.log (1 - ε))) ≤
      pot W r C t * (Real.exp ε * (1 - ε)) := by
  set δ := -Real.log (1 - ε)
  have h1ε : 0 < 1 - ε := by linarith
  have hEδ : Real.exp δ = (1 - ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1ε]
  have hE1 : 0 ≤ Real.exp δ - 1 := by
    rw [hEδ, sub_nonneg]
    exact (one_le_inv₀ h1ε).2 (by linarith)
  set l : Fin m → ℝ := fun j => 1 - Z (tilt t W) (r j) (C.erase i) / Z (tilt t W) (r j) C
  have hl0 : ∀ j, 0 ≤ l j := fun j => by
    have := Z_mono (tilt t W) (r j) (erase_subset i C)
    have hp := Z_tilt_pos W r C hD t j
    simp only [l]
    rw [sub_nonneg, div_le_one hp]
    exact this
  have hZ' : ∀ j, Z (tilt (t + Pi.single i δ) W) (r j) C =
      Z (tilt t W) (r j) C * (1 + l j * (Real.exp δ - 1)) := by
    intro j
    have hp := Z_tilt_pos W r C hD t j
    rw [tilt_add, Z_tilt_single]
    simp only [l]
    field_simp
    ring
  have hsumt : ∑ k ∈ C, (t + Pi.single i δ : Fin N → ℝ) k = ∑ k ∈ C, t k + δ := by
    simp only [Pi.add_apply]
    rw [sum_add_distrib, sum_pi_single']
    simp [hi]
  unfold pot
  simp_rw [hZ', prod_mul_distrib, hsumt]
  have hprod : ∏ j, (1 + l j * (Real.exp δ - 1)) ≤ Real.exp (∑ j, l j * (Real.exp δ - 1)) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => by nlinarith [hl0 j]) fun j _ => by
      linarith [Real.add_one_le_exp (l j * (Real.exp δ - 1))]
  have hsuml : ∑ j, l j * (Real.exp δ - 1) ≤ ε := by
    rw [← sum_mul]
    calc (∑ j, l j) * (Real.exp δ - 1) ≤ (1 - ε) * (Real.exp δ - 1) :=
          mul_le_mul_of_nonneg_right hlt.le hE1
      _ = ε := by rw [hEδ]; field_simp; ring
  have hP : 0 ≤ ∏ j, Z (tilt t W) (r j) C := prod_nonneg fun j _ => Z_nonneg _ _ _
  have hexp : Real.exp (-(∑ k ∈ C, t k + δ)) = Real.exp (-∑ k ∈ C, t k) * (1 - ε) := by
    rw [neg_add, Real.exp_add]
    simp only [δ, neg_neg, Real.exp_log h1ε]
  rw [hexp]
  calc (∏ j, Z (tilt t W) (r j) C) * (∏ j, (1 + l j * (Real.exp δ - 1))) *
        (Real.exp (-∑ k ∈ C, t k) * (1 - ε))
      ≤ (∏ j, Z (tilt t W) (r j) C) * Real.exp ε * (Real.exp (-∑ k ∈ C, t k) * (1 - ε)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hP) (by positivity)
        exact hprod.trans (Real.exp_le_exp.2 hsuml)
    _ = _ := by ring

/-- **Balancing**: some tilt does not increase the potential and has every total leverage at
least `1 - ε`. -/
theorem exists_balanced (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin m → ℕ)
    (C : Finset (Fin N)) (hD : 0 < D W m r C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ t : Fin N → ℝ, pot W r C t ≤ pot W r C 0 ∧
      ∀ i ∈ C, 1 - ε ≤ ∑ j, (1 - Z (tilt t W) (r j) (C.erase i) / Z (tilt t W) (r j) C) := by
  by_contra hne
  push Not at hne
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp ε * (1 - ε) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ mul_pos (Real.exp_pos _) (by linarith)
  have hκ1 : κ < 1 := by
    have h := Real.add_one_lt_exp (show -ε ≠ 0 by linarith)
    calc κ < Real.exp ε * Real.exp (-ε) :=
      hκ ▸ mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hP0 : 0 < pot W r C 0 := hD.trans_le (D_le_pot W r C 0)
  have hiter : ∀ k : ℕ, ∃ t, pot W r C t ≤ κ ^ k * pot W r C 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      have hle : pot W r C t ≤ pot W r C 0 :=
        ht.trans (mul_le_of_le_one_left hP0.le (pow_le_one₀ hκ0.le hκ1.le))
      obtain ⟨i, hi, hlt⟩ := hne t hle
      have hstep := pot_step W r C hD t hε0 hε1 hi hlt
      rw [← hκ] at hstep
      refine ⟨_, hstep.trans ?_⟩
      calc pot W r C t * κ ≤ κ ^ k * pot W r C 0 * κ := mul_le_mul_of_nonneg_right ht hκ0.le
        _ = κ ^ (k + 1) * pot W r C 0 := by ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hD hP0) hκ1
  obtain ⟨t, ht⟩ := hiter k
  have := D_le_pot W r C t
  rw [lt_div_iff₀ hP0] at hk
  linarith

/-! ### The main induction -/

theorem prod_Z_tilt_le (W : Matrix (Fin d) (Fin N) ℂ) {m : ℕ} (r : Fin m → ℕ)
    (C : Finset (Fin N)) {t : Fin N → ℝ} (ht : pot W r C t ≤ pot W r C 0) :
    ∏ j, Z (tilt t W) (r j) C ≤ Real.exp (∑ i ∈ C, t i) * ∏ j, Z W (r j) C := by
  unfold pot at ht
  rw [tilt_zero] at ht
  simp only [Pi.zero_apply, sum_const_zero, neg_zero, Real.exp_zero, mul_one] at ht
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at ht
  linarith

/-- **The nested-subspace disjoint-sample inequality**: `D(r, C) ≤ K(r) ∏_j Z(r_j, C)` when
`r` is monotone with `∑ r_j = |C|`. -/
theorem D_le_K_mul_prod_Z :
    ∀ (m : ℕ) (r : Fin m → ℕ) (W : Matrix (Fin d) (Fin N) ℂ) (C : Finset (Fin N)),
      Monotone r → (∀ j, r j ≤ d) → ∑ j, r j = C.card → D W m r C ≤ K m r * ∏ j, Z W (r j) C
  | 0, r, W, C, _, _, _ => by
    simp only [D, K, univ_eq_empty, prod_empty, mul_one]
    split_ifs <;> norm_num
  | m + 1, r, W, C, hr, hd, hsum => by
    set r' : Fin m → ℕ := fun j => r j.succ
    have hr' : Monotone r' := fun a b hab => hr (Fin.succ_le_succ_iff.2 hab)
    have hd' : ∀ j, r' j ≤ d := fun j => hd j.succ
    have hA : ∀ W' : Matrix (Fin d) (Fin N) ℂ, D W' (m + 1) r C ≤
        K m r' * ∑ T ∈ C.powerset, wt W' (r 0) T * ∏ j : Fin m, Z W' (r j.succ) (C \ T) := by
      intro W'
      simp only [D, Finset.mul_sum]
      refine sum_le_sum fun T hT => ?_
      by_cases hc : T.card = r 0
      · have hcard : ∑ j, r' j = (C \ T).card := by
          rw [card_sdiff_of_subset (mem_powerset.1 hT), ← hsum, Fin.sum_univ_succ, hc]
          simp [r']
        have ih := D_le_K_mul_prod_Z m r' W' (C \ T) hr' hd' hcard
        calc wt W' (r 0) T * D W' m r' (C \ T)
            ≤ wt W' (r 0) T * (K m r' * ∏ j, Z W' (r' j) (C \ T)) :=
              mul_le_mul_of_nonneg_left ih (wt_nonneg _ _ _)
          _ = _ := by ring
      · simp [wt_eq_zero_of_card_ne W' hc]
    set P := ∏ j, Z W (r j) C
    have hB : ∀ ε : ℝ, 0 < ε → ε < 1 →
        D W (m + 1) r C ≤ K m r' * (((m + ε) / (m + 1)) ^ (m * r 0) * P) := by
      intro ε hε0 hε1
      have hP : 0 ≤ P := prod_nonneg fun j _ => Z_nonneg _ _ _
      rcases (D_nonneg W (m + 1) r C).eq_or_lt with hD0 | hD
      · rw [← hD0]
        exact mul_nonneg (K_nonneg _ _) (mul_nonneg (pow_nonneg (by positivity) _) hP)
      obtain ⟨t, ht, hbal⟩ := exists_balanced W r C hD hε0 hε1
      have hZt : ∀ j, 0 < Z (tilt t W) (r j) C := Z_tilt_pos W r C hD t
      have h1 := hA (tilt t W)
      have h2 := sum_wt_mul_prod_Z_le (tilt t W) r hr hd C hZt hbal
      have h3 := prod_Z_tilt_le W r C ht
      rw [D_tilt] at h1
      have hK := K_nonneg m r'
      have hq : 0 ≤ ((m + ε) / (m + 1)) ^ (m * r 0) := pow_nonneg (by positivity) _
      have h4 : Real.exp (∑ i ∈ C, t i) * D W (m + 1) r C ≤
          Real.exp (∑ i ∈ C, t i) * (K m r' * (((m + ε) / (m + 1)) ^ (m * r 0) * P)) := by
        calc Real.exp (∑ i ∈ C, t i) * D W (m + 1) r C
            ≤ K m r' * (((m + ε) / (m + 1)) ^ (m * r 0) * ∏ j, Z (tilt t W) (r j) C) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 hK)
          _ ≤ K m r' * (((m + ε) / (m + 1)) ^ (m * r 0) *
                (Real.exp (∑ i ∈ C, t i) * P)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hq) hK
          _ = _ := by ring
      exact le_of_mul_le_mul_left h4 (Real.exp_pos _)
    have hlim : Filter.Tendsto (fun ε : ℝ => K m r' * (((m + ε) / (m + 1)) ^ (m * r 0) * P))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (K m r' * (((m + 0) / (m + 1)) ^ (m * r 0) * P))) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact ((continuous_const.mul ((((continuous_const.add continuous_id).div_const _).pow
        _).mul continuous_const)).tendsto 0)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        D W (m + 1) r C ≤ K m r' * (((m + ε) / (m + 1)) ^ (m * r 0) * P) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      exact hB ε hε.1 hε.2
    have := ge_of_tendsto hlim hev
    rw [add_zero] at this
    simp only [K]
    calc D W (m + 1) r C ≤ K m r' * (((m : ℝ) / (m + 1)) ^ (m * r 0) * P) := this
      _ = _ := by ring

/-! ### Ordered partitions -/

/-- The partition sum over tuples covering `C` with total size `|C|`. -/
noncomputable def E (W : Matrix (Fin d) (Fin N) ℂ) (m : ℕ) (r : Fin m → ℕ)
    (C : Finset (Fin N)) : ℝ :=
  ∑ S : Fin m → Finset (Fin N),
    if univ.biUnion S = C ∧ ∑ j, (S j).card = C.card then ∏ j, wt W (r j) (S j) else 0

theorem cover_iff (T U C : Finset (Fin N)) (σ : ℕ) (hU : U.card ≤ σ) :
    (T ∪ U = C ∧ T.card + σ = C.card) ↔ (T ⊆ C ∧ U = C \ T ∧ σ = (C \ T).card) := by
  constructor
  · rintro ⟨hTU, hc⟩
    have hTC : T ⊆ C := hTU ▸ subset_union_left
    have hi := card_union_add_card_inter T U
    rw [hTU] at hi
    have hinter : (T ∩ U).card = 0 := by omega
    have hdisj : Disjoint T U := disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 hinter)
    refine ⟨hTC, ?_, ?_⟩
    · ext x
      simp only [mem_sdiff]
      constructor
      · intro hx
        exact ⟨hTU ▸ mem_union_right T hx, fun hxT => disjoint_left.1 hdisj hxT hx⟩
      · rintro ⟨hxC, hxT⟩
        rw [← hTU] at hxC
        exact (mem_union.1 hxC).resolve_left hxT
    · rw [card_sdiff_of_subset hTC]
      omega
  · rintro ⟨hTC, rfl, rfl⟩
    refine ⟨union_sdiff_of_subset hTC, ?_⟩
    rw [card_sdiff_of_subset hTC]
    have := card_le_card hTC
    omega

theorem biUnion_cons {m : ℕ} (T : Finset (Fin N)) (S : Fin m → Finset (Fin N)) :
    univ.biUnion (Fin.cons T S : Fin (m + 1) → Finset (Fin N)) = T ∪ univ.biUnion S := by
  ext x
  simp [Fin.exists_fin_succ]

theorem D_eq_E (W : Matrix (Fin d) (Fin N) ℂ) :
    ∀ (m : ℕ) (r : Fin m → ℕ) (C : Finset (Fin N)), D W m r C = E W m r C
  | 0, r, C => by
    simp only [D, E, Fintype.sum_unique, univ_eq_empty, biUnion_empty, sum_empty, prod_empty]
    by_cases hC : C = ∅
    · simp [hC]
    · have : ¬ (∅ = C ∧ 0 = C.card) := fun h => hC h.1.symm
      simp [hC, this]
  | m + 1, r, C => by
    have hb : ∀ (T : Finset (Fin N)) (S : Fin m → Finset (Fin N)),
        univ.biUnion ((Fin.consEquiv fun _ => Finset (Fin N)) (T, S)) =
          T ∪ univ.biUnion S := fun T S => biUnion_cons T S
    rw [D, E, ← Equiv.sum_comp (Fin.consEquiv fun _ => Finset (Fin N)), Fintype.sum_prod_type]
    simp only [hb]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.prod_univ_succ]
    rw [← sum_subset (subset_univ C.powerset)]
    · refine sum_congr rfl fun T hT => ?_
      rw [D_eq_E W m, E, Finset.mul_sum]
      refine sum_congr rfl fun S _ => ?_
      have hiff := cover_iff T (univ.biUnion S) C (∑ j, (S j).card) card_biUnion_le
      by_cases h : univ.biUnion S = C \ T ∧ ∑ j, (S j).card = (C \ T).card
      · rw [ite_eq_left h, ite_eq_left (hiff.2 ⟨mem_powerset.1 hT, h⟩)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h').2), mul_zero]
    · intro T _ hT
      refine sum_eq_zero fun S _ => ?_
      have hiff := cover_iff T (univ.biUnion S) C (∑ j, (S j).card) card_biUnion_le
      rw [ite_eq_right (fun h' => hT (mem_powerset.2 (hiff.1 h').1))]

theorem E_comp_rev (W : Matrix (Fin d) (Fin N) ℂ) (m : ℕ) (r : Fin m → ℕ) (C : Finset (Fin N)) :
    E W m (r ∘ Fin.rev) C = E W m r C := by
  unfold E
  have hbij : Function.Bijective (fun S : Fin m → Finset (Fin N) => S ∘ Fin.rev) :=
    Function.Involutive.bijective fun S => by ext1 j; simp
  refine Fintype.sum_bijective _ hbij _ _ fun S => ?_
  have h1 : univ.biUnion (S ∘ Fin.rev) = univ.biUnion S := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨j, hj⟩ => ⟨Fin.rev j, by simpa using hj⟩⟩
  have h2 : ∑ j, ((S ∘ Fin.rev) j).card = ∑ j, (S j).card :=
    Equiv.sum_comp Fin.revPerm (fun j => (S j).card)
  have h3 : ∏ j, wt W (r j) ((S ∘ Fin.rev) j) = ∏ j, wt W ((r ∘ Fin.rev) j) (S j) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun j => wt W ((r ∘ Fin.rev) j) (S j))]
    simp
  rw [h1, h2, h3]

/-! ### Back to the Young diagram -/

theorem sum_colLen (p : Nat.Partition n) :
    ∑ j : Fin ((YoungDiagram.ofPartition p).rowLen 0),
      (YoungDiagram.ofPartition p).colLen j = n := by
  set μ := YoungDiagram.ofPartition p
  rw [Fin.sum_univ_eq_sum_range (fun j => μ.colLen j)]
  have h := YoungAux.card_eq_sum_rowLen μ.transpose (m := μ.rowLen 0)
    (by rw [YoungDiagram.colLen_transpose])
  simp only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] at h
  rw [← h]
  exact YoungDiagram.card_ofPartition p

theorem colLen_zero_le (p : Nat.Partition n) : (YoungDiagram.ofPartition p).colLen 0 ≤ n := by
  set μ := YoungDiagram.ofPartition p
  have h := YoungAux.card_eq_sum_rowLen μ (le_refl (μ.colLen 0))
  rw [YoungDiagram.card_ofPartition p] at h
  rw [h]
  calc μ.colLen 0 = ∑ _i ∈ range (μ.colLen 0), 1 := by simp
    _ ≤ ∑ i ∈ range (μ.colLen 0), μ.rowLen i := sum_le_sum fun i hi =>
        YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (mem_range.1 hi))

theorem disjointMinorSum_eq_E (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (W : Matrix (Fin d) (Fin n) ℂ) :
    disjointMinorSum p d hcol W =
      E W _ (fun j : Fin ((YoungDiagram.ofPartition p).rowLen 0) =>
        (YoungDiagram.ofPartition p).colLen j) univ := by
  set μ := YoungDiagram.ofPartition p
  set c : Fin (μ.rowLen 0) → ℕ := fun j => μ.colLen j
  have hc : ∀ j, c j ≤ d := fun j => (μ.colLen_anti 0 j (Nat.zero_le _)).trans hcol
  set G : (Fin (μ.rowLen 0) → Finset (Fin n)) → ℝ := fun S =>
    if univ.biUnion S = univ then ∏ j, wt W (c j) (S j) else 0
  have h1 : disjointMinorSum p d hcol W =
      ∑ S : {S : Fin (μ.rowLen 0) → Finset (Fin n) // ∀ j, (S j).card = c j}, G S.val := by
    unfold disjointMinorSum
    refine Fintype.sum_equiv Equiv.subtypePiEquivPi.symm _ (fun S => G S.val) fun S => ?_
    change _ = G (fun j => (S j).val)
    simp only [G]
    split_ifs
    · refine prod_congr rfl fun j _ => ?_
      simp only [wt]
      rw [dite_eq_left (show c j ≤ d ∧ ((S j) : Finset (Fin n)).card = c j from ⟨hc j,
          (S j).property⟩)]
    · rfl
  rw [h1, ← Finset.sum_subtype (univ.filter fun S : Fin (μ.rowLen 0) → Finset (Fin n) =>
    ∀ j, (S j).card = c j) (fun S => by simp) G, sum_filter, E]
  refine sum_congr rfl fun S _ => ?_
  simp only [G]
  by_cases hS : ∀ j, (S j).card = c j
  · have hcn : ∑ j, c j = n := sum_colLen p
    simp [hS, hcn]
  · push Not at hS
    obtain ⟨j, hj⟩ := hS
    have h0 : ∏ j, wt W (c j) (S j) = 0 :=
      prod_eq_zero (mem_univ j) (wt_eq_zero_of_card_ne W hj)
    simp only [h0, ite_self]

theorem flagMinorProd_re_eq (p : Nat.Partition n) (d : ℕ)
    (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (W : Matrix (Fin d) (Fin n) ℂ) :
    (flagMinorProd p d hcol (W * Wᴴ)).re =
      ∏ j : Fin ((YoungDiagram.ofPartition p).rowLen 0),
        Z W ((YoungDiagram.ofPartition p).colLen j) univ := by
  have hc : ∀ j : Fin ((YoungDiagram.ofPartition p).rowLen 0),
      (YoungDiagram.ofPartition p).colLen j ≤ d :=
    fun j => ((YoungDiagram.ofPartition p).colLen_anti 0 j (Nat.zero_le _)).trans hcol
  have hWW : W * Wᴴ = colGramSum W univ := by
    ext a b
    simp [colGramSum, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  have h : flagMinorProd p d hcol (W * Wᴴ) =
      ∏ j : Fin ((YoungDiagram.ofPartition p).rowLen 0),
        ((Z W ((YoungDiagram.ofPartition p).colLen j) univ : ℝ) : ℂ) := by
    unfold flagMinorProd
    refine prod_congr rfl fun j _ => ?_
    rw [← det_G W (hc j) univ, hWW]
    rfl
  rw [h, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- `g(c) = (c / (c + 1))^c`. -/
noncomputable def gfac (c : ℕ) : ℝ := ((c : ℝ) / (c + 1)) ^ c

theorem K_eq_prod : ∀ (m : ℕ) (r : Fin m → ℕ), K m r = ∏ k : Fin m, gfac (m - 1 - k) ^ r k
  | 0, r => by simp [K]
  | m + 1, r => by
    rw [K, K_eq_prod m, Fin.prod_univ_succ]
    congr 1
    · simp [gfac, pow_mul]
    · refine prod_congr rfl fun k _ => ?_
      congr 2
      simp only [Fin.val_succ]
      omega

theorem prod_gfac_range (L : ℕ) : ∏ j ∈ range L, gfac j = (L.factorial : ℝ) / (L : ℝ) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ, ih, gfac, Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      simp
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    push_cast
    rw [div_pow]
    field_simp
    ring

theorem K_rev_eq_squarefreeFrac_aux (p : Nat.Partition n) :
    K _ ((fun j : Fin ((YoungDiagram.ofPartition p).rowLen 0) =>
        (YoungDiagram.ofPartition p).colLen j) ∘ Fin.rev) =
      ∏ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
        (((YoungDiagram.ofPartition p).rowLen i).factorial : ℝ) /
          (((YoungDiagram.ofPartition p).rowLen i : ℝ) ^
            ((YoungDiagram.ofPartition p).rowLen i)) := by
  set μ := YoungDiagram.ofPartition p
  rw [K_eq_prod]
  have h1 : ∏ k : Fin (μ.rowLen 0), gfac (μ.rowLen 0 - 1 - k) ^ μ.colLen (Fin.rev k) =
      ∏ k : Fin (μ.rowLen 0), gfac k ^ μ.colLen k := by
    rw [← Equiv.prod_comp Fin.revPerm (fun k : Fin (μ.rowLen 0) => gfac k ^ μ.colLen k)]
    refine prod_congr rfl fun k _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  simp only [Function.comp_apply]
  rw [h1, Fin.prod_univ_eq_prod_range (fun k => gfac k ^ μ.colLen k)]
  have h2 : ∏ k ∈ range (μ.rowLen 0), gfac k ^ μ.colLen k = ∏ x ∈ μ.transpose.cells, gfac x.1 := by
    rw [YoungAux.prod_cells μ.transpose (m := μ.rowLen 0) (by rw [YoungDiagram.colLen_transpose])]
    refine prod_congr rfl fun k _ => ?_
    dsimp only
    rw [prod_const, card_range, YoungDiagram.rowLen_transpose]
  have h3 : ∏ x ∈ μ.transpose.cells, gfac x.1 = ∏ x ∈ μ.cells, gfac x.2 := by
    have : μ.transpose.cells = μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding := rfl
    rw [this, prod_map]
    rfl
  rw [h2, h3, YoungAux.prod_cells μ (le_refl _)]
  exact prod_congr rfl fun i _ => prod_gfac_range _

end SquarefreeFraction

open SquarefreeFraction

/-- The sharp squarefree fraction constant `∏_{i < h} (λ_i! / λ_i^{λ_i})` in `paper/paper.tex`. -/
@[expose] noncomputable def squarefreeFrac {n : ℕ} (p : Nat.Partition n) : ℝ :=
  ∏ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
    (((YoungDiagram.ofPartition p).rowLen i).factorial : ℝ) /
      (((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ ((YoungDiagram.ofPartition p).rowLen i))

theorem squarefreeFrac_nonneg {n : ℕ} (p : Nat.Partition n) : 0 ≤ squarefreeFrac p :=
  prod_nonneg fun _ _ => by positivity

/-- **The nested-subspace disjoint-sample inequality**: for every `W`,
`∑_{(S_j) covering} ∏_j |det W_{[λ'_j], S_j}|² ≤ ∏_i (λ_i!/λ_i^{λ_i}) ∏_j det((W W^*)_{[λ'_j]})`. -/
theorem disjointMinorSum_le_squarefreeFrac_mul_flagMinorProd {n : ℕ} (p : Nat.Partition n)
    (d : ℕ) (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d) (W : Matrix (Fin d) (Fin n) ℂ) :
    disjointMinorSum p d hcol W ≤ squarefreeFrac p * (flagMinorProd p d hcol (W * Wᴴ)).re := by
  set μ := YoungDiagram.ofPartition p
  set c : Fin (μ.rowLen 0) → ℕ := fun j => μ.colLen j
  have hc : ∀ j, c j ≤ d := fun j => (μ.colLen_anti 0 j (Nat.zero_le _)).trans hcol
  have hmono : Monotone (c ∘ Fin.rev) := fun a b hab =>
    μ.colLen_anti _ _ (Fin.rev_le_rev.2 hab)
  have hsum : ∑ j, (c ∘ Fin.rev) j = (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin, ← sum_colLen p]
    exact Equiv.sum_comp Fin.revPerm c
  have main := D_le_K_mul_prod_Z _ (c ∘ Fin.rev) W univ hmono (fun j => hc _) hsum
  rw [D_eq_E, E_comp_rev, ← disjointMinorSum_eq_E p d hcol W,
    K_rev_eq_squarefreeFrac_aux p] at main
  have hprod : ∏ j, Z W ((c ∘ Fin.rev) j) univ = ∏ j, Z W (c j) univ :=
    Equiv.prod_comp Fin.revPerm (fun j => Z W (c j) univ)
  rw [hprod, ← flagMinorProd_re_eq p d hcol W] at main
  exact main

/-- A PSD matrix has a Hermitian square root. -/
theorem exists_conjTranspose_eq_self_mul_self_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : ∃ V : Matrix (Fin n) (Fin n) ℂ, Vᴴ = V ∧ V * V = A := by
  set Ds : Matrix (Fin n) (Fin n) ℂ :=
    diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
  refine ⟨Unitary.conjStarAlgAut ℂ _ hA.1.eigenvectorUnitary Ds, ?_, ?_⟩
  · rw [← star_eq_conjTranspose, ← map_star]
    congr 1
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    ext i
    simp
  · rw [← map_mul]
    conv_rhs => rw [hA.1.spectral_theorem]
    congr 1
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Function.comp_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    rfl

theorem schurPoly_eigenvalues_congr {n : ℕ} (μ : YoungDiagram) {M M' : Matrix (Fin n) (Fin n) ℂ}
    (h : M = M') (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
    schurPoly μ hM.eigenvalues = schurPoly μ hM'.eigenvalues := by
  subst h
  rfl

/-- **The sharp squarefree fraction inequality**: for `A ≽ 0` with spectrum `α`,
`f^p I_p(A) ≤ s_p(α) ∏_i λ_i! / λ_i^{λ_i}`. -/
theorem spechtChar_one_mul_normImmanant_le_squarefreeFrac_mul_schurPoly {n : ℕ}
    (p : Nat.Partition n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (spechtChar p 1).re * (normImmanant p A).re ≤
      squarefreeFrac p * schurPoly (YoungDiagram.ofPartition p) hA.isHermitian.eigenvalues := by
  obtain ⟨V, hVh, hVV⟩ := exists_conjTranspose_eq_self_mul_self_eq hA
  have hcol := colLen_zero_le p
  have hA1 : Vᴴ * V = A := by rw [hVh, hVV]
  have hA2 : V * Vᴴ = A := by rw [hVh, hVV]
  have hre : (spechtChar p 1).re * (normImmanant p A).re =
      (spechtChar p 1 * normImmanant p A).re := by
    rw [Complex.mul_re, normImmanant_im_eq_zero_of_posSemidef p hA, mul_zero, sub_zero]
  have hflag := flag_integral_normImmanant p n hcol V
  have hschur := schurPoly_mul_conjTranspose_eq_integral p n hcol V
  rw [hA1] at hflag
  rw [schurPoly_eigenvalues_congr _ hA2 _ hA.isHermitian] at hschur
  rw [hre, hflag, hschur]
  set s1 := schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin n => (1 : ℝ))
  have hs1 : 0 ≤ s1 := (schurPoly_one_pos _ hcol).le
  have hg : Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ => squarefreeFrac p *
      (flagMinorProd p n hcol ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V * Vᴴ) *
        (U : Matrix (Fin n) (Fin n) ℂ))).re) (unitaryHaar n) :=
    (integrable_flagMinorProd_conj p n hcol (V * Vᴴ)).re.const_mul _
  have hf0 : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      0 ≤ disjointMinorSum p n hcol ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * V) := by
    intro U
    unfold disjointMinorSum
    exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall hf0) hg
    (Filter.Eventually.of_forall fun U => by
      have h := disjointMinorSum_le_squarefreeFrac_mul_flagMinorProd p n hcol
        ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * V)
      have hW : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * V * ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * V)ᴴ =
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V * Vᴴ) * (U : Matrix (Fin n) (Fin n) ℂ) := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc]
      rw [hW] at h
      exact h)
  rw [integral_const_mul] at hmono
  calc s1 * ∫ U, disjointMinorSum p n hcol ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * V) ∂unitaryHaar n
      ≤ s1 * (squarefreeFrac p * ∫ U, (flagMinorProd p n hcol
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V * Vᴴ) * (U : Matrix (Fin n) (Fin n) ℂ))).re
          ∂unitaryHaar n) := mul_le_mul_of_nonneg_left hmono hs1
    _ = _ := by ring

/-- The sharp squarefree fraction inequality divided by `f^p = χ^p(1) > 0`:
`I_p(A) ≤ s_p(α) ∏_i (λ_i!/λ_i^{λ_i}) / f^p`. -/
theorem normImmanant_le_squarefreeFrac_mul_schurPoly_div {n : ℕ} (p : Nat.Partition n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (normImmanant p A).re ≤
      squarefreeFrac p * schurPoly (YoungDiagram.ofPartition p) hA.isHermitian.eigenvalues /
        (spechtChar p 1).re := by
  have hf : 0 < (spechtChar p 1).re := by
    rw [spechtChar_one_eq_finrank, Complex.natCast_re]
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => spechtChar_one_ne_zero' p ?_
    rw [spechtChar_one_eq_finrank]
    exact_mod_cast h.symm
  rw [le_div_iff₀ hf, mul_comm]
  exact spechtChar_one_mul_normImmanant_le_squarefreeFrac_mul_schurPoly p hA

end Lieb
