/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Residues
public import LeanPool.OrdinaryChowla.Vertical.Circle
public import LeanPool.OrdinaryChowla.Vertical.Fibre
public import LeanPool.OrdinaryChowla.Vertical.Mean
public import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit costs for the local circle extraction -/

@[expose] public section
noncomputable section

/-! ## Freezing the arithmetic, interval and residue parameters -/

section

open Finset Chowla.LocalSieve Chowla.Minimax
open scoped BigOperators
namespace Chowla.Vertical

variable {N J Q p q : ℕ} (b : Fin p) (hJ : 0 < J) (hq : 0 < q) (c : ℕ → Fin Q)

/-- Subdivide the local indices themselves into residue classes.
This also fixes the global residue and does not require that p be prime. -/
def cell (i : ℕ) : Fin Q × Fin J × Fin q :=
  (c (b.val + p * i), grid N hJ (b.val + p * i), ⟨i%q, Nat.mod_lt i hq⟩)

theorem cell_middle (hc : ∀ d, (c ⁻¹' {d}).OrdConnected) {i j m : ℕ}
    (hj : j < length N b) (he : cell (N := N) b hJ hq c i = cell (N := N) b hJ hq c j)
    (hi : i ≤ m) (hm : m ≤ j) (hr : m % q = i % q) :
    cell (N := N) b hJ hq c m = cell (N := N) b hJ hq c i := by
  have hn := lt_length.mp hj
  have h₁ := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) b.val
  have h₂ := Nat.add_le_add_left (Nat.mul_le_mul_left p hm) b.val
  have ha : b.val + p * m < N := h₂.trans_lt hn
  have hb : b.val + p * i < N := h₁.trans_lt ha
  simp only [cell, Prod.mk.injEq] at he ⊢
  refine ⟨?_, Fin.ext ?_, Fin.ext hr⟩
  · exact (hc _).out (show b.val + p * i ∈ c ⁻¹' {c (b.val + p * i)} from rfl)
      (show b.val + p * j ∈ c ⁻¹' {c (b.val + p * i)} from he.1.symm) ⟨h₁, h₂⟩
  · have hh := congrArg Fin.val he.2.1
    rw [grid_val hJ hb, grid_val hJ hn] at hh
    rw [grid_val hJ ha, grid_val hJ hb]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right _ h₂)).trans_eq hh.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h₁))

theorem cell_progression (hc : ∀ d, (c ⁻¹' {d}).OrdConnected)
    (hp : 0 < length N b) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i < length N b, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ range (length N b), g i) :
    ∃ a M : ℕ, 0 < M ∧
      δ * length N b ≤ 4 * (Q : ℝ) * J * q * M ∧
      (∀ t < M, a + q * t < length N b ∧
        cell (N := N) b hJ hq c (a + q * t) = cell (N := N) b hJ hq c a) ∧
      δ / 2 ≤ 𝔼 t ∈ range M, g (a + q * t) := by
  let e := cell (N := N) b hJ hq c
  obtain ⟨k, hk, hu, hv⟩ := dense_fibre (nonempty_range_iff.mpr hp.ne') e g hδ
    (fun i hi => hg i (mem_range.mp hi)) havg
  let S := (range (length N b)).filter (fun i => e i = k)
  have hsame (i) (hi : i ∈ S) (j) (hj : j ∈ S) : e i = e j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hres (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i%q = j%q :=
    congrArg (fun e : Fin Q × Fin J × Fin q => e.2.2.val) (hsame i hi j hj)
  have hmid (i) (hi : i ∈ S) (j) (hj : j ∈ S) (t) (h₁ : i ≤ t)
      (h₂ : t ≤ j) (h₃ : t%q = i%q) : t ∈ S := by
    have hj' := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hj'), ?_⟩
    exact (cell_middle b hJ hq c hc hj' (hsame i hi j hj) h₁ h₂ h₃).trans (mem_filter.mp hi).2
  obtain ⟨a, M, hM, he⟩ := progression_of_mid hk hq hres hmid
  have hs (t : ℕ) (ht : t < M) : a + q * t ∈ S :=
    by
      unfold S
      rw [he]
      exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
  refine ⟨a, M, hM, ?_, ?_, ?_⟩
  · rw [he, card_image_of_injective _ (ap_injective hq a)] at hu
    simp only [card_range, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hu
    convert hu using 1
    ring
  · intro t ht
    have ha : a ∈ S := by simpa using hs 0 hM
    exact ⟨mem_range.mp (mem_filter.mp (hs t ht)).1, hsame _ (hs t ht) _ ha⟩
  · rwa [he, expect_image (ap_injective hq a).injOn] at hv

end Chowla.Vertical

end

/-! ## A significant frozen discrepancy on a single long progression -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q p J : ℕ} {b : Fin p} {F : ℕ → X → ℂ}

theorem freeze (hp : p ≤ N) (hf : Allowed N Q dist F)
    (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ) (hJ : 0 < J) (hgrid : 8 * (Q : ℝ) ≤ δ * J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (f : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q : ℝ) * J * q * M ∧
      (∀ t < M, a + q * t < length N b) ∧
      LipschitzWith (Q : ℝ≥0) f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      δ / 4 ≤ ‖𝔼 t ∈ range M, (f (h (a + q * t)) - avg A f (h (a + q * t)))‖ := by
  let n (i : ℕ) := b.val + p * i
  let g (i : ℕ) := (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re
  have h₁ (i : ℕ) (hi : i < length N b) : g i ≤ 2 := by
    have hb := hf.1 (n i) (lt_length.mp hi)
    have h₂ := (Complex.abs_re_le_norm _).trans (avg_norm A hb (h i))
    have h₃ := (Complex.re_le_norm _).trans (hb (h i))
    unfold g
    linarith only [(abs_le.mp h₂).1, h₃]
  have h₂ : δ ≤ 𝔼 i ∈ range (length N b), g i := by
    simp only [g, expect_sub_distrib]
    exact hc
  have hl := fun i hi => allowed_lip hf (n := n i) (lt_length.mp hi)
  obtain ⟨hb, q, hq, hq', c, ht, he⟩ := hf
  obtain ⟨a, M, hM, hsize, hsub, ha⟩ :=
    cell_progression b hJ hq c ht (length_pos hp b) g hδ h₁ h₂
  let f := F (n a)
  have ha' : a < length N b := by simpa using (hsub 0 hM).1
  refine ⟨a, M, q, f, hM, hq, hq', hsize, fun t ht => (hsub t ht).1, hl a ha',
    hb (n a) (lt_length.mp ha'), ?_⟩
  let v := fun t => f (h (a + q * t)) - avg A f (h (a + q * t))
  have hdiff (t : ℕ) (ht : t ∈ range M) : g (a + q * t) ≤ (v t).re + δ / 4 := by
    let i := a + q * t
    obtain ⟨hi, hi'⟩ := hsub t (mem_range.mp ht)
    have hn := lt_length.mp hi
    have hn' := lt_length.mp ha'
    have hmod : n i % q = n a % q := by
      dsimp [n, i]
      rw [Nat.add_mod, Nat.mul_mod p, Nat.add_mul_mod_self_left, ← Nat.mul_mod, ← Nat.add_mod]
    have hclose (y : X) : ‖F (n i) y - f y‖ ≤ δ / 8 := by
      have hx := he (n i) hn (n a) hn' (congrArg Prod.fst hi') hmod y y
      rw [dist_self, add_zero] at hx
      have hw := grid_width hJ hn hn' (congrArg (fun w => w.2.1) hi')
      refine hx.trans ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr hJ)]
      linarith
    have hclose' := avg_sub_le A (hl i hi).continuous (hl a ha').continuous
      (x := h i) (y := h i) (fun t => hclose (A.act t (h i)))
    have h₃ := (Complex.abs_re_le_norm _).trans hclose'
    have h₄ := (Complex.abs_re_le_norm _).trans (hclose (h i))
    simp only [Complex.sub_re] at h₃ h₄
    change (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re ≤
      (f (h i) - avg A f (h i)).re + δ / 4
    rw [Complex.sub_re]
    unfold f at *
    linarith only [(abs_le.mp h₃).1, (abs_le.mp h₄).2]
  have hmean := ha.trans (expect_le_expect hdiff)
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hM.ne')] at hmean
  refine le_trans ?_ (Complex.re_le_norm (𝔼 t ∈ range M, v t))
  rw [Complex.re_expect]
  linarith

end Chowla.Vertical

end

/-! ## A vertical character from a local discrepancy -/

section

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]

/-- A local discrepancy supplies a single, genuine character on a long
progression inside the original line, at explicit polynomial cost. -/
theorem extract (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p J : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 0 < J) (hgrid : 8 * (Q : ℝ) ≤ δ * J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q : ℝ) * J * q * M ∧ (∀ t < M, a + q * t < length N b) ∧
      k ≠ 0 ∧ |(k : ℝ)| ≤ cap (Q * (D : ℝ)) (δ / 4 / 2) ∧
      LipschitzWith (Q : ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      (δ / 4) / (2 * (cap (Q * (D : ℝ)) (δ / 4 / 2)) ^ 2) ≤
        ‖𝔼 t ∈ range M, v (h (a + q * t))‖ := by
  obtain ⟨a, M, q, f, hM, hq, hq', hsize, hline, hl, hb, hfrozen⟩ := freeze A hp hf h hδ hJ hgrid hc
  obtain ⟨k, v, hk, hcap, hv, hunit, hchar, hbias⟩ :=
    circle_frequency A hd (nonempty_range_iff.mpr hM.ne') (fun i => h (a + q * i)) hl hb
      (div_pos hδ (by norm_num : (0 : ℝ)<4)) hfrozen
  rw [NNReal.coe_natCast] at hcap hbias
  exact ⟨a, M, q, k, v, hM, hq, hq', hsize, hline, hk, hcap, hv, hunit, hchar, hbias⟩

end Chowla.Vertical

end

open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Budget

variable {x y : ℝ}

theorem mesh {Q : ℕ} (hx : 3 ≤ x) (hQ : (Q : ℝ) ≤ x) :
    ∃ J : ℕ, 0 < J ∧ 8 * (Q : ℝ) ≤ x⁻¹ * J ∧ (J : ℝ) ≤ x ^ 4 := by
  have hp : 0 < x := by linarith
  let J := ⌈8 * x ^ 2⌉₊
  have hJ : 8 * x ^ 2 ≤ (J : ℝ) := Nat.le_ceil _
  refine ⟨J, Nat.cast_pos.mp ((show 0 < 8 * x ^ 2 by positivity).trans_le hJ), ?_, ?_⟩
  · rw [← div_eq_inv_mul, le_div_iff₀ hp]
    apply le_trans _ hJ
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hp.le
  · have h₂ : 9 ≤ x ^ 2 := by nlinarith
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * x ^ 2)).le.trans ?_
    nlinarith only [h₂, mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]

theorem cutoff (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x ^ 2) :
    cap y (x⁻¹ / 4 / 2) ≤ x ^ 19 := by
  have hp : 0 < x := by linarith
  have h₂ : 9 ≤ x ^ 2 := by nlinarith
  have h₁ : y + 1 ≤ x ^ 3 := by
    nlinarith only [h, h₂, mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₃ : (x⁻¹ / 4 / 2)⁻¹ ≤ x ^ 3 := by
    rw [inv_div, div_div_eq_mul_div, div_inv_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le, hp]
  rw [cap, div_eq_mul_inv, ← inv_pow]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₃ 3) (by positivity) (by positivity)) le_rfl).trans ?_
  have h₄ := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 0 ≤ 18 by decide)
  rw [pow_zero] at h₄
  nlinarith only [h₄, mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le 18)]

theorem bias (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x ^ 2) :
    (x ^ 41)⁻¹ ≤ (x⁻¹ / 4) / (2 * (cap y (x⁻¹ / 4 / 2)) ^ 2) := by
  have hp : 0 < x := by linarith
  have hc := cap_pos hy (by positivity : 0 < x⁻¹ / 4 / 2)
  have h₂ : 8 ≤ x ^ 2 := by nlinarith
  rw [div_div]
  have ht : 4 * (2 * (cap y (x⁻¹ / 4 / 2)) ^ 2) ≤ x ^ 40 := calc
    _ = 8 * (cap y (x⁻¹ / 4 / 2)) ^ 2 := by ring
    _ ≤ x ^ 2 * (x ^ 19) ^ 2 :=
      mul_le_mul h₂ (pow_le_pow_left₀ hc.le (cutoff hx hy h) _) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  refine le_trans ?_ (div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity) ht)
  exact le_of_eq (by field_simp)

theorem length_cost (hx : 3 ≤ x) {Q J q M H T : ℕ} (hQ : (Q : ℝ) ≤ x)
    (hJ : (J : ℝ) ≤ x ^ 4) (hq : q ≤ Q) (hH : H ≤ T)
    (hs : x⁻¹ * T ≤ 4 * (Q : ℝ) * J * q * M) :
    (x ^ 41)⁻¹ * H ≤ M := by
  have hp : 0 < x := by linarith
  have h₂ : 4 ≤ x ^ 2 := by nlinarith
  have ht : 4 * (Q : ℝ) * J * q ≤ x ^ 40 := calc
    _ ≤ x ^ 2 * x * x ^ 4 * x :=
      mul_le_mul (mul_le_mul (mul_le_mul h₂ hQ (by positivity) (sq_nonneg _))
        hJ (by positivity) (by positivity)) ((Nat.cast_le.mpr hq).trans hQ)
          (by positivity) (by positivity)
    _ = x ^ 8 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hm := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (inv_nonneg.mpr hp.le)).trans
    (hs.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul, div_le_iff₀ hp] at hm
  exact hm.trans_eq (by ring)

end Budget

open LocalSieve Minimax LocalLift Real

variable {X : Type*} [PseudoMetricSpace X]

/-- All three losses are bounded by a factor of exp(41 r), including
the length lost at the freezing step. -/
theorem extract_exp (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) (H : ℕ) (hH : H ≤ length N b)
    {r : ℝ} (hr : 2 ≤ r) (hQ : (Q : ℝ) ≤ exp r) (hD : (D : ℝ) ≤ exp r)
    (hc : exp (-r) ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      exp (-(41 * r)) * H ≤ M ∧ (∀ t < M, a + q * t < length N b) ∧
      k ≠ 0 ∧ |(k : ℝ)| ≤ exp (41 * r) ∧
      LipschitzWith (Q : ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      exp (-(41 * r)) ≤ ‖𝔼 t ∈ range M, v (h (a + q * t))‖ := by
  have hx : 3 ≤ exp r := by linarith only [hr, Real.add_one_le_exp r]
  have hy := mul_nonneg (Nat.cast_nonneg Q) D.coe_nonneg
  have hprod : (Q : ℝ) * D ≤ (exp r) ^ 2 := (mul_le_mul hQ hD D.coe_nonneg
    (exp_nonneg r)).trans_eq (sq _).symm
  obtain ⟨J, hJ, hgrid, hJ'⟩ := Budget.mesh hx hQ
  rw [exp_neg] at hc
  obtain ⟨a, M, q, k, v, hM, hq, hq', hs, hi, hk, hw, hl, hu, hv, hb⟩ :=
    extract A hd hp hf h (inv_pos.mpr (exp_pos r)) hJ hgrid hc
  have he : exp (41 * r) = (exp r) ^ 41 := by simpa using Real.exp_natCast_mul 41 r
  rw [exp_neg, he]
  exact ⟨a, M, q, k, v, hM, hq, hq', Budget.length_cost hx hQ hJ' hq' hH hs, hi, hk,
    hw.trans ((Budget.cutoff hx hy hprod).trans (pow_le_pow_right₀ (by linarith) (by decide))),
    hl, hu, hv, (Budget.bias hx hy hprod).trans hb⟩

end Chowla.Vertical
