/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.PhiDecay
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Riemann's identity, part 1 (milestone A3)

The function `q(u) = e^u ψ(e^{4u})`, where `ψ(x) = Σ_{n≥1} e^{−πn²x}`:

* `q(−u) = q(u) + sinh u` (the functional equation of the theta function);
* `q'' − q = 8 Φ` (termwise differentiation);
* `q'(0) = −1/2`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology HurwitzZeta

noncomputable section

namespace DBN

/-! ### The Jacobi theta function -/

/-- `ψ(x) = Σ_{n≥1} e^{−π n² x}`. -/
def ψ (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)

lemma hasSum_ψ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x))
      ((evenKernel 0 x - 1) / 2) := by
  have h := hasSum_nat_jacobiTheta (τ := I * x) (by simpa using hx)
  have hθ : jacobiTheta (I * x) = (evenKernel 0 x : ℂ) := by
    simpa [jacobiTheta_eq_jacobiTheta₂] using (evenKernel_def 0 x).symm
  have hterm : ∀ n : ℕ, cexp ((Real.pi : ℂ) * I * ((n : ℂ) + 1) ^ 2 * (I * x)) =
      ((Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x) : ℝ) : ℂ) := by
    intro n
    rw [ofReal_exp]
    congr! 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hterm, hθ] at h
  have h2 : ((evenKernel 0 x : ℂ) - 1) / 2 = (((evenKernel 0 x - 1) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2] at h
  exact Complex.hasSum_ofReal.mp h

lemma evenKernel_zero_eq {x : ℝ} (hx : 0 < x) : evenKernel 0 x = 1 + 2 * ψ x := by
  rw [ψ, (hasSum_ψ hx).tsum_eq]
  ring

/-- The functional equation `1 + 2ψ(1/x) = √x (1 + 2ψ(x))`. -/
lemma ψ_functional_equation {x : ℝ} (hx : 0 < x) :
    1 + 2 * ψ (1 / x) = x ^ (1 / 2 : ℝ) * (1 + 2 * ψ x) := by
  have h := evenKernel_functional_equation 0 x
  rw [← evenKernel_eq_cosKernel_of_zero, evenKernel_zero_eq hx,
    evenKernel_zero_eq (one_div_pos.mpr hx)] at h
  have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [h]
  field_simp

/-! ### The function `q` -/

/-- The terms of `q`: `g n u = e^u e^{−π (n+1)² e^{4u}}`. -/
def gT (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp u * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

/-- The first derivative of the terms. -/
def gT₁ (n : ℕ) (u : ℝ) : ℝ :=
  (1 - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) * gT n u

/-- The second derivative of the terms. -/
def gT₂ (n : ℕ) (u : ℝ) : ℝ :=
  ((1 - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ^ 2
    - 16 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) * gT n u

private lemma hasDerivAt_exp_four_mul (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (4 * x)) (Real.exp (4 * u) * 4) u := by
  have h : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (4 : ℝ)
  exact (Real.hasDerivAt_exp (4 * u)).comp u h

lemma hasDerivAt_gT (n : ℕ) (u : ℝ) : HasDerivAt (gT n) (gT₁ n u) u := by
  have h := ((hasDerivAt_exp_four_mul u).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)).exp
  exact ((Real.hasDerivAt_exp u).mul h).congr_deriv (by unfold gT₁ gT; ring)

lemma hasDerivAt_gT₁ (n : ℕ) (u : ℝ) : HasDerivAt (gT₁ n) (gT₂ n u) u := by
  have h := ((hasDerivAt_exp_four_mul u).const_mul (4 * Real.pi * ((n : ℝ) + 1) ^ 2)).const_sub 1
  exact (h.mul (hasDerivAt_gT n u)).congr_deriv (by unfold gT₂ gT₁; ring)

lemma gT₂_sub_gT (n : ℕ) (u : ℝ) : gT₂ n u - gT n u = 8 * φterm u n := by
  unfold gT₂ gT φterm
  have h9 : Real.exp (9 * u) = Real.exp (4 * u) ^ 2 * Real.exp u := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
  have h5 : Real.exp (5 * u) = Real.exp (4 * u) * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  rw [h9, h5]
  ring

/-- Basic summability: `Σ (n+1)^k e^{−c (n+1)²}` converges for `c > 0`. -/
lemma summable_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * Real.exp (-c * ((n : ℝ) + 1))) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k hc)
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine hs.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

/-- A uniform bound for `gT` on an interval `(a, b)`. -/
lemma abs_gT_le {a b u : ℝ} (hu : u ∈ Ioo a b) (n : ℕ) :
    |gT n u| ≤ Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2) := by
  rw [gT, abs_of_pos (by positivity)]
  have h1 : Real.exp u ≤ Real.exp b := Real.exp_le_exp.mpr hu.2.le
  have h2 : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ≤
      Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : Real.exp (4 * a) ≤ Real.exp (4 * u) := Real.exp_le_exp.mpr (by linarith [hu.1])
    have hp : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  gcongr

lemma factor₁_le {m E Eb : ℝ} (hm : 1 ≤ m) (hE0 : 0 ≤ E) (hE : E ≤ Eb) :
    |1 - 4 * Real.pi * m * E| ≤ (1 + 4 * Real.pi * Eb) * m := by
  have hscale : 0 ≤ 4 * Real.pi * m := mul_nonneg (by positivity) (zero_le_one.trans hm)
  calc
    |1 - 4 * Real.pi * m * E| ≤ |(1 : ℝ)| + |4 * Real.pi * m * E| := abs_sub _ _
    _ = 1 + 4 * Real.pi * m * E := by rw [abs_one, abs_of_nonneg (mul_nonneg hscale hE0)]
    _ ≤ m + 4 * Real.pi * m * Eb := add_le_add hm (mul_le_mul_of_nonneg_left hE hscale)
    _ = (1 + 4 * Real.pi * Eb) * m := by rw [add_mul, one_mul, mul_right_comm (4 * Real.pi)]

lemma factor₂_le {m E Eb : ℝ} (hm : 1 ≤ m) (hE0 : 0 ≤ E) (hE : E ≤ Eb) :
    |(1 - 4 * Real.pi * m * E) ^ 2 - 16 * Real.pi * m * E| ≤
      ((1 + 4 * Real.pi * Eb) ^ 2 + 16 * Real.pi * Eb) * m ^ 2 := by
  have hm0 := zero_le_one.trans hm
  have hEb := hE0.trans hE
  have h16 : 16 * Real.pi * m * E ≤ 16 * Real.pi * Eb * m ^ 2 := by
    calc
      16 * Real.pi * m * E ≤ 16 * Real.pi * m * Eb :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 16 * Real.pi * Eb * m := mul_right_comm _ _ _
      _ ≤ 16 * Real.pi * Eb * m ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hm (by decide)) (by positivity)
  have hsq : (1 - 4 * Real.pi * m * E) ^ 2 ≤ (1 + 4 * Real.pi * Eb) ^ 2 * m ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (factor₁_le hm hE0 hE) 2
  calc
    |(1 - 4 * Real.pi * m * E) ^ 2 - 16 * Real.pi * m * E| ≤
        |(1 - 4 * Real.pi * m * E) ^ 2| + |16 * Real.pi * m * E| := abs_sub _ _
    _ = (1 - 4 * Real.pi * m * E) ^ 2 + 16 * Real.pi * m * E :=
      congrArg₂ (· + ·) (abs_of_nonneg (sq_nonneg _)) (abs_of_nonneg (by positivity))
    _ ≤ (1 + 4 * Real.pi * Eb) ^ 2 * m ^ 2 + 16 * Real.pi * Eb * m ^ 2 := add_le_add hsq h16
    _ = _ := (add_mul _ _ _).symm

lemma abs_gT₁_le {a b u : ℝ} (hu : u ∈ Ioo a b) (n : ℕ) :
    |gT₁ n u| ≤ (1 + 4 * Real.pi * Real.exp (4 * b)) * (((n : ℝ) + 1) ^ 2 *
      (Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2))) := by
  have hm : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have hE : Real.exp (4 * u) ≤ Real.exp (4 * b) := Real.exp_le_exp.mpr (by linarith [hu.2])
  have hf := factor₁_le hm (Real.exp_pos (4 * u)).le hE
  rw [gT₁, abs_mul]
  calc |1 - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)| * |gT n u|
      ≤ ((1 + 4 * Real.pi * Real.exp (4 * b)) * ((n : ℝ) + 1) ^ 2) *
          (Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2)) := by
        gcongr
        exact abs_gT_le hu n
    _ = _ := mul_assoc _ _ _

lemma abs_gT₂_le {a b u : ℝ} (hu : u ∈ Ioo a b) (n : ℕ) :
    |gT₂ n u| ≤ ((1 + 4 * Real.pi * Real.exp (4 * b)) ^ 2 + 16 * Real.pi * Real.exp (4 * b)) *
      (((n : ℝ) + 1) ^ 4 *
      (Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2))) := by
  have hm : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have hE : Real.exp (4 * u) ≤ Real.exp (4 * b) := Real.exp_le_exp.mpr (by linarith [hu.2])
  have hf := factor₂_le hm (Real.exp_pos (4 * u)).le hE
  rw [gT₂, abs_mul]
  have h4 : (((n : ℝ) + 1) ^ 2) ^ 2 = ((n : ℝ) + 1) ^ 4 := by rw [← pow_mul]
  calc |(1 - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ^ 2
        - 16 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)| * |gT n u|
      ≤ (((1 + 4 * Real.pi * Real.exp (4 * b)) ^ 2 + 16 * Real.pi * Real.exp (4 * b)) *
          (((n : ℝ) + 1) ^ 2) ^ 2) *
          (Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2)) := by
        gcongr
        exact abs_gT_le hu n
    _ = _ := by rw [h4, mul_assoc]

/-! ### `q`, `q'`, and `q''` as series -/

/-- `q(u) = e^u ψ(e^{4u}) = Σ_n gT n u`. -/
def q (u : ℝ) : ℝ := ∑' n : ℕ, gT n u

/-- `q'`, termwise. -/
def q₁ (u : ℝ) : ℝ := ∑' n : ℕ, gT₁ n u

/-- `q''`, termwise. -/
def q₂ (u : ℝ) : ℝ := ∑' n : ℕ, gT₂ n u

lemma pi_exp_pos (a : ℝ) : 0 < Real.pi * Real.exp (4 * a) := by positivity

lemma summable_bound₀ (a b : ℝ) : Summable (fun n : ℕ ↦
    Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2)) := by
  have h := (summable_pow_mul_exp_neg_sq (pi_exp_pos a) 0).mul_left (Real.exp b)
  simpa using h

lemma summable_bound (a b C : ℝ) (k : ℕ) : Summable (fun n : ℕ ↦ C * (((n : ℝ) + 1) ^ k *
    (Real.exp b * Real.exp (-(Real.pi * Real.exp (4 * a)) * ((n : ℝ) + 1) ^ 2)))) := by
  have h := ((summable_pow_mul_exp_neg_sq (pi_exp_pos a) k).mul_left (Real.exp b)).mul_left C
  refine h.congr (fun n ↦ ?_)
  ring

lemma mem_Ioo_self (u : ℝ) : u ∈ Ioo (u - 1) (u + 1) := ⟨by linarith, by linarith⟩

lemma summable_gT (u : ℝ) : Summable (fun n ↦ gT n u) :=
  Summable.of_norm_bounded (summable_bound₀ (u - 1) (u + 1))
    (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_gT_le (mem_Ioo_self u) n)

lemma summable_gT₁ (u : ℝ) : Summable (fun n ↦ gT₁ n u) :=
  Summable.of_norm_bounded (summable_bound (u - 1) (u + 1) _ 2)
    (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_gT₁_le (mem_Ioo_self u) n)

lemma summable_gT₂ (u : ℝ) : Summable (fun n ↦ gT₂ n u) :=
  Summable.of_norm_bounded (summable_bound (u - 1) (u + 1) _ 4)
    (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_gT₂_le (mem_Ioo_self u) n)

theorem hasDerivAt_q (y : ℝ) : HasDerivAt q (q₁ y) y :=
  hasDerivAt_tsum_of_isPreconnected (summable_bound (y - 1) (y + 1) _ 2) isOpen_Ioo
    isPreconnected_Ioo (fun n v _ ↦ hasDerivAt_gT n v)
    (fun n v hv ↦ by rw [Real.norm_eq_abs]; exact abs_gT₁_le hv n) (mem_Ioo_self y)
    (summable_gT y) (mem_Ioo_self y)

theorem hasDerivAt_q₁ (y : ℝ) : HasDerivAt q₁ (q₂ y) y :=
  hasDerivAt_tsum_of_isPreconnected (summable_bound (y - 1) (y + 1) _ 4) isOpen_Ioo
    isPreconnected_Ioo (fun n v _ ↦ hasDerivAt_gT₁ n v)
    (fun n v hv ↦ by rw [Real.norm_eq_abs]; exact abs_gT₂_le hv n) (mem_Ioo_self y)
    (summable_gT₁ y) (mem_Ioo_self y)

/-- **`q'' − q = 8 Φ`.** -/
theorem q₂_sub_q (u : ℝ) : q₂ u - q u = 8 * Φ u := by
  rw [q₂, q, ← (summable_gT₂ u).tsum_sub (summable_gT u)]
  simp_rw [gT₂_sub_gT]
  rw [tsum_mul_left, Φ_eq_tsum]

lemma q_eq (u : ℝ) : q u = Real.exp u * ψ (Real.exp (4 * u)) := by
  rw [q, ψ, ← tsum_mul_left]
  rfl

/-- **The functional equation of `q`:** `q(−u) = q(u) + sinh u`. -/
theorem q_neg (u : ℝ) : q (-u) = q u + Real.sinh u := by
  have hx : 0 < Real.exp (4 * u) := Real.exp_pos _
  have hfe := ψ_functional_equation hx
  have h1 : 1 / Real.exp (4 * u) = Real.exp (4 * -u) := by
    rw [one_div, ← Real.exp_neg]
    ring_nf
  have h2 : Real.exp (4 * u) ^ (1 / 2 : ℝ) = Real.exp (2 * u) := by
    rw [← Real.exp_mul]
    ring_nf
  rw [h1, h2] at hfe
  have hAC : Real.exp (-u) * Real.exp (2 * u) = Real.exp u := by
    rw [← Real.exp_add]
    ring_nf
  rw [q_eq, q_eq, Real.sinh_eq]
  linear_combination (Real.exp (-u) / 2) * hfe + (1 / 2 + ψ (Real.exp (4 * u))) * hAC

/-- **`q'(0) = −1/2`.** -/
theorem q₁_zero : q₁ 0 = -1 / 2 := by
  have h1 := (hasDerivAt_q (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h2 := (hasDerivAt_q 0).add (Real.hasDerivAt_sinh 0)
  have heq : (fun u ↦ q u + Real.sinh u) = q ∘ Neg.neg := by
    funext u
    simp [q_neg]
  rw [← heq] at h1
  have := h1.unique h2
  simp only [neg_zero, mul_neg, mul_one, Real.cosh_zero] at this
  linarith

/-! ### Admissibility of `q`, `q'`, and `q''` -/

/-- A common bound for the terms of `q`, `q'`, and `q''` on `u ≥ 0`. -/
lemma abs_gT_all_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    |gT n u| ≤ 41 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) *
        (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) ∧
    |gT₁ n u| ≤ 41 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) *
        (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) ∧
    |gT₂ n u| ≤ 41 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) *
        (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) := by
  set m : ℝ := ((n : ℝ) + 1) ^ 2 with hm_def
  set E : ℝ := Real.exp (4 * u) with hE_def
  have hpi := Real.pi_gt_three
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm1 : 1 ≤ m := one_le_pow₀ (by linarith)
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hmE : 1 ≤ Real.pi * m * E := by
    have : 1 ≤ m * E := one_le_mul_of_one_le_of_one_le hm1 hE1
    nlinarith
  -- `gT n u ≤ e^u e^{−πE} e^{−πn}`
  have hG : 0 < gT n u := by unfold gT; positivity
  have hG' : gT n u ≤ Real.exp u * (Real.exp (-Real.pi * E) * Real.exp (-Real.pi * n)) := by
    have key : E + n ≤ m * E := by
      have h1 : 0 ≤ (2 * (n : ℝ) + (n : ℝ) ^ 2) * (E - 1) :=
        mul_nonneg (by positivity) (by linarith)
      rw [hm_def]
      nlinarith
    have hexp : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ≤
        Real.exp (-Real.pi * E) * Real.exp (-Real.pi * n) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) = -Real.pi * (m * E) := by
        rw [hm_def, hE_def]; ring
      rw [this]
      nlinarith
    unfold gT
    exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos u).le
  have hE2 : E ^ 2 * Real.exp u = Real.exp (9 * u) := by
    rw [hE_def, ← Real.exp_natCast_mul, ← Real.exp_add]
    push_cast
    ring_nf
  have hm2 : m ^ 2 = ((n : ℝ) + 1) ^ 4 := by rw [hm_def]; ring
  -- The common factor `41 π² m² E²` dominates `1`, `|1 − 4πmE|`, and `|(1−4πmE)² − 16πmE|`.
  have hf0 : (1 : ℝ) ≤ 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 := by nlinarith
  have hf1 : |1 - 4 * Real.pi * m * E| ≤ 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hf2 : |(1 - 4 * Real.pi * m * E) ^ 2 - 16 * Real.pi * m * E| ≤
      41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 - 4 * Real.pi * m * E)]
  have hbase : 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 * gT n u ≤
      41 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) *
        (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) := by
    calc 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 * gT n u
        ≤ 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 *
          (Real.exp u * (Real.exp (-Real.pi * E) * Real.exp (-Real.pi * n))) := by gcongr
      _ = 41 * Real.pi ^ 2 * m ^ 2 * Real.exp (-Real.pi * n) * (E ^ 2 * Real.exp u) *
          Real.exp (-Real.pi * E) := by ring
      _ = _ := by rw [hE2, hm2, hE_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos hG]
    calc gT n u = 1 * gT n u := (one_mul _).symm
      _ ≤ 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 * gT n u := by gcongr
      _ ≤ _ := hbase
  · rw [gT₁, abs_mul, abs_of_pos hG]
    calc |1 - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)| * gT n u
        ≤ 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 * gT n u := by gcongr
      _ ≤ _ := hbase
  · rw [gT₂, abs_mul, abs_of_pos hG]
    calc |(1 - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ^ 2
          - 16 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)| * gT n u
        ≤ 41 * Real.pi ^ 2 * m ^ 2 * E ^ 2 * gT n u := by gcongr
      _ ≤ _ := hbase

/-- The constant in the bound for `q`, `q'`, and `q''`. -/
def qC : ℝ := 41 * Real.pi ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)

lemma abs_tsum_le_qC {f : ℕ → ℝ} {u : ℝ} (hf : Summable f)
    (hle : ∀ n, |f n| ≤ 41 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) *
        (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)))) :
    |∑' n, f n| ≤ qC * (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) := by
  have hs := (summable_pow_four_exp_neg_pi.mul_left (41 * Real.pi ^ 2)).mul_right
    (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)))
  rw [← Real.norm_eq_abs]
  calc ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' n : ℕ, 41 * Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) *
          (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) :=
        hf.norm.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hle n) hs
    _ = _ := by rw [tsum_mul_right, tsum_mul_left, qC]

/-- Kernels with doubly exponential decay are admissible. -/
lemma admissible_of_doubleExp_bound {K : ℝ → ℝ} (hK : Measurable K) (C : ℝ)
    (h : ∀ u, 0 < u → |K u| ≤ C * (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)))) :
    Admissible K := by
  refine ⟨hK, fun R ↦ ?_⟩
  refine ((integrableOn_exp_poly_sub_doubleExp 0 (9 + R)).const_mul C).mono' ?_ ?_
  · exact (hK.abs.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    calc |K u| * Real.exp (R * u)
        ≤ C * (Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) * Real.exp (R * u) := by
          gcongr; exact h u hu
      _ = C * Real.exp (0 * u ^ 2 + (9 + R) * u - Real.pi * Real.exp (4 * u)) := by
          rw [show (0 : ℝ) * u ^ 2 + (9 + R) * u - Real.pi * Real.exp (4 * u)
              = 9 * u + (-Real.pi * Real.exp (4 * u)) + R * u by ring,
            Real.exp_add, Real.exp_add]
          ring

lemma continuous_q : Continuous q := continuous_iff_continuousAt.mpr fun u ↦
  (hasDerivAt_q u).continuousAt

lemma continuous_q₁ : Continuous q₁ := continuous_iff_continuousAt.mpr fun u ↦
  (hasDerivAt_q₁ u).continuousAt

lemma continuous_q₂ : Continuous q₂ := continuous_iff_continuousAt.mpr fun u ↦ by
  have hcont : ContinuousOn (fun v ↦ ∑' n, gT₂ n v) (Ioo (u - 1) (u + 1)) :=
    continuousOn_tsum (fun n ↦ (by unfold gT₂ gT; fun_prop : Continuous (gT₂ n)).continuousOn)
      (summable_bound (u - 1) (u + 1) ((1 + 4 * Real.pi * Real.exp (4 * (u + 1))) ^ 2 +
        16 * Real.pi * Real.exp (4 * (u + 1))) 4)
      (fun n v hv ↦ by rw [Real.norm_eq_abs]; exact abs_gT₂_le hv n)
  exact hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

theorem admissible_q : Admissible q :=
  admissible_of_doubleExp_bound continuous_q.measurable qC fun u hu ↦
    abs_tsum_le_qC (summable_gT u) fun n ↦ (abs_gT_all_le hu.le n).1

theorem admissible_q₁ : Admissible q₁ :=
  admissible_of_doubleExp_bound continuous_q₁.measurable qC fun u hu ↦
    abs_tsum_le_qC (summable_gT₁ u) fun n ↦ (abs_gT_all_le hu.le n).2.1

theorem admissible_q₂ : Admissible q₂ :=
  admissible_of_doubleExp_bound continuous_q₂.measurable qC fun u hu ↦
    abs_tsum_le_qC (summable_gT₂ u) fun n ↦ (abs_gT_all_le hu.le n).2.2

end DBN
