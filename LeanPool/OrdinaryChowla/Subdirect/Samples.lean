/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Pull
public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalMatrixSeparation

/-! # Smooth and rational projections with a common denominator -/

@[expose] public section
noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k b D : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

theorem realForm_expand (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L) :
    realForm χ x = ∑ i, ((e.baseChange ℝ).repr x i) * (χ (e i) : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp [map_sum, Basis.baseChange_apply, realForm_tmul]

theorem realForm_scaled (χ : L →ₗ[ℚ] ℚ) (hχ : ∀ i, rationalLogHeight (χ (e i)) ≤ p)
    {x : ℝ ⊗[ℚ] L} {w K : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, |(e.baseChange ℝ).repr x i| * w ≤ K) :
    |realForm χ x| * w ≤ (m : ℝ) * (K * exp p) := by
  rw [realForm_expand e]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hw).trans
  rw [Finset.sum_mul]
  have hb (i) : |(χ (e i) : ℝ)| ≤ exp p :=
    ((height_floor_exp _ _).mpr (hχ i)).abs_real_le.trans (Nat.floor_le (exp_pos p).le)
  calc
    _ ≤ ∑ _ : Fin m, K * exp p := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_right_comm]
      exact mul_le_mul (hx i) (hb i) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) hw).trans (hx i))
    _ = _ := by simp

theorem realForm_grid (χ : L →ₗ[ℚ] ℚ)
    (hχ : ∀ i, ∃ z : ℤ, (z : ℚ) = D * χ (e i))
    {x : ℝ ⊗[ℚ] L} (hb : 0 < b) (hD : 0 < D)
    (hx : ∀ i, ∃ z : ℤ, (e.baseChange ℝ).repr x i = (z : ℝ) / b) :
    ∃ z : ℤ, realForm χ x = (z : ℝ) / (b * D : ℕ) := by
  choose u hu using hx
  choose v hv using hχ
  have hv' (i) : (v i : ℝ) = D * (χ (e i) : ℝ) := by exact_mod_cast hv i
  refine ⟨∑ i, u i * v i, ?_⟩
  rw [realForm_expand e]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu, hv']
  field_simp

/-- Only the second endpoint is changed. -/
def transport (φ : L ≃ₗ⁅ℚ⁆ L) (i : Bool) : L ≃ₗ⁅ℚ⁆ L := if i then φ else .refl

theorem transport_bound {φ : L ≃ₗ⁅ℚ⁆ L} (hp : 0 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p + 2) ^ 8)
    (i : Bool) :
    ∀ a b, rationalLogHeight (e.repr (transport φ i (e a)) b) ≤ (p + 2) ^ 8 := by
  cases i
  · exact refl_bound e hp
  · exact hφ

namespace Frame

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L)

/-- Clear the rows of the two projections once for the entire edge,
    independently of the number of coefficients of the right factor. -/
def allEntries (e : Basis (Fin m) ℚ L) (u : Bool × Option (Fin F.k) × Fin m) : ℚ :=
  F.probe (transport φ u.1) u.2.1 (e u.2.2)

/-- Denominator clearing all the coordinates of the chosen maps on the basis. -/
def common (e : Basis (Fin m) ℚ L) := arrayDenominator (F.allEntries φ e)

theorem common_pos (e : Basis (Fin m) ℚ L) : 0 < F.common φ e :=
  arrayDenominator_pos _

theorem common_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p + 2) ^ 8) :
    (F.common φ e : ℝ) ≤ exp ((p + 2) ^ 109) := by
  have hb := arrayDenominator_le (F.allEntries φ e) (H := ⌊exp ((p + 2) ^ 106)⌋₊)
    (fun i => ((height_floor_exp _ _).mpr
      (F.probe_bound _ hp hm hF (transport_bound hp hφ i.1) i.2.1 i.2.2)).2)
  apply (Nat.cast_le.mpr hb).trans
  rw [Nat.cast_pow, Fintype.card_prod, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos _).le) _).trans
  rw [← exp_natCast_mul, exp_le_exp, show 109 = 3 + 106 by decide, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  have hk : (F.k : ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  rw [pow_succ, pow_two]
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    (by linarith) (by positivity) (by positivity)

theorem probe_grid (i : Bool) (j : Option (Fin F.k))
    {x : ℝ ⊗[ℚ] L} (hb : 0 < b)
    (hx : ∀ a, ∃ z : ℤ, (e.baseChange ℝ).repr x a = (z : ℝ) / b) :
    ∃ z : ℤ, realForm (F.probe (transport φ i) j) x = (z : ℝ) / (b * F.common φ e : ℕ) :=
  realForm_grid _ (fun a => ⟨_, clearedArray_cast (F.allEntries φ e) (i, j, a)⟩)
    hb (F.common_pos φ e) hx

end Frame

end Chowla.Subdirect
