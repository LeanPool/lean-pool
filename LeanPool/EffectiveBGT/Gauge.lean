/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Displacement
public import Mathlib.Algebra.Order.Star.Real

/-! # Gauge in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- The set of squared displacement ratios from all extending permutations, with zero included. -/
def rates (P : Matrix (Window L A) (Window L A) ℝ) (g : G) : Set ℝ :=
  {b | b = 0 ∨ ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
    ∃ x, b = normSq (delta σ (P *ᵥ x)) / normSq x}

open Classical in
/-- The displacement gauge obtained as the square root of the supremum of squared ratios. -/
def gauge (P : Matrix (Window L A) (Window L A) ℝ) (g : G) : ℝ :=
  Real.sqrt (sSup (rates P g))

variable {P : Matrix (Window L A) (Window L A) ℝ}
open Classical in
theorem gauge_nonneg (P : Matrix (Window L A) (Window L A) ℝ) (g : G) :
    0 ≤ gauge P g := Real.sqrt_nonneg _

open Classical in
theorem gauge_le {a : ℝ} (ha : 0 ≤ a)
    (b : ∀ τ : Equiv.Perm (Window L A), Extends g τ → OpSq ((1 - shift τ) * P) (a ^ 2)) :
    gauge P g ≤ a := by
  refine Real.sqrt_le_iff.mpr ⟨ha, csSup_le ⟨0, Or.inl rfl⟩ ?_⟩
  rintro _ (rfl | ⟨τ, ext, x, rfl⟩)
  · exact sq_nonneg _
  rcases (normSq_nonneg x).eq_or_lt with z|p
  · rw [← z, div_zero]; exact sq_nonneg _
  exact (div_le_iff₀ p).mpr (op_delta.mp (b τ ext) x)

open Classical in
theorem gauge_bound (ext : Extends g σ) :
    OpSq ((1 - shift σ) * P) ((gauge P g) ^ 2) := by
  have bound : BddAbove (rates P g) := by
    refine ⟨4 * mass P,?_⟩
    rintro _ (rfl | ⟨τ, _, x, rfl⟩)
    · unfold mass; positivity
    rcases (normSq_nonneg x).eq_or_lt with z|p
    · rw [← z, div_zero]; unfold mass; positivity
    rw [div_le_iff₀ p, mul_assoc]
    exact (norm_delta τ _).trans (mul_le_mul_of_nonneg_left (op_of_mass le_rfl x) (by norm_num))
  rw [op_delta, gauge, Real.sq_sqrt (le_csSup bound (show 0 ∈ rates P g from .inl rfl))]
  intro x
  rcases (normSq_nonneg x).eq_or_lt with z|p
  · rw [← z, mul_zero]
    have b := op_of_mass (M := P) le_rfl x
    rw [← z, mul_zero] at b
    exact (norm_delta σ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) b)
  exact (div_le_iff₀ p).mp (le_csSup bound (.inr ⟨σ, ext, x, rfl⟩))

open Classical in
theorem gauge_op (ext : Extends g σ) {a : ℝ} (b : gauge P g ≤ a) :
    OpSq ((1 - shift σ) * P) (a ^ 2) :=
  (gauge_bound ext).mono (pow_le_pow_left₀ (gauge_nonneg _ _) b _)

variable (h : L.Covered K A) (supp : ∀ x, Supported 36 (P *ᵥ x))
include h supp

open Classical in
theorem gauge_of_op (ext : Extends g σ) {a : ℝ} (ha : 0 ≤ a)
    (op : OpSq ((1 - shift σ) * P) (a ^ 2)) : gauge P g ≤ a := by
  apply gauge_le ha
  intro τ et
  rw [op_delta]
  intro x
  have e : delta τ (P *ᵥ x) = delta σ (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (supp x i nz) (n := 60) (by decide) (by decide)
    exact Subtype.ext (L.unique (et i hi) (ext i hi))
  rw [e]
  exact op_delta.mp op x

open Classical in
theorem gauge_zero : gauge P L.e = 0 := by
  refine le_antisymm (gauge_of_op h supp (σ := 1) (fun _ _ => L.left _) le_rfl ?_)
    (gauge_nonneg _ _)
  rw [op_delta]
  intro x
  simp [normSq, delta, pull_end]

open Classical in
theorem gauge_add {x y z : G} (hx : x ∈ L.power A 12) (hy : y ∈ L.power A 12)
    (m : L.mul x y z) : gauge P z ≤ gauge P x + gauge P y := by
  obtain ⟨π, ep⟩ := extend_shift h hx
  obtain ⟨τ, et⟩ := extend_shift h hy
  have a := gauge_nonneg P x
  have b := gauge_nonneg P y
  exact gauge_le (add_nonneg a b) fun _ ez =>
    displacement_mul h supp hy ep et ez m a b (gauge_bound ep) (gauge_bound et)

open Classical in
theorem gauge_inv_le (hg : g ∈ L.power A 12) : gauge P (L.inv g) ≤ gauge P g := by
  obtain ⟨τ, et⟩ := extend_shift h hg
  apply gauge_le (gauge_nonneg P g)
  intro π ep
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta τ.symm (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have q := ep _ (pad h hi (by decide) (by decide))
    have s := et _ (pad h (joined h (inverse_power h hg (by decide)) hi (by decide) q) (by decide)
        (by decide))
    exact (Equiv.eq_symm_apply _).mpr (Subtype.ext (L.assoc (L.rightInv g) q (L.left _) s).symm)
  rw [eq]
  refine le_trans (le_of_eq ?_) (op_delta.mp (gauge_bound et) x)
  unfold normSq
  rw [← Equiv.sum_comp τ (fun i => (delta τ (P *ᵥ x) i) ^ 2)]
  apply sum_congr rfl
  intro i _
  simp [delta, sub_sq_comm]

open Classical in
theorem gauge_inv (hg : g ∈ L.power A 12) : gauge P (L.inv g) = gauge P g := by
  have e := gauge_inv_le h supp (inverse_power h hg (by decide))
  rw [inverse_of_left (L.rightInv g)] at e
  exact le_antisymm (gauge_inv_le h supp hg) e

end BGT.Local.Paths
