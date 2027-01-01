/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkHarmonic

/-! The projection theorem from a single absolute volume bound. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {P : Law G} {S : Finset G}
variable {L u m : ℕ}


/-- Exponent for the finite walk window used to construct the orbit model. -/
def walkWindowExponent : ℕ := 15000

/-- Exponent in the one-scale volume hypothesis for the orbit model. -/
def walkVolumeExponent : ℕ := walkWindowExponent + 1000

theorem decay_scale (hu : 1048576 ≤ u) (ul : u ≤ L)
    {c : ℕ} (bound : c ≤ L ^ u) :
    (c : ℝ) * ((2 * L ^ walkWindowExponent + 1 : ℕ) : ℝ) ^ 2 * L * 4 <
      Real.exp (((L ^ walkWindowExponent : ℕ) : ℝ) * (((L : ℝ) ^ 5000)⁻¹) ^ 2) := by
  have lp : 0 < L := by omega
  have lo : 1048576 ≤ (L : ℝ) := by exact_mod_cast hu.trans ul
  have one : 1 ≤ (L : ℝ) := by linarith
  have hi : (u : ℝ) ≤ L := by exact_mod_cast ul
  have c1 : (c : ℝ) ≤ (L : ℝ) ^ u := by exact_mod_cast bound
  push_cast
  have a : 2 * (L : ℝ) ^ walkWindowExponent + 1 ≤ (L : ℝ) ^ (walkWindowExponent + 1) := by
    rw [pow_succ]
    have b : 1 ≤ (L : ℝ) ^ walkWindowExponent := one_le_pow₀ one
    nlinarith only [lo, b]
  have e : (L : ℝ) ^ walkWindowExponent * (((L : ℝ) ^ 5000)⁻¹) ^ 2 = (L : ℝ) ^ 5000 := by
    field_simp; rfl
  rw [e]
  calc
    _ ≤ (L : ℝ) ^ u * ((L : ℝ) ^ (walkWindowExponent + 1)) ^ 2 * L * L := by gcongr; linarith
    _ = (L : ℝ) ^ (u + 30004) := by
      rw [show walkWindowExponent = 15000 from rfl, pow_add]
      ring
    _ ≤ Real.exp (L : ℝ) ^ (u + 30004) :=
      pow_le_pow_left₀ (by positivity) (le_trans (le_add_of_nonneg_right zero_le_one)
        (Real.add_one_le_exp _)) _
    _ = Real.exp (((u + 30004 : ℕ) : ℝ) * L) := (Real.exp_natCast_mul _ _).symm
    _ < _ := by
      rw [Real.exp_lt_exp]
      push_cast
      have z : (u : ℝ) + 30004 < (L : ℝ) ^ 2 := by nlinarith
      exact (mul_lt_mul_of_pos_right z (show 0 < (L : ℝ) by positivity)).trans_le
        ((pow_succ _ 2).symm.le.trans (pow_le_pow_right₀ one (by decide)))

theorem law_slice (hm : 0 < m) (eL : L = 2 ^ m) (hu : 1048576 ≤ u) (ul : u ≤ L)
    (unit : 1 ∈ P.dom) (inv : ∀ s ∈ P.dom, s⁻¹ ∈ P.dom) (sym : P.Symm)
    (inf : Infinite (Subgroup.closure (P.dom : Set G))) (ctrl : P.Controls L)
    (vol : (P.dom ^ (L ^ walkVolumeExponent)).card ≤ L ^ u) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (O : Orbit P ι (L ^ entropyEndpointExponent) L (((L : ℝ) ^ 5000)⁻¹)),
        Nonempty (Slice O (u ^ 6) (((L : ℝ) ^ 200)⁻¹)) := by
  have lp : 0 < L := by omega
  have a : 16 * L ^ walkWindowExponent ≤ L ^ walkVolumeExponent := by
    calc
      _ ≤ L * L ^ walkWindowExponent := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (walkWindowExponent + 1) := (pow_succ' _ walkWindowExponent).symm
      _ ≤ _ := Nat.pow_le_pow_right lp (by decide)
  obtain ⟨W⟩ := window_exists (P := P) (r := L ^ walkWindowExponent) unit inv (by positivity)
  have bd : Fintype.card ↥(P.dom ^ (16 * L ^ walkWindowExponent)) ≤ L ^ u := by
    rw [Fintype.card_coe]
    exact (card_le_card (pow_subset_pow_right unit a)).trans vol
  obtain ⟨O⟩ := W.orbit_of_window ctrl (by exact_mod_cast lp) sym inf (by positivity)
    (decay_scale hu ul bd) (N := L ^ entropyEndpointExponent) (by positivity)
    (Nat.pow_le_pow_right lp (by decide : entropyEndpointExponent ≤ walkWindowExponent))
  exact ⟨_, _, _, O, small_slice hm eL hu ul sym ((card_le_card (pow_subset_pow_right unit
    (Nat.pow_le_pow_right lp (by decide : entropyEndpointExponent ≤ walkVolumeExponent)))).trans
        vol) ctrl O⟩

theorem uniform_slice (hm : 0 < m) (eL : L = 2 ^ m) (hu : 1048576 ≤ u) (ul : u ≤ L)
    (unit : 1 ∈ S) (inv : ∀ s ∈ S, s⁻¹ ∈ S)
    (inf : Infinite (Subgroup.closure (S : Set G))) (small : S.card ≤ L)
    (vol : (S ^ (L ^ walkVolumeExponent)).card ≤ L ^ u) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (O : Orbit (Law.uniform S ⟨_, unit⟩) ι (L ^ entropyEndpointExponent) L (((L : ℝ) ^ 5000)⁻¹)),
        Nonempty (Slice O (u ^ 6) (((L : ℝ) ^ 200)⁻¹)) :=
  law_slice hm eL hu ul unit inv (Law.uniform_symm _ inv) inf
    (Law.controls_uniform _ (by exact_mod_cast small)) vol

end BGT.Walks
