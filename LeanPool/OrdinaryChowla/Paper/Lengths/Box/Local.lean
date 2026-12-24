/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Box.Group

/-! # A bound for the large group in terms of the short group -/

@[expose] public section
open OAI.Erdos3 Finset
open scoped BigOperators

namespace Chowla.Paper.Lengths.Box

variable {G K : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]

theorem average {j : ℕ} (hj : 2 ≤ j) (ρ : K → G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (w : K → ℂ) (hw : ∀ y, ‖w y‖ ≤ 1) (F : G → K → ℂ)
    (hF : ∀ x (t : Fin j → K), (∏ i, w (t i)) ≠ 0 →
      F x (∑ i, t i) = f (x + ∑ i, ρ (t i))) :
    ‖𝔼 y, w y‖ ^ j * gowersNorm j f ^ (2 ^ j) ≤ 𝔼 x, gowersNorm j (F x) := by
  let R (d : Fin j → G) (x : G) (t : Fin j → K) :=
    (∏ i, w (t i)) * ∏ ω, corner ρ f x d t ω
  have he : (𝔼 d, 𝔼 x, 𝔼 t, R d x t) = (𝔼 y, w y) ^ j * gowersMoment j f := by
    calc
      _ = 𝔼 d, 𝔼 t, 𝔼 x, R d x t := expect_congr rfl fun _ _ => expect_comm ..
      _ = 𝔼 t : Fin j → K, (∏ i, w (t i)) * gowersMoment j f := by
        rw [expect_comm]
        refine expect_congr rfl fun t _ => ?_
        simp only [R, ← mul_expect, move ρ f t]
      _ = _ := by
        rw [← expect_mul, expect_pi_product (κ := fun _ : Fin j => K) (fun _ => w)]
        simp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [gowersNorm_pow, ← norm_gowersMoment, ← norm_pow, ← norm_mul, ← he]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  refine expect_le univ_nonempty fun d _ => ?_
  exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x _ =>
    localBound hj ρ f hf w hw x d (F x) (hF x))

end Chowla.Paper.Lengths.Box
