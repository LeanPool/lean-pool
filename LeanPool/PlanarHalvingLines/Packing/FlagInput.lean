/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Packing
public import LeanPool.PlanarHalvingLines.SlopeTree

/-! # Bounds on point mass in the flag tree -/

@[expose] public section

noncomputable section


namespace Halving
namespace Packing

open Finset Process SlopeTree Flags

variable {C : Type}

open Classical in
theorem pt_mass_le (M : TreeModel) (π : Proc M.N M.Φ C)
    (hμ : π.μ = fun _ => 1 / (Fintype.card M.Φ : ℝ)) (hP : π.P = M.pt) (p : Fin M.N) :
    ∑ g ∈ univ.filter (fun g => π.P g = p), π.μ g ≤ 1 / M.F.c := by
  rw [hμ, hP, sum_const, nsmul_eq_mul]
  have hc : ((univ.filter fun g => M.pt g = p).card : ℝ) ≤ M.F.m := by
    by_cases hne : (univ.filter fun g => M.pt g = p).Nonempty
    · obtain ⟨f, hf⟩ := hne
      have hfp : M.pt f = p := (mem_filter.1 hf).2
      have h1 := fiber_card_le M.F f
      have e : (univ.filter fun g => M.pt g = p) =
          (univ.filter fun g : Fl M.F => ptF M.F g = ptF M.F f) := by
        ext g
        simp only [mem_filter, mem_univ, true_and]
        rw [← hfp]
        rfl
      rw [e]
      exact_mod_cast h1
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  rw [M.card_Φ, Nat.cast_mul]
  have hm : (0 : ℝ) < M.F.m := M.m_pos
  have hcpos : (0 : ℝ) < M.F.c := by exact_mod_cast M.F.c_pos
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hcpos]
  nlinarith

open Classical in
theorem ell_le_tree [DecidableEq C] (M : TreeModel) (π : Proc M.N M.Φ C)
    (hμ : π.μ = fun _ => 1 / (Fintype.card M.Φ : ℝ)) (n : ℕ) (g : M.Φ) :
    π.model.ell n g ≤ Real.logb 2 ((M.F.m : ℝ) * M.F.c) := by
  have h := ell_le (π := π) n g
  have e : π.μ g = 1 / (Fintype.card M.Φ : ℝ) := by rw [hμ]
  rw [e, one_div, Real.logb_inv, neg_neg, M.card_Φ, Nat.cast_mul] at h
  exact h

end Packing
end Halving
