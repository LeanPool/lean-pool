/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lemma63.Lemma62Flags
public import LeanPool.PlanarHalvingLines.Lemma63.Defs

/-! # Fiber sums used in the segment estimate -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma63

open Finset Process LowerBound Rectangles

open Classical in
theorem sum_sub_filter {Φ : Type} (H : Finset Φ) (P : Φ → Prop) [DecidablePred P] (f : Φ → ℝ) :
    ∑ x : {ω // ω ∈ H} with P x.val, f x.val = ∑ ω ∈ H with P ω, f ω := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort H (fun ω => if P ω then f ω else 0)

open Classical in
theorem sum_fiber_filter {Ψ : Type} [Fintype Ψ] {n : ℕ} (cell : Ψ → Fin n) (ν : Ψ → ℝ)
    (P : Fin n → Prop) [DecidablePred P] :
    ∑ J ∈ univ.filter P, ∑ x with cell x = J, ν x = ∑ x with P (cell x), ν x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x => P (cell x)))
    (t := univ.filter P) (g := cell) (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩)]
  refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
  constructor
  · rintro rfl; exact ⟨hJ, rfl⟩
  · rintro ⟨-, h⟩; exact h

end Lemma63
end Halving

end
