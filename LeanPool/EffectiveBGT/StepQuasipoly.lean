/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.StepQuasipolyStatement
public import LeanPool.EffectiveBGT.StepQuasipolyGlobalStatement
public import LeanPool.EffectiveBGT.StepWindow
public import LeanPool.EffectiveBGT.QuasipolyBGT

/-! Quasipolynomial progression and subgroup structure with logarithmic class. -/

@[expose] public noncomputable section
namespace BGT
open Finset Root
open scoped Pointwise


open Classical in
theorem theorem11LogStep : Theorem11LogStep := by
  intro K _ k u G L A approx
  obtain ⟨lo, lim⟩ := quasi_scale k
  have h := approx.covered
  obtain ⟨X, _, cube, card, cov⟩ := approx.2.2
  obtain ⟨P, r, s, ne, sub, sz, cover, rk, sr, cls, wide⟩ :=
    window_step h lo lim cube cov (cube_count (K := K) card)
  exact ⟨P, r, s, ne, sub, sz A (fun _ hx =>
    Local.pad h (Local.letter hx h) (by decide) (by decide)), cover, rk, sr, cls, wide.normal⟩

open Classical in
theorem corollary12LogStep : Corollary12LogStep := by
  intro K _ k u G inst dec A one sym cover
  obtain ⟨lo, lim⟩ := quasi_scale k
  have h := global_covered one sym cover
  obtain ⟨Y, subY, card, covY⟩ := cover
  have cube : (Y : Set G) ⊆ (Global.total G).power A 3 := by rw [Global.power]; exact subY
  have cov₀ : (Global.total G).pair A A ⊆ (Global.total G).pair Y A := by
    rw [sq] at covY
    exact fun _ hx => mem_mul.mp (covY (mem_mul.mpr hx))
  obtain ⟨P, r, s, ne, sub, sz, ⟨X, xs, xc, cov⟩, rk, _, cls, w⟩ :=
    window_step h lo lim cube cov₀ (cube_count (K := K) card)
  rw [Global.power] at sub
  have inside : P ⊆ A ^ 4 := sub
  let U := Subgroup.closure (P : Set G)
  obtain ⟨I, hn, fin, sm, series, g, gen⟩ := w.series U rfl
  let : Group.IsNilpotent (U ⧸ I) := ⟨s, series⟩
  have large := sz A (fun _ hx => Local.pad h (Local.letter hx h) (by decide) (by decide))
  refine ⟨U, I, hn, P, fin, Global.virtually I inferInstance, sm, inside, rfl, large,
    ⟨X, xs, xc, fun _ hx => mem_mul.mpr (cov hx)⟩,
    ⟨inferInstance, (Nat.pow_le_pow_right (by decide)
      (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp series)).trans cls⟩,
    ⟨univ.image g,?_,?_⟩,?_⟩
  · exact card_image_le.trans (by simpa only [card_univ, Fintype.card_fin] using rk)
  · simpa only [coe_image, coe_univ, Set.image_univ] using gen
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  apply (cosets_mul U (P := P) Subgroup.subset_closure).trans
  apply sz
  rw [Global.power]
  have sub5 : A * P ⊆ A ^ 5 := by
    rw [pow_succ' A 4]
    exact mul_subset_mul (Subset.refl _) inside
  exact sub5.trans (pow_subset_pow_right one (by decide))

end BGT
