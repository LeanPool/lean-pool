/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Average
public import LeanPool.OrdinaryChowla.Paths.Spread

/-! # Spreading the seeds after two sets of symmetric edge deletions -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finset ℕ} {X : α → ℝ}
  {Y Q σ t d β C e ε : ℝ} {E : Edges α} {S U W : Finset α} {V : ℕ → Finset α}

theorem spread_labels (h : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (hd : Design (1 / Y) (kernel Y P E) U W V t d σ β)
    (hmaj : Majorant (1 / Y) C ε (kernel Y P E))
    (hS : S ⊆ U) (hSm : σ * Y ≤ S.card)
    (Ds Dw : Finset (Arc α)) (B : Finset α) (he : ε ≤ e) (hσ : C * σ ≤ t / 2)
    (hs : 2 * (Ds.card : ℝ) < (β / 4) * (Y * (P.card : ℝ) ^ 2))
    (hw : 2 * (Dw.card : ℝ) ≤ e * (Y * (P.card : ℝ) ^ 2))
    (hb : 2 * (B.card : ℝ) ≤ e * Y) :
    ∃ (H : Edges α) (Z : Finset α), H ≤ remove E Dw ∧ Balanced H ∧ Z ⊆ V 4 ∧
      (∀ x ∈ Z, x ∉ B) ∧ (∀ ⦃x y p q⦄, (p, q) ∈ H x y → x ∈ Z ∧ y ∈ Z) ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20 * (2 / d) ^ 6) * e * (Y * (P.card : ℝ) ^ 2) ∧
      ∀ x ∈ Z, ∃ y, Paths.Reaches (kernel Y P (remove E Ds)) S 4 y ∧
        Paths.Reaches (kernel Y P (remove E Dw)) {y} 6 x := by
  have hY := h.ypos
  have hN : 0 < Y * (P.card : ℝ) ^ 2 := by positivity
  have bs := (h.sub (remove_le E Ds)).bounds (hsym.remove Ds) hP
  have bw := (h.sub (remove_le E Dw)).bounds (hsym.remove Dw) hP
  have hsl := (remove_edges hY hP E Ds).trans_lt ((div_lt_iff₀ hN).mpr hs)
  have hwl := (remove_edges hY hP E Dw).trans ((div_le_iff₀ hN).mpr hw)
  obtain ⟨R, _, hR, hr⟩ := hd.spread hmaj h.mass_bound bs bw
    (kernel_mono hY.le (remove_le _ _) P) (kernel_mono hY.le (remove_le _ _) P)
    hsl hwl he hσ hS ((mass_ge hY).mpr hSm)
  let Z := V 4 \ (R ∪ B)
  let H := induced (remove E Dw) (univ \ (R ∪ B))
  refine ⟨H, Z, induced_le _ _, (hsym.remove Dw).induced _, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · intro x hx hxB
    exact (mem_sdiff.mp hx).2 (mem_union_right _ hxB)
  · intro x y p q hp
    obtain ⟨hx, hy, hpq⟩ := mem_induced.mp hp
    have he' := ((mem_remove.mp hpq).1)
    have hv := hd.support x y ((kernel_pos hY hP).mpr ⟨_, he'⟩)
    exact ⟨mem_sdiff.mpr ⟨hv.1, (mem_sdiff.mp hx).2⟩, mem_sdiff.mpr ⟨hv.2, (mem_sdiff.mp hy).2⟩⟩
  · have hB : 2 * mass (1 / Y) B ≤ e := by
      rw [mass, one_div, inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ hY]
      exact hb
    have hsum : mass (1 / Y) (R ∪ B) ≤ mass (1 / Y) R + mass (1 / Y) B := by
      unfold mass
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le R B) (by positivity)
    have hcut := survivor_edges_loss bw (R ∪ B)
    rw [survivors, ← kernel_induced] at hcut
    have hcost : edges (1 / Y) (kernel Y P E) univ univ -
        edges (1 / Y) (kernel Y P H) univ univ ≤ (2 + 20 * (2 / d) ^ 6) * e := by
      unfold H
      linarith only [hB, hsum, hR, hcut, hwl]
    rwa [kernel_edges hY, kernel_edges hY, ← sub_div, div_le_iff₀ hN] at hcost
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  exact hr x (mem_sdiff.mpr ⟨hx, fun h => hn (mem_union_left _ h)⟩)

end
end Chowla.Lift
