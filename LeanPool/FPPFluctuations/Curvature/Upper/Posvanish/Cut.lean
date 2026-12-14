/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk

/-! Integer cuts and conversion from adapted coordinates to connector cells. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Filter
open scoped Topology

theorem upper_posvanish_cut_limits (n : ℕ → ℕ) (hn₁ : ∀ j, 1 ≤ n j)
    (hn : Tendsto n atTop atTop) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    let s (j : ℕ) := ⌊τ * n j⌋₊
    let N (j : ℕ) := n j - 2 * s j
    (∀ j, s j + N j + s j = n j) ∧
    (∀ᶠ j in atTop, τ / 2 ≤ (s j : ℝ) / n j ∧ (s j : ℝ) / n j ≤ τ) ∧
    Tendsto (fun j => (N j : ℝ) / n j) atTop (𝓝 (1 - 2 * τ)) := by
  dsimp only
  let s (j : ℕ) := ⌊τ * n j⌋₊
  let N (j : ℕ) := n j - 2 * s j
  have hn₀ (j : ℕ) : 0 < (n j : ℝ) :=
    Nat.cast_pos.mpr (zero_lt_one.trans_le (hn₁ j))
  have hlo (j : ℕ) : τ * n j - 1 ≤ s j := by
    have h := Nat.lt_floor_add_one (τ * n j)
    linarith only [h]
  have hhi (j : ℕ) : (s j : ℝ) ≤ τ * n j :=
    Nat.floor_le (mul_nonneg hτ.le (hn₀ j).le)
  have hsum (j : ℕ) : s j + N j + s j = n j := by
    have h2 : (2 : ℝ) * s j ≤ n j := by nlinarith only [hhi j, hτ', hn₀ j]
    have h2' : 2 * s j ≤ n j := by exact_mod_cast h2
    dsimp only [N]
    omega
  have hreal (j : ℕ) : (N j : ℝ) = n j - 2 * s j := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (hsum j)
    push_cast at h
    linarith only [h]
  have hnt : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  refine ⟨hsum, ?_, ?_⟩
  · filter_upwards [hnt.eventually_ge_atTop (2 / τ)] with j hj
    have hj' := (div_le_iff₀ hτ).1 hj
    exact ⟨(le_div_iff₀ (hn₀ j)).2 (by nlinarith only [hj', hlo j]),
      (div_le_iff₀ (hn₀ j)).2 (hhi j)⟩
  · have hinv := hnt.inv_tendsto_atTop
    have hl : Tendsto (fun j => (s j : ℝ) / n j) atTop (𝓝 τ) := by
      have hh : Tendsto (fun j => τ - (n j : ℝ)⁻¹) atTop (𝓝 τ) := by
        simpa only [sub_zero, Pi.inv_apply] using tendsto_const_nhds.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
      · intro j
        apply (le_div_iff₀ (hn₀ j)).mpr
        rw [sub_mul, inv_mul_cancel₀ (hn₀ j).ne']
        exact hlo j
      · exact fun j => (div_le_iff₀ (hn₀ j)).2 (hhi j)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hl :
      Tendsto (fun j => 2 * ((s j : ℝ) / n j)) atTop (𝓝 (2 * τ)))
    refine hlim.congr fun j => ?_
    rw [hreal, sub_div, div_self (hn₀ j).ne', mul_div_assoc]

theorem upper_posvanish_cell_coordinates (σ : ℤ) (hs : |σ| ≤ 1) {n t w : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hΛ : 0 < 1 + (σ : ℝ) * t) (q : Vertex 1) :
    let l := (corColumn σ q : ℝ)
    let L := 1 + (σ : ℝ) * t
    let a := l / (L * n)
    let X := ((q.2 0 : ℝ) - t * l / L) / (w / L)
    scCoordY t w q = X ∧ |scCoordR n q - a| ≤ (w / L / n) * |X| := by
  dsimp only
  let L := 1 + (σ : ℝ) * t
  let l := (corColumn σ q : ℝ)
  let Y := (q.2 0 : ℝ) - t * l / L
  have hl : l = (q.1 : ℝ) + (σ : ℝ) * (q.2 0 : ℝ) := by
    simp only [l, corColumn, Int.cast_add, Int.cast_mul]
  have hY : ((q.2 0 : ℝ) - t * (q.1 : ℝ)) / w = Y / (w / L) := by
    rw [div_div_eq_mul_div]
    congr 1
    dsimp only [Y]
    rw [hl, sub_mul, div_mul_cancel₀ _ (show L ≠ 0 from hΛ.ne')]
    dsimp only [L]
    ring
  refine ⟨hY, ?_⟩
  have hR : scCoordR n q - l / (L * n) = -(σ : ℝ) * Y / n := by
    dsimp only [scCoordR, Y]
    rw [hl]
    dsimp only [L] at hΛ ⊢
    field_simp [hΛ.ne', hw.ne', hn.ne']
    ring
  have hσ : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hs
  change |scCoordR n q - l / (L * n)| ≤ (w / L / n) * |Y / (w / L)|
  rw [hR, abs_div, abs_of_pos hn, abs_mul, abs_neg, abs_div, abs_of_pos (div_pos hw hΛ)]
  rw [div_mul_eq_mul_div]
  rw [mul_comm (w / L), div_mul_cancel₀ _ (div_pos hw hΛ).ne']
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg Y) hσ) hn.le

theorem upper_posvanish_column_sub (σ : ℤ) (p q : Vertex 1) :
    corColumn σ (p - q) = corColumn σ p - corColumn σ q := by
  simp only [corColumn, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

theorem upper_posvanish_column_add (σ : ℤ) (p q : Vertex 1) :
    corColumn σ (p + q) = corColumn σ p + corColumn σ q := by
  simp only [corColumn, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

theorem upper_posvanish_cut_cells (σ : ℤ) (hs : |σ| ≤ 1) (n s N : ℕ) {t w : ℝ} (y m i k : ℤ)
    (hn : 0 < (n : ℝ)) (hw : 0 < w) (hΛ : 0 < 1 + (σ : ℝ) * t)
    (hy : t * n = y) (hsum : (s : ℤ) + N + s = corColumn σ (vtx n y)) :
    let L := 1 + (σ : ℝ) * t
    let W := w / L
    let a := (s : ℝ) / (L * n)
    let o := corVtx σ s m
    let u := o + corVtx σ 0 i
    let v := o + corVtx σ N k - vtx n y
    let X := (i : ℝ) / W + ((m : ℝ) - t * s / L) / W
    let Y := ((k : ℝ) - t * N / L) / W + ((m : ℝ) - t * s / L) / W
    scCoordY t w u = X ∧ scCoordY t w v = Y ∧
      |scCoordR n u - a| ≤ (W / n) * |X| ∧ |(-1 : ℝ) * scCoordR n v - a| ≤ (W / n) * |Y| := by
  intro L W a o u v X Y
  have hu : corColumn σ u = s := by
    simp only [u, o, upper_posvanish_column_add, corColumn_corVtx, add_zero]
  have hv : corColumn σ v = -(s : ℤ) := by
    simp only [v, o, upper_posvanish_column_sub, upper_posvanish_column_add, corColumn_corVtx,
      ← hsum]
    ring
  obtain ⟨huY, huR⟩ := upper_posvanish_cell_coordinates σ hs hn hw hΛ u
  obtain ⟨hvY, hvR⟩ := upper_posvanish_cell_coordinates σ hs hn hw hΛ v
  rw [hu, Int.cast_natCast] at huY huR
  rw [hv, Int.cast_neg, Int.cast_natCast] at hvY hvR
  have huX : ((u.2 0 : ℝ) - t * s / L) / W = X := by
    simp only [u, o, Prod.snd_add, Pi.add_apply, corVtx_height, Int.cast_add, X, ← add_div]
    ring
  have hvX : ((v.2 0 : ℝ) - t * -(s : ℝ) / L) / W = Y := by
    have hsr : (s : ℝ) + N + s = L * n := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) hsum
      simp only [corColumn, vtx, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
      unfold L
      nlinarith only [hh, hy, congrArg (fun z : ℝ => (σ : ℝ) * z) hy]
    simp only [v, o, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, corVtx_height, vtx,
      Int.cast_add, Int.cast_sub, Y, ← add_div]
    congr 1
    have hp := congrArg (fun z : ℝ => t * z / L) hsr
    rw [show t * (L * n) / L = t * n by rw [show t * (L * n) = (t * n) * L by ring,
      mul_div_cancel_right₀ _ (show L ≠ 0 from hΛ.ne')]] at hp
    rw [← hy]
    linear_combination hp
  change scCoordY t w u = ((u.2 0 : ℝ) - t * s / L) / W at huY
  change scCoordY t w v = ((v.2 0 : ℝ) - t * -(s : ℝ) / L) / W at hvY
  change |scCoordR n u - a| ≤ (W / n) * |((u.2 0 : ℝ) - t * s / L) / W| at huR
  change |scCoordR n v - -(s : ℝ) / (L * n)| ≤
    (W / n) * |((v.2 0 : ℝ) - t * -(s : ℝ) / L) / W| at hvR
  rw [huX] at huY huR
  rw [hvX] at hvY hvR
  rw [neg_one_mul, show -scCoordR n v - a = -(scCoordR n v - -(s : ℝ) / (L * n)) by
    rw [neg_div]; dsimp only [a]; ring, abs_neg]
  exact ⟨huY, hvY, huR, hvR⟩

end FPPCurvature
