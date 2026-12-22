/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process.RandomChoices
public import LeanPool.PlanarHalvingLines.Lemma6_1

/-! # Boundary estimates for the random choices of Lemma 6.1 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Choices

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem Bflag_le_bnd (π : Proc N Φ C) (hH : π.Hyp) {nd Jt : ℕ} (hnd : nd ≤ Jt) (l : ℕ) (g : Φ)
    (hδ : 0 < π.δK) (hC : 0 ≤ π.Cc) :
    Lemma61.Bflag π hH nd l g ≤ bnd π (2 / π.A) Jt l g := by
  have hD : 0 ≤ π.Dsc l g := by unfold Proc.Dsc Proc.scale; exact (Rectangles.Dh_pos hδ _).le
  have hg := Proc.good_of_flag hH l g
  have hm := tree_mass_eq π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g) hg
  have hnn : ∀ j, 0 ≤ Boundary.countedTrunc (σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g))
      π.Cc (π.Dsc l g) (2 / π.A) (gshift π l (π.hist l g))
      (zN π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) j := fun j =>
    countedTrunc_nonneg (σN_mono π _ _ _ _ _) (σN_nonneg π _ _ _ _ _) hC hD _ _ j
  unfold Lemma61.Bflag bnd Bterm
  refine le_trans (sum_le_sum fun j _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hnd) fun j _ _ => hnn j)
  set T := Proc.treeOf hH l g
  set x := Proc.ptOf hH l g
  have hmj : ∀ i, T.mass i x = σN π (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g)
      (Boundary.cell (gshift π l (π.hist l g)) i (zN π l (π.hist l g) (π.cOf l g) (π.vOf l g)
          (π.P g))) :=
    fun i => hm i x
  by_cases hc : (2 : ℝ) ^ (-π.Dsc l g) ≤ T.mass j x ∧ Lemma61.nearMid π l g j
  · rw [ite_eq_left hc]
    have hnear : Boundary.NearBdry (2 / π.A) (gshift π l (π.hist l g)) j
        (zN π l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)) := by
      apply nearBdry_of_ycell π l _ _ _ j (π.P g) (π.rootW_pos hg) (π.rootH_pos hg)
      have h2 := hc.2
      unfold Lemma61.nearMid at h2
      rw [show 2 / π.A * (π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j) =
        2 * (π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j) / π.A by ring]
      exact h2
    have hgs : gshift π l (π.hist l g) =
        nshift (π.J + 1) (svec ((π.θ l (π.hist l g)).1, (π.θ l (π.hist l g)).2.1)) := rfl
    unfold Boundary.countedTrunc
    rw [← hgs, ← hmj j, ite_eq_left ⟨hc.1, hnear⟩]
    unfold Boundary.truncInfo
    rw [← hmj j, ← hmj (j + 1)]
    by_cases h0 : T.mass (j + 1) x = 0
    · rw [ite_eq_left h0, h0, zero_div, Real.logb_zero, neg_zero]
      exact min_le_right _ _
    · rw [ite_eq_right h0, ← Real.logb_inv, inv_div]
  · rw [ite_eq_right hc]
    exact hnn j

variable (I : Input N Φ C) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L]

open Classical in
theorem hbd_L61 (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC : 0 ≤ Pa.Cc) (hJt : Jt ≤ Pa.J)
    (hA : 4 ≤ Pa.A) (i : Fin m) (hκ : κs i = 2 / Pa.A) {nd n : ℕ} (hnd : nd ≤ Jt) (hn : n ≤ L)
    (hH : ∀ ω, (choiceFam I Pa L ω).Hyp) :
    Packing.avg (wθ L Pa.δK) (fun ω => Lemma61.Ebdry (choiceFam I Pa L ω) (hH ω) nd n) ≤
      (m * Kgrid (κs i) Pa.Cc Jt Pa.J) *
        Packing.avg (wθ L Pa.δK) (fun ω => Packing.Dsel (choiceFam I Pa L ω) n) := by
  have hA0 : 0 < Pa.A := by linarith
  have hκ0 : 0 < κs i := by rw [hκ]; positivity
  have hκ1 : κs i ≤ 1 / 2 := by
    rw [hκ, div_le_iff₀ hA0]; linarith
  refine le_trans ?_ (bnd_total I Pa κs Jt L hδ hR hC hJt i hκ0 hκ1 hn)
  refine Packing.avg_mono (fun ω => wθ_nonneg hδ hR ω) fun ω => ?_
  unfold Lemma61.Ebdry
  refine Packing.Ex_mono _ fun g => sum_le_sum fun l _ => ?_
  by_cases hs : (choiceFam I Pa L ω).selected l g
  · rw [ite_eq_left hs, ite_eq_left hs, hκ]
    exact Bflag_le_bnd (choiceFam I Pa L ω) (hH ω) hnd l g hδ hC
  · rw [ite_eq_right hs, ite_eq_right hs]

end Choices
end Halving
