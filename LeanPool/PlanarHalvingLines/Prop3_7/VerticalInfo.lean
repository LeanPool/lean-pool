/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7

/-! # Conditional averages and vertical information -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem vInfo_eq_vl (π : Proc N Φ C) (l : ℕ) (g : Φ) : HorizInfo.vInfo π l g = π.model.vl l g := by
  unfold HorizInfo.vInfo Rectangles.SegModel.vl Rectangles.Filt.info Rectangles.Filt.cond
      Rectangles.Filt.am
    Rectangles.atomMass Rectangles.massOf
  congr 1
  congr 1
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext g'
    simp only [mem_filter, mem_univ, true_and]
    exact (π.obs32_eq l g' g).symm
  · refine sum_congr ?_ fun _ _ => rfl
    ext g'
    simp only [mem_filter, mem_univ, true_and]
    exact (π.obs31_eq l g' g).symm

open Classical in
theorem Ev_eq_avg {Θ : Type} [Fintype Θ] (pθ : Θ → ℝ) (π : Θ → Proc N Φ C) (n : ℕ) :
    HorizInfo.Ev pθ π n = Packing.avg pθ (fun θ => Packing.Ev (π θ) n) := by
  unfold HorizInfo.Ev Packing.avg Packing.Ev Packing.Ex Rectangles.SegModel.v
  exact sum_congr rfl fun θ _ => congrArg (pθ θ * ·) (sum_congr rfl fun g _ =>
    congrArg ((π θ).μ g * ·) (sum_congr rfl fun l _ => vInfo_eq_vl (π θ) l g))

open Classical in
theorem Ev_le {Θ : Type} [Fintype Θ] {pθ : Θ → ℝ} {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ}
    {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (hw : ∀ θ, 0 ≤ pθ θ) (hw1 : ∑ θ, pθ θ = 1)
    (H : Packing.HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (C7 W : ℝ) (hC7 : 0 ≤ C7) (hW : 0 ≤ W)
    (hDsel : Packing.avg pθ (fun θ => Packing.Dsel (π θ) n) ≤ C7 * W)
    (hrest : (d - 1 / q) * (a0 * L + epsC43) + Packing.errorEq56 Pa.b0 n +
      Packing.errB q Cq Cv C8 n + Packing.errorEq57 d E52 ellMax s x epsC43 ≤ W) :
    HorizInfo.Ev pθ π n ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1) * W := by
  rw [Ev_eq_avg]
  have h3 := Packing.eq5_9 hw hw1 H R hR C7 W hC7 hW hDsel
  have hz : 0 ≤ Packing.avg pθ (fun θ => Packing.Ez (π θ) n) :=
    Packing.avg_nonneg hw fun θ => Packing.Ez_nonneg (π := π θ) n
  have hβ : 0 < 1 - d := by linarith [H.hd1]
  have hK : 0 ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) := by positivity
  have hb : Pa.Cc * W + (d - 1 / q) * (a0 * L + epsC43) + Packing.errorEq56 Pa.b0 n +
      Packing.errB q Cq Cv C8 n + Packing.errorEq57 d E52 ellMax s x epsC43 ≤ (Pa.Cc + 1) * W := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left hb hK
  calc Packing.avg pθ (fun θ => Packing.Ev (π θ) n)
      ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc * W + (d - 1 / q) * (a0 * L + epsC43) +
          Packing.errorEq56 Pa.b0 n + Packing.errB q Cq Cv C8 n +
          Packing.errorEq57 d E52 ellMax s x epsC43) := by linarith
    _ ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) * ((Pa.Cc + 1) * W) := h4
    _ = (1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1) * W := by ring

end Prop37
end Halving
