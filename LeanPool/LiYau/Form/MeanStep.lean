/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanError
public import LeanPool.LiYau.Form.MeanPair
public import LeanPool.LiYau.Form.CutDerivative
public import LeanPool.LiYau.Form.CutInner

/-! # The short backward estimate for one Harnack step -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel


variable {r a b s t : ℝ} {o x : X} {U : Set X} {f : ℝ → F} {v : ℝ → X → ℝ}

/-- The comparison constant for one mean step, combining the row height and cutoff error. -/
def meanCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  wbeHeight hc hC * c / meanLevel hc hC + meanError hc hC / meanLevel hc hC / 2

omit K m hc Dbl hC W hR in
theorem meanCost_pos (hc : 1 ≤ c) (hC : 0 ≤ C) : 0 < meanCost hc hC := by
  have H := wbeHeight_pos hc hC
  have E := meanError_nonneg hc hC
  have L := meanLevel_pos hc hC
  unfold meanCost
  positivity

theorem wbe_mean_step (hr : 0 < r) (j : meanWidth hc hC * r ≤ R)
    (ht : r ^ 2 ≤ b - a) (u : b - a ≤ 3 * r ^ 2) (i : dist x o ≤ r)
    (q : D.SmoothPatch (Icc (a - r ^ 2 / 2) b) U f) (op : IsOpen U)
    (k : closedBall o (meanWidth hc hC * r) ⊆ U)
    (e : D.Matches U (f b) (v b)) (cx : ContinuousAt (v b) x)
    {χ g : X → ℝ} (Q : h.SpatialCut d o (r / 2) M χ g) (y : tsupport χ ⊆ ball o r)
    (l : ∀ᵐ y ∂μ, |g y| ≤ wbeCutConstant c C / r ^ 2)
    (z : ∀ᵐ y ∂μ, √(h.localGamma d χ y) ≤ wbeCutSlope c C / r)
    {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (E : ∀ w, ⇑(B w) =ᵐ[μ] fun x => χ x * w x)
    (st : a < t) (te : t - a ≤ r ^ 2 / 2) :
    inner ℝ (D.j (f a)) (B (K.row (t-a) o)) ≤ meanCost hc hC * v b x := by
  have H := meanWidth_le hc hC
  have W4 : 4*r ≤ meanWidth hc hC*r := by gcongr
  have j' : r ≤ R := by linarith
  have S : tsupport χ ⊆ U := y.trans (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans k))
  let a₀ := a-r^2/2
  have h₀ : a₀ < a := sub_lt_self _ (by positivity)
  have f₀ : t-a₀ ≤ r^2 := by unfold a₀; linarith
  have p₀ : r^2/2 ≤ t-a₀ := by unfold a₀; linarith
  have p' := sub_pos.mpr (h₀.trans st)
  have L := wbeHeight_pos hc hC
  have C₀ := K.wbe_mean_pair h d m hc Dbl hC W hR hr j (s:=a₀) le_rfl
    (by unfold a₀; nlinarith) (by unfold a₀; nlinarith) i q op k e cx
    (w:=B (K.row (t-a₀) o)) (A:=wbeHeight hc hC*c) (by positivity) (by
      filter_upwards [E (K.row (t-a₀) o),K.row_ae p' o] with w hw hw'
      rw [hw,hw',abs_of_nonneg (mul_nonneg (Q.range w).1 (K.pos _ p' o w).le)]
      exact ⟨(mul_le_of_le_one_left (K.pos _ p' o w).le (Q.range w).2).trans
        (K.wbe_mean_start h d m hc Dbl hC W hR hr j' p₀ f₀ o w),
        fun hw => by rw [image_eq_zero_of_notMem_tsupport (mt (@y _) hw),zero_mul]⟩)
  have A := meanError_nonneg hc hC
  have D₀ := one_sided_mvt (g:=fun s => inner ℝ (D.j (f s)) (B (K.row (t-s) o)))
    h₀ (meanError hc hC / r^2 / meanLevel hc hC * v b x) (by
      intro s hs
      have s₀ : a-r^2/2 ≤ s := hs.1
      have s₁ := hs.2
      have s₂ := s₁.trans_lt st
      obtain ⟨w,hw,dw⟩ := K.cut_derivative h d Q (K.rowBound_wbe h d m hc Dbl hC W hR)
        E q S ⟨s₀,by nlinarith⟩ s₂ o
      exact ⟨_,dw,K.wbe_mean_pair h d m hc Dbl hC W hR hr j s₀ (by linarith)
        (by nlinarith) i q op k e cx (by positivity)
        (K.wbe_mean_error h d m hc Dbl hC W hR hr j' (sub_pos.mpr s₂)
          (by linarith) Q y l z hw)⟩)
  refine (sub_le_iff_le_add.mp D₀).trans ((add_le_add le_rfl C₀).trans_eq ?_)
  unfold meanCost a₀
  field_simp
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
