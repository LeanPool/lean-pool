/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CYStep
public import LeanPool.LiYau.Form.GreenLocal

/-! # Dyadic approximation with uniformly bounded gradients -/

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
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel
variable {v : Lp ℝ 2 μ} (l : D.HasOperator (D.j a) v)
include l
variable (Y : h.HasCYBound d R C)
include Y

/-- The initial gradient threshold in the Cheng–Yau iteration. -/
def cyStart (H C M N r : ℝ) := 3*(M+H*r^2*N)*(C/(r/4))
/-- The upper threshold after summing the increments in the Cheng–Yau iteration. -/
def cyEnd (H C M N r : ℝ) := cyStart H C M N r + 96*H*C*N*r
/-- The radius at the indicated dyadic step of the Cheng–Yau iteration. -/
def cyScale (r : ℝ) (n : ℕ) := r*(1/2:ℝ)^n

omit K m l Y hc Dbl hC P in
theorem cyScale_bounds (hr : 0 < r) (n : ℕ) : 0 < cyScale r n ∧ cyScale r n ≤ r := by
  unfold cyScale
  exact ⟨by positivity,mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem cy_iterate (hr : 0 < r) (j : 3 * r ≤ R) (o : X) (p : 0 ≤ M) (q : 0 < N)
    (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M) (k : ∀ᵐ x ∂μ, |v x| ≤ N) (n : ℕ) :
    let H := correctionCost hc hC
    let s := cyScale r n
    ∃ w : F, (∀ φ, D.Test (ball o (s/2)) φ → D.energy w φ = D.energy a φ) ∧
      (∀ᵐ x ∂μ.restrict (ball o s), |D.j w x| ≤ H*s^2*N) ∧
      D.energy w w ≤ H*s^2*N^2 * (μ (ball o (2*s))).toReal ∧
      ∀ᵐ x ∂μ.restrict (ball o (s/4)),
        √(h.formGamma d (a-w) x) ≤ cyStart H C M N r + 96*H*C*N*(r-s) := by
  have b := correctionCost_pos hc hC
  induction n with
  | zero =>
    simp only [cyScale,pow_zero,mul_one,sub_self,mul_zero,add_zero]
    obtain ⟨w,e,u,g⟩ := K.green_local h d m hc Dbl hC P l hr j o q.le k
    refine ⟨w,e,u,g,h.cy_difference d Y hr (by linarith) (by positivity)
      (ae_restrict_of_ae i) (ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (half_le_self hr.le)) u) (fun φ hφ => (e φ hφ).symm)⟩
  | succ n ih =>
    rw [show cyScale r (n+1) = cyScale r n / 2 by unfold cyScale; rw [pow_succ];ring]
    obtain ⟨hs,u⟩ := cyScale_bounds hr n
    obtain ⟨w,e,g,_,z⟩ := ih
    obtain ⟨f,t,y,b'⟩ := K.green_local h d m hc Dbl hC P l (half_pos hs) (by linarith) o q.le k
    exact ⟨f,t,y,b',h.cy_step d hC Y hs (by linarith) b q g y e t z⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
