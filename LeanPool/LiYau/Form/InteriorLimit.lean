/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEInterior
public import LeanPool.LiYau.Form.PoissonWarm

/-! # Interior estimates by approximation in the form norm -/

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


theorem wbe_interior_limit {r : ℝ} {o : X} (hr : 0 < r) (j : r ≤ R)
    {u v : X → ℝ} (l : D.Laplacian u v)
    (k : ∀ᵐ x ∂μ, x ∉ ball o r → v x = 0)
    (a : 0 ≤ M) (b : 0 ≤ N) (f : ∀ x, |u x| ≤ M)
    (g : ∀ᵐ x ∂μ, x ∈ ball o (r / 2) → |v x| ≤ N) :
    ∀ᵐ x ∂μ, x ∈ ball o (r/8) →
      √(h.localGamma d u x) ≤ interiorCost c C * (M+(r/4)^2*N)/(r/4) := by
  obtain ⟨w,z,e,i,_⟩ := id l
  obtain ⟨B,hB,q⟩ := K.wbe_warm_source h d m hc Dbl hC W hR hr j
    ((Lp.memLp z).ae_eq i) k b g
  obtain ⟨ε,pos,lim,ae⟩ := K.gamma_heat_approx d e
  have aux (n : ℕ) : ∀ᵐ x ∂μ, ε n ≤ r^2 → x ∈ ball o (r/8) →
      √(h.localGamma d (fun x => ∫ y, p (ε n) x y * u y ∂μ) x) ≤
        interiorCost c C * (M+(r/4)^2*(N+B*ε n))/(r/4) := by
    by_cases hn : ε n ≤ r^2
    · obtain ⟨⟨L,hL,hz⟩,s⟩ := q _ (pos n) hn
      have t := K.pair_bound ((Lp.memLp _).ae_eq e) f (pos n)
      have r4 : 0 < r/4 := by positivity
      have pn := pos n
      have w' := K.wbe_interior h d m hc Dbl hC W hR (o:=o) r4 (by linarith)
        ⟨K.laplacian_heat l pn,⟨M,t⟩,L,hL,Eventually.of_forall hz⟩
        (K.pair_continuous pn e).measurable (K.pair_continuous pn i).measurable
        (M:=M+(r/4)^2*(N+B*ε n)) (by positivity)
        (fun x _ => (t x).trans (le_add_of_nonneg_right (by positivity)))
        (Eventually.of_forall fun x hx => (s x hx).trans (by
          rw [le_div_iff₀ (by positivity),mul_comm]
          exact le_add_of_nonneg_left a))
      rw [show r/4/2 = r/8 by ring] at w'
      exact w'.mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h' => (hn h').elim
  filter_upwards [ae,ae_all_iff.mpr aux] with x hx hy hxo
  have lim' : Tendsto (fun n => interiorCost c C * (M+(r/4)^2*(N+B*ε n))/(r/4))
      atTop (𝓝 (interiorCost c C * (M+(r/4)^2*(N+B*0))/(r/4))) := by
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul lim))))).div_const _
  simp only [mul_zero,add_zero] at lim'
  exact le_of_tendsto_of_tendsto hx.sqrt lim'
    ((lim.eventually (gt_mem_nhds (by positivity : 0 < r^2))).mono fun n hn => hy n hn.le hxo)

end Kernel
end
end LiYau.FormData.IsDirichlet
