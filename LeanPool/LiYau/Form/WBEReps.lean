/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.WBEPI
public import LeanPool.LiYau.Form.IntrinsicAP

/-! # Same-ball Poincaré for arbitrary local representatives under (iii) -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {M N R C : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable {c : ℝ} (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR

theorem wbe_poincare {o : X} {r : ℝ} (hr : 0 < r) (j : r ≤ R)
    (hf : D.LocalDomain (closure (ball o r)) f) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ (2:ℝ) ∂μ ≤
      ENNReal.ofReal (wbePIConstant c C * r^2) *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ (2:ℝ) ∂μ := by
  let : ProperSpace X := h.intrinsic_proper d m
  have b : IsOpen (region D f) := isOpen_iUnion (fun i => i.property.1)
  have k := (isCompact_closedBall o r).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  obtain ⟨V,oV,i,s,w⟩ := exists_open_between_and_isCompact_closure k b ((h.region_iff).mp hf)
  have v : D.LocalDomain (closure V) f := h.region_iff.mpr s
  have l := (v.locallyIntegrableOn.integrableOn_isCompact w).mono_set subset_closure
  let g := l.aestronglyMeasurable.mk f
  have e : f =ᵐ[μ.restrict V] g := l.aestronglyMeasurable.ae_eq_mk
  have q := subset_closure.trans i
  have p := K.wbe_PI h d m hc Dbl hC W hR o r hr j V oV i g
    ((v.mono subset_closure).congr_open oV e) l.aestronglyMeasurable.measurable_mk
    ((l.congr_fun_ae e).mono_set q)
  have z : f =ᵐ[μ.restrict (ball o r)] g := ae_restrict_of_ae_restrict_of_subset q e
  have a : h.localGamma d f =ᵐ[μ.restrict (ball o r)] h.localGamma d g := by
    apply h.localGamma_local d isOpen_ball (c := 0)
    simpa only [add_zero] using (ae_restrict_iff' measurableSet_ball).mp z
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (p.trans (le_of_eq ?_))
  · filter_upwards [z] with x hx
    simp only [hx,average_congr z]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [a] with x hx
  rw [hx]

end Kernel
end
end LiYau.FormData.IsDirichlet
