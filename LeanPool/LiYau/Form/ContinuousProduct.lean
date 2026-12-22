/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SlopeRules

/-! # The sharp pointwise product estimate for continuous local functions -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g : X → ℝ}

theorem localSlope_continuous_product (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (cf : Continuous f) (cg : Continuous g) :
    ∀ᵐ x ∂μ, h.localSlope d (fun y => f y*g y) x ≤
      |f x| * h.localSlope d g x + |g x| * h.localSlope d f x := by
  let s := TopologicalSpace.denseSeq (ℝ × ℝ)
  filter_upwards [ae_all_iff.mpr (fun n =>
    h.localSlope_prod_shift d hf hg cf cg (s n).1 (s n).2)] with x hx
  let S := {z : ℝ × ℝ | h.localSlope d (fun y => f y*g y) x ≤
      (|(1/4:ℝ)| * (|2*((f x + g x) - (z.1+z.2))| * h.localSlope d (fun y => f y + g y) x) +
        |-(1/4:ℝ)| * (|2*((f x - g x) - (z.1-z.2))| * h.localSlope d (fun y => f y - g y) x)) +
      (|z.2| * h.localSlope d f x + |z.1| * h.localSlope d g x)}
  have c : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have e : (f x,g x) ∈ S := closure_minimal (show range s ⊆ S by
    rintro _ ⟨n,rfl⟩; exact hx n) c (TopologicalSpace.denseRange_denseSeq _ _)
  rw [add_comm]
  simpa [S] using e

theorem core_product_slope (f g : D.coreSpace) :
    ∀ᵐ x ∂μ, |h.formSlope d (h.coreLift (h.coreProd f g)) x| ≤
      |f.val x| * |h.formSlope d (h.coreLift g) x| +
      |g.val x| * |h.formSlope d (h.coreLift f) x| := by
  have t := h.localSlope_continuous_product d (.of_global (h.coreLift_ae f))
    (.of_global (h.coreLift_ae g)) f.val.continuous g.val.continuous
  have e : ⇑(D.j (h.coreLift (h.coreProd f g))) =ᵐ[μ] fun x => f.val x * g.val x :=
    h.coreLift_ae _
  filter_upwards [t,h.localGamma_global d (h.coreLift_ae f),
    h.localGamma_global d (h.coreLift_ae g),h.localGamma_global d e] with x hx hf hg hp
  unfold localSlope at hx
  rw [hf,hg,hp] at hx
  simpa only [formGamma,Real.sqrt_sq_eq_abs] using hx

end
end LiYau.FormData.IsDirichlet
