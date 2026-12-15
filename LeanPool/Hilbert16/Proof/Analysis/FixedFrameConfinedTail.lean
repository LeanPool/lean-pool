/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph

/-!
# Reading a fixed-frame graph from a confined tail

Source: the endpoint stable-manifold argument in §2.3, lines 232–249.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A tail confined to the prescribed graph ball starts on the graph, provided
its first coordinate belongs to the graph interval. Source: §2.3, lines 232–249.
Translate its initial time to zero, pull it back by the affine frame, apply the
confinement characterization, and push the resulting coordinate identity forward.
No convergence, parameter uniformity, or existence assertion is used here. -/
theorem FixedFrameStableGraphData.mem_graph_of_confined_tail
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (q : Q) (hq : q ∈ W) (γ : ℝ → E) (t : ℝ)
    (hγ : ∀ s, t ≤ s → HasDerivAt γ (X q (γ s)) s)
    (hball : ∀ s, t ≤ s → L.symm (γ s - p) ∈ Metric.ball 0 r)
    (hrad : (L.symm (γ t - p)).1 ∈ Ioo (-a) a) :
    γ t = p + L ((L.symm (γ t - p)).1, g q (L.symm (γ t - p)).1) := by
  let z : ℝ → ℝ × ℝ := fun s ↦ L.symm (γ (s + t) - p)
  have hcurve : IsIntegralCurveOn z
      (fun _ w ↦ L.symm (X q (p + L w))) (Ici 0) := by
    intro s hs
    change 0 ≤ s at hs
    have hd := (hγ (s + t) (by linarith)).scomp s ((hasDerivAt_id s).add_const t)
    have hz := L.symm.hasFDerivAt.comp_hasDerivAt s (hd.sub_const p)
    simpa only [z, Function.comp_def, id_eq, one_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      add_sub_cancel] using hz.hasDerivWithinAt (s := Ici 0)
  have hh := G.confined q hq z hcurve
    (fun s hs ↦ hball (s + t) (by linarith)) (by simpa [z] using hrad)
  have hcoord : (L.symm (γ t - p)).2 = g q (L.symm (γ t - p)).1 := by
    simpa [z] using hh
  rw [← hcoord, Prod.mk.eta]
  simp

end Hilbert16
