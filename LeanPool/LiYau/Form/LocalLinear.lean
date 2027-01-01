/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalIdentity

/-! # The linear rules for the local density -/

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

variable {f g : X → ℝ} {O : Set X}

theorem localGamma_add (hf : D.LocalDomain O f) (hg : D.LocalDomain O g) :
    ∀ᵐ x ∂μ.restrict O, Real.sqrt (h.localGamma d (fun y => f y + g y) x) ≤
      Real.sqrt (h.localGamma d f x) + Real.sqrt (h.localGamma d g x) := by
  apply patch_ae
  intro x hx
  obtain ⟨V,o,m,u,e⟩ := hf x hx
  obtain ⟨W,p,n,v,r⟩ := hg x hx
  have a : ∀ᵐ y ∂μ, y ∈ V ∩ W → D.j (u+v) y = f y + g y := by
    filter_upwards [e,r,rep_add (D := D) (a := u) (b := v) EventuallyEq.rfl EventuallyEq.rfl]
      with y he hr ha hy
    rw [ha,he hy.1,hr hy.2]
  refine ⟨V ∩ W,o.inter p,⟨m,n⟩,?_⟩
  filter_upwards [h.localGamma_rep d (o.inter p) a,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (h.localGamma_rep d o e),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (h.localGamma_rep d p r),
    ae_restrict_of_ae (h.formGamma_add d u v)] with y h1 h2 h3 h4
  rwa [h1,h2,h3]

theorem localGamma_smul (hf : D.LocalDomain O f) (a : ℝ) :
    D.LocalDomain O (fun y => a*f y) ∧ ∀ᵐ x ∂μ.restrict O,
      h.localGamma d (fun y => a*f y) x = a^2 * h.localGamma d f x := by
  refine ⟨by simpa using hf.linear hf a 0,?_⟩
  apply patch_ae
  intro x hx
  obtain ⟨V,o,m,u,e⟩ := hf x hx
  have r : ∀ᵐ y ∂μ, y ∈ V → D.j (a • u) y = a*f y := by
    filter_upwards [e,rep_smul (D := D) (a := u) EventuallyEq.rfl a] with y he hr hy
    rw [hr,he hy]
  refine ⟨V,o,m,?_⟩
  filter_upwards [h.localGamma_rep d o r,h.localGamma_rep d o e,
    ae_restrict_of_ae (h.formGamma_smul d u a)] with y h1 h2 h3
  rwa [h1,h2]

theorem localGamma_constant (c : ℝ) :
    ∀ᵐ x ∂μ, h.localGamma d (fun _ => c) x = 0 := by
  have e : ⇑(D.j 0) =ᵐ[μ] fun _ => (0:ℝ) := by rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have g : h.localGamma d (fun _ => c) = h.localGamma d (fun _ => 0) :=
    h.localGamma_invariant d (c := c) (by simp)
  rw [g]
  exact (h.localGamma_global d e).trans (h.formGamma_zero d)

end
end LiYau.FormData.IsDirichlet
