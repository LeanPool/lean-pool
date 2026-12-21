/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Gamma
public import LeanPool.LiYau.Form.LocalLinear

/-! # Time change on the maximal open region of local membership -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet


theorem localGamma_mul (f : X → ℝ) :
    ∀ᵐ x ∂μ, w.h x ^ 2 * (w.dirichlet H).localGamma (w.dominant H d) f x =
      H.localGamma d f x := by
  have z : ∀ᵐ x ∂μ.restrict (region (w.form H) f),
      w.h x ^ 2 * (w.dirichlet H).localGamma (w.dominant H d) f x =
        H.localGamma d f x := by
    apply patch_ae
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨o,c,e⟩ := i.property
    have r : ∀ᵐ y ∂μ, y ∈ i.val.1 → D.j (w.equiv H i.val.2) y = f y + c := by
      filter_upwards [w.back.ae_le e,w.rep H i.val.2] with y hy ey
      rw [← ey]
      exact hy
    refine ⟨i.val.1,o,hi,?_⟩
    filter_upwards [H.localGamma_patch d o r,ae_restrict_of_ae (w.formGamma H d i.val.2),
      (ae_restrict_iff' o.measurableSet).mpr (w.back.ae_le ((ae_restrict_iff'
        o.measurableSet).mp ((w.dirichlet H).localGamma_patch (w.dominant H d) o e)))]
      with y h1 h2 h3
    rw [h3,h1,h2]
  have o : IsOpen (region (w.form H) f) := isOpen_iUnion fun i => i.property.1
  filter_upwards [(ae_restrict_iff' o.measurableSet).mp z] with x hx
  by_cases m : x ∈ region (w.form H) f
  · exact hx m
  have n : x ∉ region D f := by
    intro p
    obtain ⟨i,hi⟩ := mem_iUnion.mp p
    obtain ⟨op,c,e⟩ := i.property
    apply m
    refine mem_iUnion.mpr ⟨⟨(i.val.1,(w.equiv H).symm i.val.2),op,c,?_⟩,hi⟩
    rw [w.ae]
    filter_upwards [e,w.rep H ((w.equiv H).symm i.val.2)] with y hy ey
    rw [ey,ContinuousLinearEquiv.apply_symm_apply]
    exact hy
  rw [localGamma,localGamma,((w.dirichlet H).exists_localGamma
    (w.dominant H d) f).choose_spec.2.2.1 x m,(H.exists_localGamma d f).choose_spec.2.2.1 x n,
    mul_zero]

theorem localGamma_div (f : X → ℝ) :
    ∀ᵐ x ∂μ, (w.dirichlet H).localGamma (w.dominant H d) f x =
      H.localGamma d f x / w.h x ^ 2 := by
  filter_upwards [w.localGamma_mul H d f,w.bounds] with x e l
  exact (eq_div_iff (pow_pos (w.pos.trans_le l.1) 2).ne').mpr ((mul_comm _ _).trans e)

end Weight
end
end LiYau
