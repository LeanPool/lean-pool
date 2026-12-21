/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Graph
public import LeanPool.LiYau.Form.LocalDomain

/-! # The same strongly local regular form on weighted L² -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)


/-- The original energy pairing on the graph domain for the weighted L² measure. -/
def form : FormData w.vol (w.Domain H) where
  j := w.forward.comp (D.j.comp (w.equiv H).toContinuousLinearMap)
  energy := ((ContinuousLinearMap.compL ℝ _ _ _).flip (w.equiv H).toContinuousLinearMap).comp
    (D.energy.comp (w.equiv H).toContinuousLinearMap)

theorem energy (x y : w.Domain H) :
    (w.form H).energy x y = D.energy (w.equiv H x) (w.equiv H y) := rfl

theorem rep (x : w.Domain H) :
    ⇑((w.form H).j x) =ᵐ[μ] D.j (w.equiv H x) := w.forward_ae _

theorem rep_iff (x : w.Domain H) (f : X → ℝ) :
    ⇑((w.form H).j x) =ᵐ[w.vol] f ↔ ⇑(D.j (w.equiv H x)) =ᵐ[μ] f := by
  rw [w.ae]
  exact ⟨fun e => (w.rep H x).symm.trans e,fun e => (w.rep H x).trans e⟩

theorem test (U : Set X) (x : w.Domain H) :
    (w.form H).Test U x ↔ D.Test U (w.equiv H x) := by
  unfold FormData.Test
  rw [w.ae]
  refine exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact eventually_congr ((w.rep H x).mono fun _ e => by rw [e])

theorem dirichlet : (w.form H).IsDirichlet where
  injective := (w.transport.injective.comp (H.injective.comp (w.equiv H).injective))
  dense := w.transport.surjective.denseRange.comp
    (H.dense.comp (w.equiv H).surjective.denseRange D.j.continuous) w.transport.continuous
  symm x y := H.symm (w.equiv H x) (w.equiv H y)
  nonneg x := H.nonneg (w.equiv H x)
  graph x := w.graph H x
  markov x := by
    obtain ⟨b,hb,le⟩ := H.markov (w.equiv H x)
    refine ⟨(w.equiv H).symm b, (w.rep_iff H _ _).mpr ?_,le⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    filter_upwards [hb,w.rep H x] with y hy ey
    rw [ey,hy]
  core := by
    apply ((w.equiv H).symm.surjective.denseRange.dense_image
      (w.equiv H).symm.continuous H.core).mono
    rintro _ ⟨x,⟨g,hg,hc,e⟩,rfl⟩
    exact ⟨g,hg,hc,(w.rep_iff H _ _).mpr (by simpa using e)⟩
  uniform g hg hk ε hε := by
    obtain ⟨x,f,hf,hc,e,l⟩ := H.uniform g hg hk ε hε
    exact ⟨(w.equiv H).symm x,f,hf,hc,(w.rep_iff H _ _).mpr (by simpa using e),l⟩
  stronglyLocal U hu x hx y c e := by
    apply H.stronglyLocal U hu _ ((w.test H U x).mp hx) (w.equiv H y) c
    filter_upwards [w.back.ae_le e,w.rep H y] with p hp ep
    rw [← ep]
    exact hp

theorem localDomain (U : Set X) (f : X → ℝ) :
    (w.form H).LocalDomain U f ↔ D.LocalDomain U f := by
  constructor
  · intro l x hx
    obtain ⟨V,o,m,y,e⟩ := l x hx
    refine ⟨V,o,m,w.equiv H y,?_⟩
    filter_upwards [w.back.ae_le e,w.rep H y] with p hp ep
    rw [← ep]
    exact hp
  · intro l x hx
    obtain ⟨V,o,m,y,e⟩ := l x hx
    refine ⟨V,o,m,(w.equiv H).symm y,?_⟩
    rw [w.ae]
    filter_upwards [e,w.rep H ((w.equiv H).symm y)] with p hp ep
    rw [ep,ContinuousLinearEquiv.apply_symm_apply]
    exact hp

end Weight
end
end LiYau
