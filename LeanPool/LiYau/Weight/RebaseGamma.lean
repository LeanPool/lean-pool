/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Rebase

/-! # The local density depends only on the topology of the compatible metric -/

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

variable (i : H.Intrinsic d)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ν : Measure X} {E : FormData ν G} (J : E.IsDirichlet)
variable [CompleteSpace G] [ν.Regular] [SigmaFinite ν] (e : J.EnergyDominant)


theorem rebase_formGamma (u : G) :
    let γ := J.formGamma e
    let j := w.rebase H d i J
    let b := w.rebase_dominant H d i J e
    let : MetricSpace X := w.metric H d i
    j.formGamma b u =ᵐ[ν] γ u := by
  obtain ⟨f,l⟩ := J.coreLift_seq u
  obtain ⟨p,hp,A⟩ := J.formGamma_subseq e l
  have t := J.formGamma_core e
  have r := w.rebase_measure H d i J
  intro γ j b M
  obtain ⟨q,hq,B⟩ := j.formGamma_subseq b (l.comp hp.tendsto_atTop)
  have z (k : ℕ) : j.formGamma b (j.coreLift (f k)) =ᵐ[ν] γ (j.coreLift (f k)) := by
    refine (j.formGamma_core b (f k)).trans ?_
    have a := t (f k)
    unfold gammaCore at a ⊢
    have m := r (f k)
    dsimp only at m
    rw [m]
    exact a.symm
  filter_upwards [A,B,ae_all_iff.mpr z] with x a c h
  exact tendsto_nhds_unique_of_eventuallyEq c (a.comp hq.tendsto_atTop)
    (Eventually.of_forall fun n => h (p (q n)))

theorem rebase_localGamma (f : X → ℝ) :
    let γ := J.localGamma e
    let j := w.rebase H d i J
    let b := w.rebase_dominant H d i J e
    let : MetricSpace X := w.metric H d i
    j.localGamma b f =ᵐ[ν] γ f := by
  have t := (J.exists_localGamma e f).choose_spec
  have r := w.rebase_formGamma H d i J e
  intro γ j b M
  have s := (j.exists_localGamma b f).choose_spec
  have z : j.localGamma b f =ᵐ[ν.restrict (region E f)] γ f := by
    apply patch_ae
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact ⟨k.val.1,k.property.1,hk,(s.2.2.2 k).trans
      (EventuallyEq.trans (ae_restrict_of_ae (r k.val.2)) (t.2.2.2 k).symm)⟩
  have o : IsOpen (region E f) := isOpen_iUnion fun k => k.property.1
  filter_upwards [(ae_restrict_iff' o.measurableSet).mp z] with x hx
  by_cases m : x ∈ region E f
  · exact hx m
  exact (s.2.2.1 x m).trans (t.2.2.1 x m).symm

end Weight
end
end LiYau
