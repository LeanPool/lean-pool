/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassLift
public import LeanPool.LiYau.Form.ClassSums
public import LeanPool.LiYau.Form.OpenLog
public import LeanPool.LiYau.Form.KernelContinuity

/-! # The regular solution class of a strongly local Dirichlet form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (hd₀ : D.IsDirichlet) (d₀ : hd₀.EnergyDominant)

variable [ProperSpace X]

/-- The solution class with the local carré du champ of the given Dirichlet form. -/
def IsDirichlet.solutionClass : SolClass X where
  μ := μ
  Γ := hd₀.localGamma d₀
  Γ_nonneg := hd₀.localGamma_nonneg d₀
  Sol := D.LocalSol
  sol_mono := by
    rintro K K' v vt ⟨I,U,hi,ho,hk,h⟩ hs
    exact ⟨I,U,hi,ho,hs.trans hk,h⟩
  sol_cont := by
    rintro K v vt ⟨I,U,hi,ho,hk,h⟩
    exact ⟨h.cont.1.mono hk, h.cont.2.1.mono hk,fun q hq => h.cont.2.2 _ (hk hq).1 _ (hk hq).2⟩
  sol_affine := by
    rintro K v vt ⟨I,U,hi,ho,hk,h⟩ a c
    exact ⟨I,U,hi,ho,hk,h.affine hd₀ hi a c⟩
  sol_add := by
    rintro K v vt w wt ⟨I,U,hi,hu,hk,h⟩ ⟨J,V,hj,hv,hl,h'⟩
    exact ⟨I ∩ J,U ∩ V,hi.inter hj,hu.inter hv,
      fun q hq => ⟨⟨(hk hq).1,(hl hq).1⟩,⟨(hk hq).2,(hl hq).2⟩⟩,
      (h.mono inter_subset_left inter_subset_left).add
        (h'.mono inter_subset_right inter_subset_right) (hi.inter hj)⟩
  sol_dt := by
    rintro K v vt ⟨I,U,hi,ho,hk,h⟩
    obtain ⟨w,hw⟩ := h.dt hi
    exact ⟨w,I,U,hi,ho,hk,hw⟩
  Poisson := D.WeakPoisson
  slice := fun h t B _ hs => h.spatial t B hs
  Floc := D.LocalDomain
  Floc_zero B := hd₀.local_const B 0
  Floc_add := fun hf hg => by simpa using hf.linear hg 1 1
  Floc_smul := fun a hf => (hd₀.localGamma_smul d₀ hf a).1
  Γ_meas := hd₀.localGamma_measurable d₀
  Γ_add_le := fun _ hf hg => hd₀.localGamma_add d₀ hf hg
  Γ_smul := fun a _ hf => (hd₀.localGamma_smul d₀ hf a).2
  sol_Floc := fun h t B o hs => (h.spatial t B hs).localDomain o
  riemann := by
    rintro K u ut ⟨I,U,hi,hu,hk,h⟩ B θ s r ho hb hr hs
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hB : closure B ⊆ U := fun y hy =>
      (hk (hs (a := (s,y)) ⟨⟨by linarith,le_rfl⟩,hy⟩)).2
    have hI : Icc (s-r) s ⊆ I := fun t ht => (hk (hs (a := (t,x)) ⟨ht,subset_closure hx⟩)).1
    obtain ⟨g,hg⟩ := h.2 B ho hb.isCompact_closure hB
    have hd := hg.dt hi ho (vt:=ut) (fun t ht y hy => h.cont.2.2 t ht y (hB (subset_closure hy)))
    exact weighted_sums hd₀ d₀ hi ho hg.smooth hg.matches_on hd.matches_on θ s r hr hI
  chain_log := by
    intro K u ut h hp s B ho hs
    apply hd₀.log_open d₀ ho ((h.spatial s B hs).localDomain ho)
    · obtain ⟨I,U,_,_,hk,hr⟩ := h
      exact (hr.cont.1.mono hk).comp (f := fun y => (s,y)) (by fun_prop) (fun y hy => hs ⟨rfl,hy⟩)
    exact fun y hy => hp (s,y) (hs ⟨rfl,hy⟩)

theorem IsDirichlet.accepts_regular : D.AcceptsRegular (hd₀.solutionClass d₀) :=
  fun hi ho h _ i => ⟨_,_,hi,ho,i,h.classical hd₀ hi ho⟩

theorem IsDirichlet.accepts_poisson : D.AcceptsPoisson (hd₀.solutionClass d₀) := by
  intro o r _ a b e V _ _ _ l
  refine ⟨a,D.j b,EventuallyEq.rfl,EventuallyEq.rfl,?_⟩
  rintro φ ⟨K,k,i,j⟩
  exact e φ ⟨K,k,i.trans (subset_closure.trans l),j⟩

end
end LiYau.FormData
