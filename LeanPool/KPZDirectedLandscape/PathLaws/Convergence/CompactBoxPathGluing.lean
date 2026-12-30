/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Gluing continuous paths on compact covers

The deterministic compact-cover gluing step used in DOV §11.
-/

@[expose] public section

open Filter Set Topology

namespace PathLaws

variable {X ι : Type*} [MetricSpace X] (S : ι → Set X)

/-- Overlap agreement for the compact-cover gluing step of DOV §11. -/
def Compatible (f : ∀ i, C(S i, ℝ)) : Prop :=
  ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩

/-- The overlap agreement set is closed, by the evaluation equalizers (DOV §11). -/
theorem isClosed_compatible : IsClosed {f : ∀ i, C(S i, ℝ) | Compatible S f} := by
  -- Each overlap equality is a closed equalizer of continuous evaluations.
  simp only [Compatible, ofPred_forall]
  apply isClosed_iInter; intro i
  apply isClosed_iInter; intro j
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro hi
  apply isClosed_iInter; intro hj
  exact isClosed_eq ((continuous_eval_const (⟨x, hi⟩ : S i)).comp (continuous_apply i))
    ((continuous_eval_const (⟨x, hj⟩ : S j)).comp (continuous_apply j))

variable (hcover : ∀ x : X, ∃ i, x ∈ interior (S i))

/-- The continuous path obtained from compatible restrictions, as in DOV §11. -/
noncomputable def glue (f : {f : ∀ i, C(S i, ℝ) // Compatible S f}) : C(X, ℝ) :=
  ContinuousMap.liftCover S f.val f.property fun x => by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, mem_of_superset (isOpen_interior.mem_nhds hi) interior_subset⟩

/-- Gluing recovers each full restriction, including the boundary (DOV §11). -/
theorem glue_restrict (f : {f : ∀ i, C(S i, ℝ) // Compatible S f}) (i : ι) :
    (glue S hcover f).restrict (S i) = f.val i := by
  -- Apply the restriction identity for the cover lift.
  exact ContinuousMap.liftCover_restrict

/-- The compact-cover gluing map is continuous for compact-open topologies (DOV §11). -/
theorem continuous_glue (hcompact : ∀ i, IsCompact (S i)) :
    Continuous (glue S hcover) := by
  classical
  rw [continuous_iff_continuousAt]
  intro f
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- A compact test set is covered by finitely many interiors.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => interior (S i))
    (fun _ => isOpen_interior) (by
      intro x hx
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i, hi⟩)
  -- Each coordinate converges uniformly on its entire compact domain.
  have hcoord (i : ι) : ∀ᶠ g in 𝓝 f, ∀ x : S i,
      dist (f.val i x) (g.val i x) < ε := by
    have hc : Tendsto (fun g : {f : ∀ i, C(S i, ℝ) // Compatible S f} => g.val i)
        (𝓝 f) (𝓝 (f.val i)) := ((continuous_apply i).comp continuous_subtypeVal).continuousAt
    have hk : IsCompact (Set.univ : Set (S i)) := by
      let : CompactSpace (S i) := isCompact_iff_compactSpace.mp (hcompact i)
      exact isCompact_univ
    have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc)
      Set.univ hk
    simpa only [Metric.tendstoUniformlyOn_iff, mem_univ, forall_const] using
      (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  filter_upwards [(eventually_all_finset t).2 (fun i _ => hcoord i)] with g hg
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
  have hxs : x ∈ S i := interior_subset hxi
  have hf := congrArg (fun p : C(S i, ℝ) => p ⟨x, hxs⟩) (glue_restrict S hcover f i)
  have hg' := congrArg (fun p : C(S i, ℝ) => p ⟨x, hxs⟩) (glue_restrict S hcover g i)
  change glue S hcover f x = f.val i ⟨x, hxs⟩ at hf
  change glue S hcover g x = g.val i ⟨x, hxs⟩ at hg'
  rw [hf, hg']
  exact hg i hi ⟨x, hxs⟩

/-- Compact-cover gluing is Borel measurable (DOV §11). -/
theorem measurable_glue (hcompact : ∀ i, IsCompact (S i)) :
    @Measurable _ _ (borel _) (borel _) (glue S hcover) := by
  -- Continuity implies measurability for the Borel spaces.
  exact (continuous_glue S hcover hcompact).borel_measurable

end PathLaws
