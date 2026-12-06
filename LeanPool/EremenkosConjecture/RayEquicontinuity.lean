/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.RayCounterexampleCriterion
public import LeanPool.EremenkosConjecture.ComplexDynamics.EquicontinuousJulia
public import LeanPool.EremenkosConjecture.ComplexDynamics.EquicontinuousIterates

/-! # Ray Equicontinuity -/

@[expose] public section

open Set Metric Function Filter ComplexDynamics
open scoped Topology Uniformity

namespace EremenkosConjecture

open Scaffolding

/-- Proof-library form of the neighbourhood-equicontinuity Fatou set used
explicitly in the independent Challenge and Solution interfaces. -/
def equicontFatouSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    EquicontinuousOn (fun n (w : ℂ) => ((f^[n]) w : OnePoint ℂ)) U}

/-- The complement of the Fatou set defined using equicontinuity of the spherical iterates. -/
def equicontJuliaSet (f : ℂ → ℂ) : Set ℂ := (equicontFatouSet f)ᶜ

/-- The construction gives the ray theorem with Julia defined by
equicontinuity on an open neighbourhood. -/
theorem RayConstructionData.equicontConclusions {f : ℂ → ℂ} {ζ : ℂ}
    (D : RayConstructionData f ζ) :
    IsTranscendentalEntire f ∧ horizontalRay ζ ⊆ equicontJuliaSet f ∧
      ζ ∈ escapingSet f ∧ horizontalRay ζ \ {ζ} ⊆ bungeeSet f ∧
      connectedComponentIn (equicontJuliaSet f ∪ escapingSet f ∪ bungeeSet f) ζ =
        horizontalRay ζ ∧ connectedComponentIn (escapingSet f) ζ = {ζ} := by
  obtain ⟨a, b, ha, hb, ha0, hb0, hboundary⟩ := D.widths
  let K : ℕ → Set ℂ := fun j => closedHalfStrip ζ (a j) (b j)
  have hK : ∀ j, IsClosed (K j) := fun j => isClosed_closedHalfStrip ζ (a j) (b j)
  have hinside : ∀ j, horizontalRay ζ ⊆ interior (K j) := fun j =>
    horizontalRay_subset_interior_halfStrip (ha j) (hb j)
  have hinter : (⋂ j, K j) = horizontalRay ζ :=
    iInter_closedHalfStrip_eq_ray (fun j => (ha j).le) (fun j => (hb j).le) ha0 hb0
  have htrap : MapsTo f trappingDisk trappingDisk :=
    D.trapping.mono_right ball_subset_closedBall
  have htrapped : ∀ j, frontier (K j) ⊆ trappedSet f trappingDisk :=
    fun j _ hz => mem_trappedSet_of_iterate_mem htrap (hboundary j hz)
  have hbounded : ∀ j, frontier (K j) ⊆ boundedOrbitSet f := fun j =>
    (htrapped j).trans (trappedSet_subset_boundedOrbitSet isBounded_closedBall)
  have hfatou : ∀ j, frontier (K j) ⊆ equicontFatouSet f := by
    intro j z hz
    have hentry : (f^[returnTime j + 1 + 1]) z ∈ ball 0 (1 / 2) := by
      rw [iterate_succ_apply']
      exact D.trapping (hboundary j hz)
    exact exists_equicontinuous_neighbourhood_of_iterate_mem_bounded_invariant
      D.entire isOpen_ball isBounded_ball
      (D.trapping.mono_left ball_subset_closedBall) hentry
  have hclosure : horizontalRay ζ ⊆ closure (trappedSet f trappingDisk) := by
    have H := frontier_subset_closure_union_frontiers (isClosed_horizontalRay ζ) K hK
      (fun j => (hinside j).trans interior_subset) hinter
    rw [frontier_horizontalRay] at H
    exact H.trans (closure_mono (iUnion_subset htrapped))
  have hjulia : horizontalRay ζ ⊆ equicontJuliaSet f := by
    intro z hz hnormal
    obtain ⟨U, hU, hzU, heq⟩ := hnormal
    have hbad := not_equicontinuousAt_of_escape_subsequence_of_closure_trappedSet
      (isCompact_closedBall 0 (1 / 2)) strictMono_returnTime
      (tendsto_norm_of_targetStrip_excursions (fun j => D.excursions j hz)) (hclosure hz)
    apply hbad
    intro V hV
    have he := heq z hzU V hV
    simpa only [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hzU)] using he
  have hζ : ζ ∈ horizontalRay ζ := mem_horizontalRay ζ
  have hbungee : horizontalRay ζ \ {ζ} ⊆ bungeeSet f := fun z hz =>
    D.ray_bungee hz.1 (by simpa only [mem_singleton_iff] using hz.2)
  have hdisj : ∀ j, Disjoint (equicontJuliaSet f ∪ escapingSet f ∪ bungeeSet f)
      (frontier (K j)) := by
    intro j
    apply Set.disjoint_left.mpr
    intro z hz hzK
    rcases hz with (hJ | hI) | hBU
    · exact hJ (hfatou j hzK)
    · exact Set.disjoint_left.mp (disjoint_boundedOrbitSet_escapingSet f)
        (hbounded j hzK) hI
    · exact (mem_bungeeSet_iff.mp hBU).1 (hbounded j hzK)
  have hcomponent := connectedComponentIn_eq_of_closed_barriers
    (isConnected_horizontalRay ζ).isPreconnected
    (show horizontalRay ζ ⊆ equicontJuliaSet f ∪ escapingSet f ∪ bungeeSet f from
      fun z hz => Or.inl (Or.inl (hjulia hz))) hK hinside hinter hdisj hζ
  have hsingle : connectedComponentIn (escapingSet f) ζ = {ζ} := by
    apply connectedComponentIn_eq_singleton_of_closed_barriers D.endpoint_escapes hζ
      hK hinside hinter (fun j => (hdisj j).mono_left (fun _ h => Or.inl (Or.inr h)))
    intro z hz
    by_contra hn
    exact (mem_bungeeSet_iff.mp (hbungee ⟨hz.2, hn⟩)).2 hz.1
  exact ⟨D.isTranscendentalEntire, hjulia, D.endpoint_escapes,
    hbungee, hcomponent, hsingle⟩

end EremenkosConjecture
