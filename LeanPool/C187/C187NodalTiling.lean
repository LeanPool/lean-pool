/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A variational step in the C187 nodal restriction and tiling argument. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187

variable {X : Type*} [TopologicalSpace X]

/-- Nodal domains of a real function on its labeled configuration space. -/
abbrev NodalDomains (ψ : X → ℝ) := ConnectedComponents {x : X // ψ x ≠ 0}

/-- The subset of the configuration space lying in selected nodal domains. -/
def nodalUnion (ψ : X → ℝ) (S : Set (NodalDomains ψ)) : Set X :=
  Subtype.val '' ((fun x : {x : X // ψ x ≠ 0} ↦ (x : NodalDomains ψ)) ⁻¹' S)

theorem mem_nodalUnion {ψ : X → ℝ} {S : Set (NodalDomains ψ)}
    (x : {x : X // ψ x ≠ 0}) :
    x.val ∈ nodalUnion ψ S ↔ (x : NodalDomains ψ) ∈ S := by
  simp [nodalUnion, x.property]

theorem isOpen_nodalUnion [LocallyConnectedSpace X] {ψ : X → ℝ}
    (hψ : Continuous ψ) (S : Set (NodalDomains ψ)) :
    IsOpen (nodalUnion ψ S) := by
  have hopen : IsOpen {x : X | ψ x ≠ 0} := isOpen_ne_fun hψ continuous_const
  let : LocallyConnectedSpace {x : X // ψ x ≠ 0} := hopen.locallyConnectedSpace
  exact hopen.isOpenEmbedding_subtypeVal.isOpenMap _
    ((isOpen_discrete S).preimage ConnectedComponents.continuous_coe)

/-- Keeping complete nodal domains preserves continuity of the wavefunction. -/
theorem continuous_nodalRestriction [LocallyConnectedSpace X] {ψ : X → ℝ}
    (hψ : Continuous ψ) (S : Set (NodalDomains ψ)) :
    Continuous ((nodalUnion ψ S).indicator ψ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hzero : ψ x = 0
  · have hcut : (nodalUnion ψ S).indicator ψ x = 0 := by simp [hzero]
    rw [ContinuousAt, hcut, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hψ.continuousAt ε hε)] with y hy
    by_cases hyS : y ∈ nodalUnion ψ S
    · simpa only [indicator_of_mem hyS, hzero] using hy
    · simp [indicator_of_notMem hyS, hε]
  · let z : {x : X // ψ x ≠ 0} := ⟨x, hzero⟩
    by_cases hx : x ∈ nodalUnion ψ S
    · apply hψ.continuousAt.congr
      filter_upwards [(isOpen_nodalUnion hψ S).mem_nhds hx] with y hy
      exact (indicator_of_mem hy ψ).symm
    · have hx' : x ∈ nodalUnion ψ Sᶜ :=
        (mem_nodalUnion z).mpr (fun hz ↦ hx ((mem_nodalUnion z).mpr hz))
      have hconst : ContinuousAt (fun _ : X ↦ (0 : ℝ)) x :=
        continuous_const.continuousAt
      refine hconst.congr ?_
      filter_upwards [(isOpen_nodalUnion hψ Sᶜ).mem_nhds hx'] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact (indicator_of_notMem (fun hm ↦ hw ((mem_nodalUnion w).mp hm)) ψ).symm

variable [LocallyConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X}

/-- Restricting an L² wavefunction to a union of its nodal domains stays in L². -/
theorem memLp_nodalRestriction {ψ : X → ℝ} (hψ : Continuous ψ) (hL2 : MemLp ψ 2 μ)
    (S : Set (NodalDomains ψ)) : MemLp ((nodalUnion ψ S).indicator ψ) 2 μ :=
  hL2.indicator (isOpen_nodalUnion hψ S).measurableSet.nullMeasurableSet

/-- The variational implication in nodal tiling. Take the selected domains to be one
permutation orbit. Once its restriction lies in the form domain and locality gives
the weak pairing identity, uniqueness of the ground state forces orbit exhaustion. -/
theorem nodal_domains_exhausted_of_ground_restriction [μ.IsOpenPosMeasure] {ψ : X → ℝ}
    (hψ : Continuous ψ) (hL2 : MemLp ψ 2 μ)
    (S : Set (NodalDomains ψ)) (hS : S.Nonempty)
    (formDomain : Set (Lp ℝ 2 μ)) (form : Lp ℝ 2 μ → Lp ℝ 2 μ → ℝ) (E : ℝ)
    (hform : (memLp_nodalRestriction hψ hL2 S).toLp _ ∈ formDomain)
    (hlocal :
      let v := (memLp_nodalRestriction hψ hL2 S).toLp _
      form v v = form (hL2.toLp _) v)
    (hweak : ∀ v ∈ formDomain, form (hL2.toLp _) v = E * ⟪hL2.toLp ψ, v⟫_ℝ)
    (hsimple : ∀ v ∈ formDomain, form v v = E * ‖v‖ ^ 2 →
      ∃ c : ℝ, v = c • hL2.toLp _) :
    S = univ := by
  let hmem := memLp_nodalRestriction hψ hL2 S
  let v := hmem.toLp _
  have hinner : ⟪hL2.toLp ψ, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL2.coeFn_toLp, hmem.coeFn_toLp] with x hx hv
    change inner ℝ (hL2.toLp ψ x) (v x) = inner ℝ (v x) (v x)
    change v x = (nodalUnion ψ S).indicator ψ x at hv
    rw [hx, hv]
    by_cases hm : x ∈ nodalUnion ψ S
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, inner_zero_right, inner_zero_right]
  have henergy : form v v = E * ‖v‖ ^ 2 := by
    rw [show form v v = form (hL2.toLp ψ) v from hlocal, hweak v hform, hinner]
  obtain ⟨c, hc⟩ := hsimple v hform henergy
  have heq : (nodalUnion ψ S).indicator ψ =ᵐ[μ] fun x ↦ c * ψ x := by
    rw [← hL2.toLp_const_smul c] at hc
    exact (MemLp.toLp_eq_toLp_iff hmem (hL2.const_smul c)).mp hc
  have hpoint := μ.eq_of_ae_eq heq (continuous_nodalRestriction hψ S)
    (continuous_const.mul hψ)
  obtain ⟨d, hd⟩ := hS
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
  have hx := congrFun hpoint x.val
  rw [indicator_of_mem ((mem_nodalUnion x).mpr hd)] at hx
  have hc1 : c = 1 := by
    apply mul_right_cancel₀ x.property
    simpa only [one_mul] using hx.symm
  apply eq_univ_of_forall
  intro d
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  by_contra hy
  have hy' := congrFun hpoint y.val
  rw [indicator_of_notMem (fun hm ↦ hy ((mem_nodalUnion y).mp hm)),
    hc1, one_mul] at hy'
  exact y.property hy'.symm

end C187

end
