/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Analysis.ScalarStableAxisOrbit
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-! # Identifying the nominal incoming chart axis with the terminal edge arc

Source: §2.3, lines 232–250 and corrected §2.4, lines 265–280.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- The closed positive stable axis up to the cut lies on the terminal reference arc.

Source: §2.3 lines 232–250 and corrected §2.4 lines 265–280; this expands the
implicit identification of the straightened stable branch with the incoming edge.

Proof: apply scalarStableAxisOrbit to A(k,0,(a,0)) on [0,u(k)]. The resulting
positive path starts at u(k), tends to zero and has strictly negative derivative
away from zero, so by the intermediate value theorem it covers (0,u(k)]. Compose
with H(k,0) and use the chart field identity to obtain a physical solution.
HostEdgeSpeed and RegularArcOrbit give the complete positively oriented reference
edge, whose scalar parameter is strictly increasing with range (0,1). Translate
its time so that it starts at incomingCut, which is interior because
sectionPosition>0 and incomingCut>sectionPosition. The nominal cut identity gives
the same initial point for the two physical solutions. Polynomial smoothness
gives local Lipschitz uniqueness, so they agree on every finite forward interval.
The reference parameter at nonnegative times lies in [incomingCut,1), proving
the assertion for every positive axis coordinate by the scalar path's surjectivity.
For the zero coordinate use H(k,0,0)=vertex(k), edge_finish and next_previous.
No perturbed edge is assumed to remain an algebraic boundary arc. -/
theorem nominalIncomingAxisArc {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) :
    ∀ x ∈ Icc (0 : ℝ) (G.u k), ∃ r ∈ Icc (G.D.incomingCut (previous k)) 1,
      G.H k 0 (x, 0) = HostSectionGaps.edgePoint d (previous k) r := by
  obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hin, hout, hquad⟩ := G.charts k
  let box := Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  have hboxOpen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have haxis (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (G.u k)) : (x, 0) ∈ box :=
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hAp : ContDiffOn ℝ 1 (fun x : ℝ ↦ G.A k 0 (x, 0))
      (Ioo (-3 * G.u k) (3 * G.u k)) := by
    apply (hA.of_le (by simp)).comp
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    intro x hx
    exact ⟨G.zero_mem, hx, ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha0, ha, habound, halim⟩ := scalarStableAxisOrbit
    (fun x : ℝ ↦ G.A k 0 (x, 0)) (G.u k) (G.speed k) hu hs hAp
    (fun x hx ↦ ((hfield 0 G.zero_mem).2 (x, 0) (haxis x hx)).1)
  let β : ℝ → Hilbert16Target.Plane := fun t ↦ G.H k 0 (a t, 0)
  have hβ : IsIntegralCurveOn β (fun _ ↦ parameterField d T 0) (Ici 0) := by
    intro t ht
    have hmem : a t ∈ Icc (0 : ℝ) (G.u k) :=
      ⟨(habound t ht).1.1.le, (habound t ht).1.2⟩
    have hh := (hH.contDiffAt ((G.parameters_open.prod hboxOpen).mem_nhds
      ⟨G.zero_mem, haxis (a t) hmem⟩)).comp (a t, 0)
      (contDiffAt_const.prodMk contDiffAt_id)
    have hd := ((hh.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivWithinAt t
      ((ha t ht).prodMk (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)))
    have hf := ((hfield 0 G.zero_mem).2 (a t, 0) (haxis (a t) hmem)).2.2
    simp only [zero_mul] at hf
    convert hd using 1
    · funext t; rfl
    · exact hf.symm
  let C : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let e := previous k
  let V := InvariantSaddles.pairValue (polynomialField d T 0 0)
  obtain ⟨v, Uc, Ua, hUc, hUa, hcU, haU, hec, hev, hv0, hv1, hvpos, hV⟩ :=
    hostEdgeSpeed d T hT.le 0 (by simpa [ratioRadius] using half_pos (d.ratio_pos (last s))) e
  obtain ⟨_, _, _, θ, hθc, hθmono, hθrange, hθd, _, _, _, hθode, _, _, _⟩ :=
    regularArcOrbit (d.labeling.geometry.edge e) v V Uc Ua hUc hUa hcU haU hec hev
      (d.labeling.geometry.edge_injective e) (d.labeling.geometry.edge_regular e)
      hv0 hv1 hvpos hV
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self t
  have hcut : G.D.incomingCut e ∈ Ioo (0 : ℝ) 1 :=
    ⟨(G.D.sectionPosition_mem e).1.trans (G.D.incomingCut_mem e).1,
      (G.D.incomingCut_mem e).2⟩
  obtain ⟨t₀, ht₀⟩ := hθrange ▸ hcut
  let γ : ℝ → Hilbert16Target.Plane :=
    fun t ↦ C (d.labeling.geometry.edge e (θ (t + t₀)))
  have hC (z : ℝ × ℝ) : C (V z) = parameterField d T 0 (C z) := by
    ext i
    fin_cases i <;> rfl
  have hγ (t : ℝ) : HasDerivAt γ (parameterField d T 0 (γ t)) t := by
    have hh := C.hasFDerivAt.comp_hasDerivAt t
      ((hθode (t + t₀)).scomp t ((hasDerivAt_id t).add_const t₀))
    change HasDerivAt γ (parameterField d T 0 (C (d.labeling.geometry.edge e (θ (t + t₀))))) t
    rw [← hC]
    convert hh using 1 <;> simp [γ, Function.comp_def]
  have hγ0 : γ 0 = HostSectionGaps.edgePoint d e (G.D.incomingCut e) := by
    simp only [γ, zero_add, ht₀]
    rfl
  have heq : EqOn β γ (Ici 0) := by
    apply continuousEndpointUniqueness univ (parameterField d T 0) isOpen_univ
      (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).of_le
        (by simp)).contDiffOn (Ici 0) ordConnected_Ici 0 self_mem_Ici β γ
      hβ.continuousOn (fun t _ ↦ (hγ t).continuousAt.continuousWithinAt)
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    · intro t ht
      exact (hβ t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    · exact fun t _ ↦ hγ t
    · simpa only [β, ha0, hγ0] using hin
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    refine ⟨1, ⟨hcut.2.le, le_rfl⟩, ?_⟩
    change G.H k 0 (0, 0) = HostSectionGaps.edgePoint d e 1
    rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, (hbox 0 G.zero_mem).2.1]
    simp only [HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
      d.labeling.geometry.edge_finish, e, next_previous]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp halim).2 x hxpos)
  let time := max L 0
  have htime : 0 ≤ time := le_max_right _ _
  obtain ⟨t, ht, hat⟩ := intermediate_value_Icc' htime
    (ha.continuousOn.mono Icc_subset_Ici_self)
    (show x ∈ Icc (a time) (a 0) from
      ⟨(hL time (le_max_left _ _)).le, by rw [ha0]; exact hx.2⟩)
  refine ⟨θ (t + t₀), ⟨?_, (hθmem _).2.le⟩, ?_⟩
  · rw [← ht₀]
    exact hθmono.monotone (by linarith [ht.1])
  · have h := heq ht.1
    change G.H k 0 (a t, 0) = C (d.labeling.geometry.edge e (θ (t + t₀))) at h
    rw [hat] at h
    exact h.trans (by ext i; fin_cases i <;> rfl)

end Hilbert16.HostCyclicPassage
