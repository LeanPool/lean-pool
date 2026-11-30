/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Analysis.ScalarStableAxisOrbit
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-! # Nominal Outgoing Face Axis Arc -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The supplied positive outgoing axis lies on the initial closed reference edge arc.
Source: manuscript §§2.3–2.4, lines 232–280; corrected forward draft Lemma 2.3 (published as
Lemma 7.1).
Proof: solve the positive stable scalar equation for B, then compose with H to solve
minus the physical field. The complete reference edge, with reversed and shifted
time, solves the same equation and agrees at the prescribed cut. Endpoint uniqueness
identifies the curves. The scalar orbit covers (0,v] by continuity and its zero limit;
monotonicity of the reference clock puts these points in the initial edge arc.
The zero coordinate is the initial vertex by the chart and edge endpoint identities. -/
theorem nominalOutgoingFaceAxisArc {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (k : Edge s)
    (H : Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : ℝ) (A B : Parameters s → (ℝ × ℝ) → ℝ)
    (hu : 0 < u) (hv : 0 < v) (hspeed : 0 < speed)
    (hsource : ∀ p ∈ D.parameters,
      (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)) ⊆ (H p).source ∧
      H p 0 = vertexPoint d k)
    (hH : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hB : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hfield : ∀ p ∈ D.parameters,
      ∀ z ∈ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)),
        speed ≤ A p z ∧ speed ≤ B p z ∧
        fderiv ℝ (H p) z (-z.1 * A p z, z.2 * B p z) =
          parameterField d T p (H p z))
    (hcut : H 0 (0, v) = edgePoint d k (D.outgoingCut k)) :
    ∀ x ∈ Icc (0 : ℝ) v, ∃ r ∈ Icc (0 : ℝ) (D.outgoingCut k),
      H 0 (0, x) = edgePoint d k r := by
  have hopenP := (D.localData k).parameters_open
  have hzeroP := (D.localData k).zero_mem
  let box := Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)
  have hsourceOpen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have haxis (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (v)) : (0, x) ∈ box :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hAp : ContDiffOn ℝ 1 (fun x : ℝ ↦ B 0 (0, x))
      (Ioo (-3 * v) (3 * v)) := by
    apply (hB.of_le (by simp)).comp
      (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    intro x hx
    exact ⟨hzeroP, ⟨by linarith, by linarith⟩, hx⟩
  obtain ⟨a, ha0, ha, habound, halim⟩ := scalarStableAxisOrbit
    (fun x : ℝ ↦ B 0 (0, x)) (v) (speed) hv hspeed hAp
    (fun x hx ↦ (hfield 0 hzeroP (0, x) (haxis x hx)).2.1)
  let β : ℝ → Hilbert16Target.Plane := fun t ↦ H 0 (0, a t)
  have hβ : IsIntegralCurveOn β (fun _ z ↦ -parameterField d T 0 z) (Ici 0) := by
    intro t ht
    have hmem : a t ∈ Icc (0 : ℝ) (v) :=
      ⟨(habound t ht).1.1.le, (habound t ht).1.2⟩
    have hh := (hH.contDiffAt ((hopenP.prod hsourceOpen).mem_nhds
      ⟨hzeroP, haxis (a t) hmem⟩)).comp (0, a t)
      (contDiffAt_const.prodMk contDiffAt_id)
    have hd := ((hh.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).prodMk (ha t ht))
    have hf := (hfield 0 hzeroP (0, a t) (haxis (a t) hmem)).2.2
    convert hd using 1
    · funext t; rfl
    · change -parameterField d T 0 (H 0 (0, a t)) =
        fderiv ℝ (H 0) (0, a t) (0, -a t * B 0 (0, a t))
      rw [← hf, ← map_neg]
      congr 1
      ext <;> simp [neg_mul]
  let C : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let e := k
  let V := InvariantSaddles.pairValue (polynomialField d T 0 0)
  obtain ⟨w, Uc, Ua, hUc, hUa, hcU, haU, hec, hev, hv0, hv1, hvpos, hV⟩ :=
    hostEdgeSpeed d T hT.le 0 (by simpa [ratioRadius] using half_pos (d.ratio_pos (last s))) e
  obtain ⟨_, _, _, θ, hθc, hθmono, hθrange, hθd, _, _, _, hθode, _, _, _⟩ :=
    regularArcOrbit (d.labeling.geometry.edge e) w V Uc Ua hUc hUa hcU haU hec hev
      (d.labeling.geometry.edge_injective e) (d.labeling.geometry.edge_regular e)
      hv0 hv1 hvpos hV
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self t
  have hcutmem : D.outgoingCut e ∈ Ioo (0 : ℝ) 1 :=
    ⟨(D.outgoingCut_mem e).1, (D.outgoingCut_mem e).2.trans (D.sectionPosition_mem e).2⟩
  obtain ⟨t₀, ht₀⟩ := hθrange ▸ hcutmem
  let γ : ℝ → Hilbert16Target.Plane :=
    fun t ↦ C (d.labeling.geometry.edge e (θ (-t + t₀)))
  have hC (z : ℝ × ℝ) : C (V z) = parameterField d T 0 (C z) := by
    ext i
    fin_cases i <;> rfl
  have hγ (t : ℝ) : HasDerivAt γ (-parameterField d T 0 (γ t)) t := by
    have hh := C.hasFDerivAt.comp_hasDerivAt t
      ((hθode (-t + t₀)).scomp t ((hasDerivAt_id t).neg.add_const t₀))
    change HasDerivAt γ (-parameterField d T 0 (C (d.labeling.geometry.edge e (θ (-t + t₀))))) t
    rw [← hC]
    convert hh using 1 <;> simp [γ, Function.comp_def]
  have hγ0 : γ 0 = HostSectionGaps.edgePoint d e (D.outgoingCut e) := by
    simp only [γ, neg_zero, zero_add, ht₀]
    rfl
  have heq : EqOn β γ (Ici 0) := by
    apply continuousEndpointUniqueness univ (fun z ↦ -parameterField d T 0 z) isOpen_univ
      (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).of_le
        (by simp)).neg.contDiffOn (Ici 0) ordConnected_Ici 0 self_mem_Ici β γ
      hβ.continuousOn (fun t _ ↦ (hγ t).continuousAt.continuousWithinAt)
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    · intro t ht
      exact (hβ t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    · exact fun t _ ↦ hγ t
    · simpa only [β, ha0, hγ0] using hcut
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    refine ⟨0, ⟨le_rfl, hcutmem.1.le⟩, ?_⟩
    change H 0 (0, 0) = HostSectionGaps.edgePoint d e 0
    rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, (hsource 0 hzeroP).2]
    simp only [HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
      d.labeling.geometry.edge_start, e]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp halim).2 x hxpos)
  let time := max L 0
  have htime : 0 ≤ time := le_max_right _ _
  obtain ⟨t, ht, hat⟩ := intermediate_value_Icc' htime
    (ha.continuousOn.mono Icc_subset_Ici_self)
    (show x ∈ Icc (a time) (a 0) from
      ⟨(hL time (le_max_left _ _)).le, by rw [ha0]; exact hx.2⟩)
  refine ⟨θ (-t + t₀), ⟨(hθmem _).1.le, ?_⟩, ?_⟩
  · rw [← ht₀]
    exact hθmono.monotone (by linarith [ht.1])
  · have h := heq ht.1
    change H 0 (0, a t) = C (d.labeling.geometry.edge e (θ (-t + t₀))) at h
    rw [hat] at h
    exact h.trans (by ext i; fin_cases i <;> rfl)

end Hilbert16.HostCyclicPassage
