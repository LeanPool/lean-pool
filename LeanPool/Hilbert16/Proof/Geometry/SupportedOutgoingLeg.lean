/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.NominalOutgoingTube
public import LeanPool.Hilbert16.Topology.FiniteCompactTube

/-! # The outgoing regular passage in the original signed section coordinate

Source: §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
This does not require an inward orientation or smoothness of the separatrix hits.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Small signed coordinates on the outgoing face reach the retained section along
positive finite-time trajectories contained in its designated outgoing support.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
PROOF_ROUTE Section 2 items 4–5. This expands only the outgoing regular transport.

Proof: The nominal outgoing face center is the prescribed outgoing cut by G.charts.
hostSaddleConnections gives the complete oriented edge from that saddle to the next.
Because outgoingCut < sectionPosition, the subarc from this cut to the section has
a strictly positive finite flight time. Its closed image lies in the interior of
G.K.outgoing by G.outgoing_interior, and is regular since it is away from both saddle
endpoints. Extend the compact arc a little while keeping it inside this interior.
The moving incoming section for this regular passage is b ↦ G.H(k,p,(b,v)). Its
transversality follows from the nonzero v*B component of the coordinate field at
(0,v), the positivity of B, and the smooth mutually inverse chart maps. The outgoing
section is the retained crossSection, transverse by LocalData. Joint smoothness
of the moving face follows from G.charts; that of the physical field follows from
its polynomial formula. Apply localPassage with its open field domain restricted to
the regular part of the support interior and parameters restricted to G.D.parameters.
Its compact corridor is then contained in G.K.outgoing. The nominal output coordinate
is zero by G.D.section_origin. The local passage theorem provides a symmetric input
interval, strictly positive flight times, and physical output coordinates in a
smaller interval inside the retained section radius. Restrict parameters and the
face interval simultaneously to keep these properties. Transfer the theorem's pair
plane to the target Plane by the fixed continuous linear equivalence; the chain rule
gives IsIntegralCurveOn including both endpoints. The output is expressed in the
original physical section coordinate; no matching of moving separatrix centers is
required. Both signs of the small face input are allowed, since this passage is
regular and its reference path is in the support interior.
-/
theorem supportedOutgoingLeg {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) :
    ∃ (U : Set (Parameters s)) (δ : ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ G.D.parameters ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ b ∈ Ioo (-δ) δ,
        ∃ (z time : ℝ) (path : ℝ → Plane),
          z ∈ Ioo (-(G.D.localData k).crossSection.radius)
            (G.D.localData k).crossSection.radius ∧ 0 < time ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
          path 0 = G.H k p (b, G.v k) ∧
          path time = (G.D.localData k).crossSection.parametrization z ∧
          ∀ t ∈ Icc 0 time, path t ∈ G.K.outgoing k := by
  -- Use the regular tube already supplied by G; no new local passage is required.
  obtain ⟨a, ha, hinitial, hsegment⟩ := nominalOutgoingTube hT G k
  obtain ⟨hl, hh, hw, hsource, _, _, hparam, hback, hbase, hsection, htube⟩ := G.tubes k
  let e := G.tube k
  let σ := (G.D.localData k).crossSection
  let O : Set ((Parameters s × ℝ) × ℝ) :=
    {z | (z.1.1, (z.2, z.1.2)) ∈ e.source ∧
      (e (z.1.1, (z.2, z.1.2))).2 ∈ interior (G.K.outgoing k)}
  have hO : IsOpen O := by
    exact ((e.continuousOn.snd).isOpen_inter_preimage e.open_source
      isOpen_interior).preimage (by fun_prop)
  -- A fixed time corridor works for all sufficiently small parameter/transverse pairs.
  obtain ⟨V, W, hV, h0V, _, hW⟩ := finiteCompactTube
    ((0 : Parameters s), (0 : ℝ)) univ isOpen_univ (mem_univ _)
    (fun _ : Unit ↦ Icc a 0) (fun _ ↦ isCompact_Icc)
    (fun _ ↦ O) (fun _ ↦ hO) (fun _ t ht ↦ hsegment t ht)
  obtain ⟨hWopen, hIW, hVW⟩ := hW ()
  obtain ⟨l, r, ⟨hla, har⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hWopen.mem_nhds (hIW ⟨le_rfl, ha.le⟩))
  have htimeW : Ioc l 0 ⊆ W () := by
    intro t ht
    by_cases hta : a ≤ t
    · exact hIW ⟨hta, ht.2⟩
    · exact hlr ⟨ht.1, (lt_of_not_ge hta).trans har⟩
  let f : Parameters s × ℝ → Parameters s × Plane :=
    fun z ↦ (z.1, G.H k z.1 (z.2, G.v k))
  let c : Parameters s × ℝ → Parameters s × (ℝ × ℝ) := fun z ↦ e.symm (f z)
  obtain ⟨hu, hv, _, _, hH, _, _, _, _, _, hface, _⟩ := G.charts k
  have hf : ContinuousAt f (0, 0) := by
    have hchart := hH.continuousOn.continuousAt
      ((G.parameters_open.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
        (show ((0 : Parameters s), ((0 : ℝ), G.v k)) ∈
            G.D.parameters ×ˢ
              (Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)) from
          ⟨G.zero_mem, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))
    have hj : ContinuousAt
        (fun z : Parameters s × ℝ ↦ (z.1, (z.2, G.v k))) (0, 0) := by fun_prop
    exact continuousAt_fst.prodMk (hchart.comp_of_eq hj rfl)
  have hfbase : f (0, 0) ∈ e.target := by
    apply hbase
    apply Or.inl
    apply interior_subset
    change G.H k 0 (0, G.v k) ∈ _
    rw [hface]
    exact G.outgoing_interior k _ ⟨le_rfl, (G.D.outgoingCut_mem k).2.le⟩
  have hc : ContinuousAt c (0, 0) :=
    (e.symm.continuousAt hfbase).comp hf
  have hcbase : c (0, 0) = (0, (a, 0)) := hinitial
  have hcn : {z : Parameters s × ℝ |
      z.1 ∈ G.D.parameters ∧ f z ∈ e.target ∧
      (z.1, (c z).2.2) ∈ V ∧ (c z).2.1 ∈ Ioo l 0 ∧
      (c z).2.2 ∈ Ioo (-σ.radius) σ.radius} ∈ nhds (0, 0) := by
    have hvary : ContinuousAt (fun z : Parameters s × ℝ ↦ (z.1, (c z).2.2)) (0, 0) :=
      continuousAt_fst.prodMk hc.snd.snd
    have h1 : {z : Parameters s × ℝ | z.1 ∈ G.D.parameters} ∈ nhds (0, 0) :=
      continuousAt_fst (G.parameters_open.mem_nhds G.zero_mem)
    have h2 := hf (e.open_target.mem_nhds hfbase)
    have h3 := hvary (by simpa only [hcbase] using hV.mem_nhds h0V)
    have h4 := hc.snd.fst (by simpa only [hcbase] using Ioo_mem_nhds hla ha)
    have h5 := hc.snd.snd (by
      simpa only [hcbase] using Ioo_mem_nhds (neg_neg_of_pos σ.radius_pos) σ.radius_pos)
    filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
    exact ⟨hz1, hz2, hz3, hz4, hz5⟩
  rw [nhds_prod_eq] at hcn
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hcn
  obtain ⟨U, hUA, hU, h0U⟩ := mem_nhds_iff.mp hA
  obtain ⟨b₁, b₂, ⟨hb₁, hb₂⟩, hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  let δ := min (-b₁) b₂
  have hδ : 0 < δ := lt_min (neg_pos.mpr hb₁) hb₂
  have hgood (p : Parameters s) (hp : p ∈ U) (b : ℝ) (hbδ : b ∈ Ioo (-δ) δ) :=
    hAB (show (p, b) ∈ A ×ˢ B from ⟨hUA hp, hb
      ⟨by have := min_le_left (-b₁) b₂; dsimp [δ] at hbδ; linarith [hbδ.1],
        hbδ.2.trans_le (min_le_right _ _)⟩⟩)
  refine ⟨U, δ, hU, h0U, ?_, hδ, ?_⟩
  · intro p hp
    exact (hgood p hp 0 ⟨neg_neg_of_pos hδ, hδ⟩).1
  · intro p hp b hbδ
    obtain ⟨hpD, hftarget, hcV, hca, hcr⟩ := hgood p hp b hbδ
    let t₀ := (c (p, b)).2.1
    let z := (c (p, b)).2.2
    let path : ℝ → Plane := fun t ↦ (e (p, (t₀ + t, z))).2
    have hpathmem (t : ℝ) (ht : t ∈ Icc 0 (-t₀)) :
        (p, (t₀ + t, z)) ∈ e.source ∧ path t ∈ interior (G.K.outgoing k) := by
      apply hVW (a := ((p, z), t₀ + t))
      exact ⟨hcV, htimeW ⟨by dsimp [t₀]; linarith [hca.1, ht.1], by linarith [ht.2]⟩⟩
    refine ⟨z, -t₀, path, hcr, neg_pos.mpr hca.2, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hm := (hpathmem t ht).1
      rw [hsource] at hm
      have hd := (htube p hpD (t₀ + t) hm.2.1 z hm.2.2).scomp t
        ((hasDerivAt_id t).const_add t₀)
      simpa only [one_smul, mul_one, Function.comp_def] using hd.hasDerivWithinAt
    · have heq : (p, (t₀, z)) = c (p, b) := by
        apply Prod.ext
        · exact (hback _ hftarget).symm
        · rfl
      change (e (p, (t₀ + 0, z))).2 = _
      rw [add_zero, heq, e.right_inv hftarget]
    · have hm := (hpathmem 0 ⟨le_rfl, (neg_pos.mpr hca.2).le⟩).1
      rw [hsource] at hm
      change (e (p, (t₀ + -t₀, z))).2 = _
      rw [add_neg_cancel]
      exact hsection p hpD z hm.2.2
    · intro t ht
      exact interior_subset (hpathmem t ht).2

end Hilbert16.HostCyclicPassage
