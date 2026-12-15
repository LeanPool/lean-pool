/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.OutgoingTubeReference
public import LeanPool.Hilbert16.Topology.FiniteCompactTube

/-! # Smooth supported transport from the original outgoing face
Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- A smooth moving face through the nominal outgoing cut has a smooth tube exit
coordinate and positive-time trajectories in the prescribed outgoing support.
No transversality or moving separatrix identification is asserted here.

Source: manuscript §2.4, lines 269–280. DAG: G11_OutgoingTubeTransport.
Proof: the reference tube lemma supplies the compact segment at transverse
coordinate zero. The compact tube lemma enlarges it to one common time corridor
for nearby parameters and transverse coordinates. Continuity of the inverse tube
coordinates of the face gives a product neighborhood whose starting times are
negative and lie in that corridor, and whose transverse coordinates lie inside
the retained section. The path is the tube evaluated at starting time plus physical
time. The supplied tube derivative proves the ODE, and its inverse and zero-time
slice prove the two endpoints. Smoothness is composition of the smooth face and
smooth inverse tube on their open domains. -/
theorem outgoingTubeTransport {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (k : Edge s)
    (tube : OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : ℝ)
    (htube : lo < 0 ∧ 0 < hi ∧ 0 < width ∧
        (tube).source =
          D.parameters ×ˢ (Ioo (lo) (hi) ×ˢ Ioo (-width) (width)) ∧
        ContDiffOn ℝ ∞ (tube) (tube).source ∧
        ContDiffOn ℝ ∞ (tube).symm (tube).target ∧
        (∀ z ∈ (tube).source, (tube z).1 = z.1) ∧
        (∀ z ∈ (tube).target, ((tube).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing k ∪ N.incoming (ChebyshevGeometry.next k)) ⊆
          (tube).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width) (width),
          (tube (p, (0, r))).2 = (D.localData k).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo) (hi),
          ∀ r ∈ Ioo (-width) (width),
            HasDerivAt (fun a ↦ (tube (p, (a, r))).2)
              (parameterField d T p (tube (p, (t, r))).2) t))
    (f : Parameters s × ℝ → Plane) (R : ℝ) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (D.parameters ×ˢ Ioo (-R) R))
    (hf0 : f (0, 0) = HostSectionGaps.edgePoint d k (D.outgoingCut k)) :
    ∃ (U : Set (Parameters s)) (r : ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ D.parameters ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦
        (tube.symm (z.1, f z)).2.2) (U ×ˢ Ioo (-r) r) ∧
      (tube.symm (0, f (0, 0))).2.2 = 0 ∧
      ∀ p ∈ U, ∀ b ∈ Ioo (-r) r,
        (tube.symm (p, f (p, b))).2.2 ∈
          Ioo (-(D.localData k).crossSection.radius) (D.localData k).crossSection.radius ∧
        ∃ (time : ℝ) (path : ℝ → Plane), 0 < time ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
          path 0 = f (p, b) ∧
          path time = (D.localData k).crossSection.parametrization
            (tube.symm (p, f (p, b))).2.2 ∧
          ∀ t ∈ Icc 0 time, path t ∈ N.outgoing k := by
  -- Use the regular tube already supplied by G; no new local passage is required.
  obtain ⟨a, ha, hinitial, hsegment⟩ := outgoingTubeReference hT D N k tube lo hi width htube
  obtain ⟨hl, hh, hw, hsource, _, hinvsmooth, hparam, hback, hbase, hsection, htube⟩ := htube
  let e := tube
  let σ := (D.localData k).crossSection
  let O : Set ((Parameters s × ℝ) × ℝ) :=
    {z | (z.1.1, (z.2, z.1.2)) ∈ e.source ∧
      (e (z.1.1, (z.2, z.1.2))).2 ∈ N.outgoing k}
  have hO : IsOpen O := by
    exact ((e.continuousOn.snd).isOpen_inter_preimage e.open_source
      (N.outgoing_open k)).preimage (by fun_prop)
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
  let F : Parameters s × ℝ → Parameters s × Plane := fun z ↦ (z.1, f z)
  let c : Parameters s × ℝ → Parameters s × (ℝ × ℝ) := fun z ↦ e.symm (F z)
  have hfcont : ContinuousAt F (0, 0) :=
    continuousAt_fst.prodMk (hf.continuousOn.continuousAt
      (((D.localData k).parameters_open.prod isOpen_Ioo).mem_nhds
        ⟨(D.localData k).zero_mem, neg_neg_of_pos hR, hR⟩))
  have hfbase : F (0, 0) ∈ e.target := by
    apply hbase
    refine ⟨(D.localData k).zero_mem, Or.inl ?_⟩
    change f (0, 0) ∈ _
    rw [hf0]
    exact N.outgoing_reference k _ ⟨le_rfl, (D.outgoingCut_mem k).2.le⟩
  have hc : ContinuousAt c (0, 0) :=
    (e.symm.continuousAt hfbase).comp hfcont
  have hcbase : c (0, 0) = (0, (a, 0)) := by simpa only [c, F, hf0] using hinitial
  have hcn : {z : Parameters s × ℝ |
      z ∈ D.parameters ×ˢ Ioo (-R) R ∧ F z ∈ e.target ∧
      (z.1, (c z).2.2) ∈ V ∧ (c z).2.1 ∈ Ioo l 0 ∧
      (c z).2.2 ∈ Ioo (-σ.radius) σ.radius} ∈ nhds (0, 0) := by
    have hvary : ContinuousAt (fun z : Parameters s × ℝ ↦ (z.1, (c z).2.2)) (0, 0) :=
      continuousAt_fst.prodMk hc.snd.snd
    have h1 : D.parameters ×ˢ Ioo (-R) R ∈ nhds ((0 : Parameters s), (0 : ℝ)) :=
      ((D.localData k).parameters_open.prod isOpen_Ioo).mem_nhds
        ⟨(D.localData k).zero_mem, neg_neg_of_pos hR, hR⟩
    have h2 := hfcont (e.open_target.mem_nhds hfbase)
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
  refine ⟨U, δ, hU, h0U, ?_, hδ, ?_, ?_, ?_⟩
  · intro p hp
    exact (hgood p hp 0 ⟨neg_neg_of_pos hδ, hδ⟩).1.1
  · apply (hinvsmooth.comp (s := U ×ˢ Ioo (-δ) δ)
      ((contDiffOn_fst.prodMk hf).mono (fun z (hz : z ∈ U ×ˢ Ioo (-δ) δ) ↦ (hgood z.1 hz.1
        z.2 hz.2).1))
      (fun z hz ↦ (hgood z.1 hz.1 z.2 hz.2).2.1)).snd.snd
  · exact congrArg (fun z ↦ z.2.2) hcbase
  · intro p hp b hbδ
    obtain ⟨hpstrip, hftarget, hcV, hca, hcr⟩ := hgood p hp b hbδ
    have hpD := hpstrip.1
    let t₀ := (c (p, b)).2.1
    let z := (c (p, b)).2.2
    let path : ℝ → Plane := fun t ↦ (e (p, (t₀ + t, z))).2
    have hpathmem (t : ℝ) (ht : t ∈ Icc 0 (-t₀)) :
        (p, (t₀ + t, z)) ∈ e.source ∧ path t ∈ N.outgoing k := by
      apply hVW (a := ((p, z), t₀ + t))
      exact ⟨hcV, htimeW ⟨by dsimp [t₀]; linarith [hca.1, ht.1], by linarith [ht.2]⟩⟩
    refine ⟨hcr, -t₀, path, neg_pos.mpr hca.2, ?_, ?_, ?_, ?_⟩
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
      exact (hpathmem t ht).2

end Hilbert16.HostCyclicPassage
