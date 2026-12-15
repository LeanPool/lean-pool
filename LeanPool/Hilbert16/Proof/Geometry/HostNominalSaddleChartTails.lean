/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData

/-! # Identifying incident tails in a supplied exact-field saddle chart

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This proves the tail-identification step before choosing the signs of the two axes.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Complete incident orbits approaching a corner eventually lie on the corresponding
punctured coordinate axes of any supplied exact-field chart. Their inverse coordinates
converge to zero. No orientation of the chart axes is assumed.

Source: §2.4, lines 253–280, expanding the omitted identification of the straightened
invariant axes with the incident edges. DAG: G11B_HostNominalSaddleChartTails.
Proof: the image of the open chart box is an open neighborhood of the corner. Each
endpoint limit puts a whole orbit tail in this image. At each point of the forward
tail, translate time to zero and apply forward confinement; the unstable coordinate
vanishes. Backward confinement does the same for the stable coordinate on the backward
tail. The inverse identities recover the physical orbit from these coordinates and
show that the remaining coordinate is nonzero, since the orbit avoids the corner.
Continuity of the inverse chart at the corner gives both coordinate limits. -/
theorem HostNominalSaddleChartData.incident_tails
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) (p : Parameters s) (hp : p ∈ C.W)
    (incoming outgoing : ℝ → Plane)
    (hinODE : ∀ t, HasDerivAt incoming (parameterField d T p (incoming t)) t)
    (houtODE : ∀ t, HasDerivAt outgoing (parameterField d T p (outgoing t)) t)
    (hinLimit : Tendsto incoming atTop (𝓝 (HostSectionGaps.vertexPoint d k)))
    (houtLimit : Tendsto outgoing atBot (𝓝 (HostSectionGaps.vertexPoint d k)))
    (hinNe : ∀ t, incoming t ≠ HostSectionGaps.vertexPoint d k)
    (houtNe : ∀ t, outgoing t ≠ HostSectionGaps.vertexPoint d k) :
    let u := fun t ↦ ((C.H p).symm (incoming t)).1
    let v := fun t ↦ ((C.H p).symm (outgoing t)).2
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atBot (𝓝 0) ∧
      ∃ tin tout : ℝ,
        (∀ t ≥ tin, u t ∈ Ioo (-C.radius) C.radius ∧ u t ≠ 0 ∧
          incoming t = C.H p (u t, 0)) ∧
        (∀ t ≤ tout, v t ∈ Ioo (-C.radius) C.radius ∧ v t ≠ 0 ∧
          outgoing t = C.H p (0, v t)) := by
  dsimp only
  obtain ⟨_, _, _, hr, _, hsource, _, _, _, _, _, _, _, hforward, hbackward⟩ := C.valid
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hbox0 : (0 : ℝ × ℝ) ∈ box :=
    ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  have hsrc : box ⊆ (C.H p).source := (hsource p hp).1
  have hzero : C.H p 0 = HostSectionGaps.vertexPoint d k := (hsource p hp).2
  have hopen : IsOpen (C.H p '' box) :=
    (C.H p).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hsrc
  have hvertex : HostSectionGaps.vertexPoint d k ∈ C.H p '' box := ⟨0, hbox0, hzero⟩
  have htarget : HostSectionGaps.vertexPoint d k ∈ (C.H p).target := by
    rw [← hzero]
    exact (C.H p).map_source (hsrc hbox0)
  have hinv0 : (C.H p).symm (HostSectionGaps.vertexPoint d k) = 0 := by
    rw [← hzero, (C.H p).left_inv (hsrc hbox0)]
  have hcont := ((C.H p).continuousAt_symm htarget).tendsto
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_def, hinv0, Prod.fst_zero] using
      continuous_fst.continuousAt.tendsto.comp (hcont.comp hinLimit)
  · simpa only [Function.comp_def, hinv0, Prod.snd_zero] using
      continuous_snd.continuousAt.tendsto.comp (hcont.comp houtLimit)
  obtain ⟨tin, htin⟩ := eventually_atTop.mp (hinLimit.eventually (hopen.mem_nhds hvertex))
  obtain ⟨tout, htout⟩ := eventually_atBot.mp (houtLimit.eventually (hopen.mem_nhds hvertex))
  refine ⟨tin, tout, ?_, ?_⟩
  · intro t ht
    have hpath : ∀ a ∈ Ici (0 : ℝ), incoming (a + t) ∈ C.H p '' box ∧
        HasDerivAt (fun a ↦ incoming (a + t))
          (parameterField d T p (incoming (a + t))) a := by
      intro a ha
      refine ⟨htin _ (by have : 0 ≤ a := ha; linarith), ?_⟩
      have hshift : HasDerivAt (fun a : ℝ ↦ a + t) 1 a := by
        simpa using (hasDerivAt_id a).add_const t
      simpa only [Function.comp_def, one_smul] using (hinODE (a + t)).scomp a hshift
    have haxis := hforward p hp (fun a ↦ incoming (a + t)) hpath
    simp only [zero_add] at haxis
    obtain ⟨z, hz, heq⟩ := htin t ht
    have hinv : (C.H p).symm (incoming t) = z := by
      rw [← heq, (C.H p).left_inv (hsrc hz)]
    have hzaxis : z = (((C.H p).symm (incoming t)).1, 0) :=
      Prod.ext (congrArg Prod.fst hinv).symm (by simpa only [hinv] using haxis)
    have hrepr : incoming t = C.H p (((C.H p).symm (incoming t)).1, 0) := by
      rw [← hzaxis]
      exact heq.symm
    refine ⟨by simpa only [hinv] using hz.1, ?_, hrepr⟩
    intro h
    rw [h, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hzero] at hrepr
    exact hinNe t hrepr
  · intro t ht
    have hpath : ∀ a ∈ Iic (0 : ℝ), outgoing (a + t) ∈ C.H p '' box ∧
        HasDerivAt (fun a ↦ outgoing (a + t))
          (parameterField d T p (outgoing (a + t))) a := by
      intro a ha
      refine ⟨htout _ (by have : a ≤ 0 := ha; linarith), ?_⟩
      have hshift : HasDerivAt (fun a : ℝ ↦ a + t) 1 a := by
        simpa using (hasDerivAt_id a).add_const t
      simpa only [Function.comp_def, one_smul] using (houtODE (a + t)).scomp a hshift
    have haxis := hbackward p hp (fun a ↦ outgoing (a + t)) hpath
    simp only [zero_add] at haxis
    obtain ⟨z, hz, heq⟩ := htout t ht
    have hinv : (C.H p).symm (outgoing t) = z := by
      rw [← heq, (C.H p).left_inv (hsrc hz)]
    have hzaxis : z = (0, ((C.H p).symm (outgoing t)).2) :=
      Prod.ext (by simpa only [hinv] using haxis) (congrArg Prod.snd hinv).symm
    have hrepr : outgoing t = C.H p (0, ((C.H p).symm (outgoing t)).2) := by
      rw [← hzaxis]
      exact heq.symm
    refine ⟨by simpa only [hinv] using hz.2, ?_, hrepr⟩
    intro h
    rw [h, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hzero] at hrepr
    exact houtNe t hrepr

end Hilbert16.HostCyclicPassage
