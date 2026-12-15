/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalIncidentTails
public import LeanPool.Hilbert16.Proof.Analysis.SignedConnectedZeroLimit

/-! # Fixed orientations and small axis segments on the actual incident edges

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Each nominal chart has fixed signs for which sufficiently short positive axis
segments lie on the actual incoming and outgoing open source edges.

Source: §2.4, lines 253–280, expanding the axis orientation and face-center choice
in the omitted cyclic neighborhood construction. DAG: G11B_HostNominalSignedAxes.
Proof: take the actual incident trajectories supplied by hostNominalIncidentTails.
On the two tails the inverse coordinates are continuous, nonzero and converge to
zero. Connectedness fixes a single sign on each tail. The intermediate value theorem
then gives every smaller signed coordinate on that tail. Choose half the signed
coordinate at its finite endpoint; it is positive and smaller than the chart radius.
The tail identities put both small signed axis segments in the exact open edge ranges.
This asserts no interior-quadrant inclusion and makes no choice of perturbed branches. -/
theorem hostNominalSignedAxes {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) :
    ∃ εin εout a b : ℝ,
      (εin = 1 ∨ εin = -1) ∧ (εout = 1 ∨ εout = -1) ∧
      0 < a ∧ a < C.radius ∧ 0 < b ∧ b < C.radius ∧
      (∀ x ∈ Ioc 0 a, C.H 0 (εin * x, 0) ∈
        HostSectionGaps.edgePoint d (previous k) '' Ioo 0 1) ∧
      (∀ y ∈ Ioc 0 b, C.H 0 (0, εout * y) ∈
        HostSectionGaps.edgePoint d k '' Ioo 0 1) := by
  obtain ⟨incoming, outgoing, _, _, hinrange, houtrange, hinODE, houtODE,
    huLim, hvLim, tin, tout, hin, hout⟩ := hostNominalIncidentTails d T hT C
  let u : ℝ → ℝ := fun t ↦ ((C.H 0).symm (incoming t)).1
  let v : ℝ → ℝ := fun t ↦ ((C.H 0).symm (outgoing t)).2
  change Tendsto u atTop (𝓝 0) at huLim
  change Tendsto v atBot (𝓝 0) at hvLim
  change ∀ t ≥ tin, u t ∈ Ioo (-C.radius) C.radius ∧ u t ≠ 0 ∧
    incoming t = C.H 0 (u t, 0) at hin
  change ∀ t ≤ tout, v t ∈ Ioo (-C.radius) C.radius ∧ v t ≠ 0 ∧
    outgoing t = C.H 0 (0, v t) at hout
  obtain ⟨_, h0, _, hr, _, hsource, _⟩ := C.valid
  have hz : (0 : ℝ) ∈ Ioo (-C.radius) C.radius := ⟨by linarith, hr⟩
  have hinTarget (t : ℝ) (ht : t ∈ Ici tin) : incoming t ∈ (C.H 0).target := by
    rw [(hin t ht).2.2]
    exact (C.H 0).map_source ((hsource 0 h0).1 ⟨(hin t ht).1, hz⟩)
  have houtTarget (t : ℝ) (ht : t ∈ Iic tout) : outgoing t ∈ (C.H 0).target := by
    rw [(hout t ht).2.2]
    exact (C.H 0).map_source ((hsource 0 h0).1 ⟨hz, (hout t ht).1⟩)
  have huCont : ContinuousOn u (Ici tin) :=
    continuous_fst.comp_continuousOn ((C.H 0).continuousOn_symm.comp
      (fun t _ ↦ (hinODE t).continuousAt.continuousWithinAt) hinTarget)
  have hvCont : ContinuousOn v (Iic tout) :=
    continuous_snd.comp_continuousOn ((C.H 0).continuousOn_symm.comp
      (fun t _ ↦ (houtODE t).continuousAt.continuousWithinAt) houtTarget)
  obtain ⟨εin, hεin, hupos, huRange⟩ := signedConnectedZeroLimit
    isPreconnected_Ici huCont (fun t ht ↦ (hin t ht).2.1)
    (le_principal_iff.mpr (eventually_ge_atTop tin)) huLim tin self_mem_Ici
  obtain ⟨εout, hεout, hvpos, hvRange⟩ := signedConnectedZeroLimit
    isPreconnected_Iic hvCont (fun t ht ↦ (hout t ht).2.1)
    (le_principal_iff.mpr (eventually_le_atBot tout)) hvLim tout self_mem_Iic
  have hu0 := hupos tin self_mem_Ici
  have hv0 := hvpos tout self_mem_Iic
  have hur : εin * u tin < C.radius := by
    have h := (hin tin le_rfl).1
    rcases hεin with he | he <;> rw [he] <;>
      simp only [one_mul, neg_one_mul] <;> linarith [h.1, h.2]
  have hvr : εout * v tout < C.radius := by
    have h := (hout tout le_rfl).1
    rcases hεout with he | he <;> rw [he] <;>
      simp only [one_mul, neg_one_mul] <;> linarith [h.1, h.2]
  refine ⟨εin, εout, εin * u tin / 2, εout * v tout / 2, hεin, hεout,
    by positivity, by linarith, by positivity, by linarith, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, htx⟩ := huRange ⟨hx.1, by linarith [hx.2]⟩
    have hcoord : u t = εin * x := by
      rcases hεin with he | he <;> simp only [he, one_mul, neg_one_mul] at htx ⊢ <;> linarith
    have hpath : incoming t = C.H 0 (εin * x, 0) := by
      rw [(hin t ht).2.2, hcoord]
    rw [← hpath, ← hinrange]
    exact mem_range_self t
  · intro y hy
    obtain ⟨t, ht, hty⟩ := hvRange ⟨hy.1, by linarith [hy.2]⟩
    have hcoord : v t = εout * y := by
      rcases hεout with he | he <;> simp only [he, one_mul, neg_one_mul] at hty ⊢ <;> linarith
    have hpath : outgoing t = C.H 0 (0, εout * y) := by
      rw [(hout t ht).2.2, hcoord]
    rw [← hpath, ← houtrange]
    exact mem_range_self t

end Hilbert16.HostCyclicPassage
