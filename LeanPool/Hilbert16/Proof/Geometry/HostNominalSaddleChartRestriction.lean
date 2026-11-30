/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData

/-! # Restricting the square of an exact saddle chart

Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- A smaller positive square preserves the entire exact-field chart interface.

Source: §2.4, lines 253–274, the local cuts in the forward passage construction.
DAG: G11B_HostNominalSaddleChartRestriction.
Proof: restrict smoothness and the field identity to the smaller square. In each
contracting time direction the exponential bound is at most the initial absolute
coordinate, so every supplied half-orbit stays in the smaller square. Its derivative
and limit remain unchanged. A path confined to the smaller image is confined to the
old image, so both axis-characterization clauses restrict as well. -/
theorem HostNominalSaddleChartData.restrictRadius
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.radius) :
    ∃ C' : HostNominalSaddleChartData D₀ k,
      C'.W = C.W ∧ C'.radius = r ∧ C'.c = C.c ∧
      C'.H = C.H ∧ C'.A = C.A ∧ C'.B = C.B := by
  have hI : Ioo (-r) r ⊆ Ioo (-C.radius) C.radius := by
    intro x hx
    exact ⟨lt_of_le_of_lt (neg_le_neg hrC) hx.1, hx.2.trans_le hrC⟩
  have hbox : Ioo (-r) r ×ˢ Ioo (-r) r ⊆
      Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius :=
    fun z hz ↦ ⟨hI hz.1, hI hz.2⟩
  obtain ⟨hW, h0, hsub, _, hc, hsrc, hH, hinv, hA, hB, hfield,
    hstable, hunstable, hforward, hbackward⟩ := C.valid
  refine ⟨⟨C.W, r, C.c, C.H, C.A, C.B, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hW, h0, hsub, hr, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp ↦ ⟨hbox.trans (hsrc p hp).1, (hsrc p hp).2⟩
  · exact hH.mono (fun z hz ↦ ⟨hz.1, hbox hz.2⟩)
  · exact hinv.mono (fun z hz ↦ ⟨hz.1, image_mono hbox hz.2⟩)
  · exact hA.mono (fun z hz ↦ ⟨hz.1, hbox hz.2⟩)
  · exact hB.mono (fun z hz ↦ ⟨hz.1, hbox hz.2⟩)
  · exact fun p hp ↦ ⟨(hfield p hp).1, fun z hz ↦ (hfield p hp).2 z (hbox hz)⟩
  · intro p hp a ha
    obtain ⟨u, hu0, hu, hlim⟩ := hstable p hp a (hI ha)
    refine ⟨u, hu0, ?_, hlim⟩
    intro t ht
    obtain ⟨_, hd, hpath, hbound⟩ := hu t ht
    refine ⟨?_, hd, hpath, hbound⟩
    have he : Real.exp (-C.c * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
    apply abs_lt.mp
    exact (hbound.trans (by simpa using mul_le_mul_of_nonneg_left he (abs_nonneg a))).trans_lt
      (abs_lt.mpr ha)
  · intro p hp a ha
    obtain ⟨v, hv0, hv, hlim⟩ := hunstable p hp a (hI ha)
    refine ⟨v, hv0, ?_, hlim⟩
    intro t ht
    obtain ⟨_, hd, hpath, hbound⟩ := hv t ht
    refine ⟨?_, hd, hpath, hbound⟩
    have he : Real.exp (C.c * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hc.le ht)
    apply abs_lt.mp
    exact (hbound.trans (by simpa using mul_le_mul_of_nonneg_left he (abs_nonneg a))).trans_lt
      (abs_lt.mpr ha)
  · exact fun p hp path hh ↦ hforward p hp path
      (fun t ht ↦ ⟨image_mono hbox (hh t ht).1, (hh t ht).2⟩)
  · exact fun p hp path hh ↦ hbackward p hp path
      (fun t ht ↦ ⟨image_mono hbox (hh t ht).1, (hh t ht).2⟩)

end Hilbert16.HostCyclicPassage
