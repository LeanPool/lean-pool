/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostChartCoordinatePassage
public import LeanPool.Hilbert16.Proof.Analysis.SmoothMonotoneFirstExit

/-! # Smooth positive-input exit maps and flight times in a source saddle chart
Source: manuscript §2.4, lines 265–274; PROOF_ROUTE Section 2 item 4.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- The selected positive-quadrant exit map and its uniquely determined flight time
are jointly smooth away from input zero.

Source: §2.4, lines 265–274, expanded finite-time regularity argument.
DAG: G11_HostChartPassageSmooth. Proof to be formalized:
Fix (p,t) in the open parameter/positive-input product and choose its supplied path.
The exit identity and pre-exit bounds put its closed image in a compact positive
rectangle strictly inside the chart square. On an open neighborhood of this image
the coordinate field (-u*A(p,u,v),v*B(p,u,v)) is smooth and its vertical component
is strictly positive. The horizontal component is strictly negative. Apply
localPassage to the fixed coordinate cuts (u,t+x) and (corner(p,t)+y,v), with the
chosen reference path, after shrinking signed section radii. Their determinants
are nonzero by these two component signs. This gives smooth local exit coordinates
and a positive smooth local time. The compact reference path stays away from both
axes; smooth flow dependence preserves this for nearby inputs. Vertical monotonicity
makes the selected hit the first hit of v, and horizontal monotonicity yields the
same rectangle bounds. For any other supplied passage, ODE uniqueness applies on
the common interval; strict vertical monotonicity forces equal exit times and hence
equal exit coordinates. Thus the local exit map agrees with the SUPPLIED corner
function on the open input domain. The uniquely determined local times agree on
overlaps. Choose the time at each point by classical choice and extend it arbitrarily
outside the domain. Local equality with these smooth hitting times proves joint
smoothness of both functions; retain the original paths at the unique chosen times.
No compactness of the positive-input interval, smoothness at zero, or boundedness
of the flight times is used. This argument applies to every supplied nominal chart;
orientation toward the source edges is irrelevant here. -/
theorem HostNominalSaddleChartData.passage_smooth
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    {k : Edge s} (C : HostNominalSaddleChartData D₀ k)
    (U : Set (Parameters s)) (hU : IsOpen U) (hUC : U ⊆ C.W)
    {m : ℕ} (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
    (u v t₀ : ℝ) (hu : 0 < u) (hur : u < C.radius)
    (hv : 0 < v) (hvr : v < C.radius)
    (corner : (Fin m → ℝ) → ℝ → ℝ)
    (hpass : ∀ p ∈ U, ∀ t ∈ Ioo 0 t₀, ∃ S path,
      C.IsCoordinatePassage p u v t (corner (E p) t) S path) :
    ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ corner z.1 z.2)
        ((E '' U) ×ˢ Ioo 0 t₀) ∧
      ∃ b : (Fin m → ℝ) → ℝ → ℝ,
        ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ ↦ b z.1 z.2)
          ((E '' U) ×ˢ Ioo 0 t₀) ∧
        ∀ p ∈ U, ∀ t ∈ Ioo 0 t₀, ∃ path,
          C.IsCoordinatePassage p u v t (corner (E p) t) (b (E p) t) path := by
  classical
  obtain ⟨hW, _, _, _, hc, _, _, _, hA, hB, hbounds, _⟩ := C.valid
  have hradius : 0 < C.radius := hu.trans hur
  let I : Set (Parameters s × ℝ) := U ×ˢ Ioo 0 t₀
  have hchoice : ∀ q : Parameters s × ℝ, ∃ S path, q ∈ I →
      C.IsCoordinatePassage q.1 u v q.2 (corner (E q.1) q.2) S path := by
    intro q
    by_cases hq : q ∈ I
    · obtain ⟨S, path, h⟩ := hpass q.1 hq.1 q.2 hq.2
      exact ⟨S, path, fun _ ↦ h⟩
    · exact ⟨0, fun _ ↦ 0, fun h ↦ (hq h).elim⟩
  choose S path hS using hchoice
  let box : Set (ℝ × ℝ) := Ioo 0 C.radius ×ˢ Ioo 0 C.radius
  let Ω : Set ((Parameters s × ℝ) × (ℝ × ℝ)) :=
    {z | z.1.1 ∈ C.W ∧ z.2 ∈ box}
  let X : (Parameters s × ℝ) → (ℝ × ℝ) → ℝ × ℝ :=
    fun q z ↦ (-z.1 * C.A q.1 z, z.2 * C.B q.1 z)
  have hbox : box ⊆ Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius := by
    intro z hz
    exact ⟨⟨(neg_lt_zero.mpr hradius).trans hz.1.1, hz.1.2⟩,
      ⟨(neg_lt_zero.mpr hradius).trans hz.2.1, hz.2.2⟩⟩
  have hΩ : IsOpen Ω :=
    (hW.preimage continuous_fst.fst).inter
      ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_snd)
  have hmap : MapsTo (fun z : (Parameters s × ℝ) × (ℝ × ℝ) ↦ (z.1.1, z.2))
      Ω (C.W ×ˢ (Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius)) :=
    fun _ hz ↦ ⟨hz.1, hbox hz.2⟩
  have hAs := hA.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) hmap
  have hBs := hB.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) hmap
  have hX : ContDiffOn ℝ ∞ (fun z : (Parameters s × ℝ) × (ℝ × ℝ) ↦ X z.1 z.2) Ω :=
    (contDiffOn_snd.fst.neg.mul hAs).prodMk (contDiffOn_snd.snd.mul hBs)
  have hpos (q) (z) (hz : (q, z) ∈ Ω) : 0 < (X q z).2 :=
    mul_pos hz.2.2.1 (hc.trans_le ((hbounds q.1 hz.1).2 z (hbox hz.2)).2.1)
  have hpaths (q) (hq : q ∈ I) :
      ∃ γ : ℝ → ℝ × ℝ,
        0 < S q ∧ γ 0 = (u, q.2) ∧ γ (S q) = (corner (E q.1) q.2, v) ∧
        (corner (E q.1) q.2, v).2 = v ∧
        (∀ r ∈ Icc 0 (S q), HasDerivAt γ (X q (γ r)) r) ∧
        (∀ r ∈ Icc 0 (S q), (q, γ r) ∈ Ω) ∧
        (∀ r ∈ Ico 0 (S q), (γ r).2 < v) := by
    obtain ⟨hSq, hstart, hend, hz, hzu, hpre, hode⟩ := hS q hq
    refine ⟨path q, hSq, hstart, hend, rfl, hode, ?_,
      fun r hr ↦ (hpre r hr).2.2.2⟩
    intro r hr
    refine ⟨hUC hq.1, ?_⟩
    rcases lt_or_eq_of_le hr.2 with hlt | he
    · obtain ⟨hx, hxu, hy, hyv⟩ := hpre r ⟨hr.1, hlt⟩
      exact ⟨⟨hx, hxu.trans_lt hur⟩, ⟨hy, hyv.trans hvr⟩⟩
    · rw [he, hend]
      exact ⟨⟨hz, hzu.trans hur⟩, hv, hvr⟩
  obtain ⟨hexit, htime⟩ := smoothMonotoneFirstExit I Ω X (hU.prod isOpen_Ioo) hΩ hX
    hpos (fun q ↦ (u, q.2)) (fun q ↦ (corner (E q.1) q.2, v)) S v
    (contDiffOn_const.prodMk contDiffOn_snd) hpaths
  have hpull : ContDiff ℝ ∞
      (fun z : (Fin m → ℝ) × ℝ ↦ (E.symm z.1, z.2)) :=
    (E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hpullmaps : MapsTo (fun z : (Fin m → ℝ) × ℝ ↦ (E.symm z.1, z.2))
      ((E '' U) ×ˢ Ioo 0 t₀) I := by
    rintro ⟨y, t⟩ ⟨⟨p, hp, rfl⟩, ht⟩
    exact ⟨by simpa using hp, ht⟩
  refine ⟨?_, fun y t ↦ S (E.symm y, t),
    htime.comp hpull.contDiffOn hpullmaps, ?_⟩
  · simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      hexit.fst.comp hpull.contDiffOn hpullmaps
  · intro p hp t ht
    refine ⟨path (p, t), ?_⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hS (p, t) ⟨hp, ht⟩

end Hilbert16.HostCyclicPassage
