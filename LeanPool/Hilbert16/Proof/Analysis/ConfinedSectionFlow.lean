/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith

/-!
# Actual trajectories from a moving section in a prescribed corridor

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`G09E_LocalPassageConstruction`, step 2.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- Construct jointly smooth section trajectories on an open time strip extending past
both ends of the reference segment, all confined to the interior of a prescribed set.

Source: source §2.4, lines 269–274, expanded in local-passage construction step 2.
Proof: lift the autonomous domain to parameter/time/state space and apply smooth ODE
dependence on [0,T]. Compose its initial data with (p,0,i(p,x)). This gives a smooth
family on an open neighborhood of (p₀,0) times a common time interval. The extended
reference solution is in interior C on [0,T]. Its inverse image of interior C is open,
so a positive thickening of this compact interval remains there. Use half that margin
to obtain a larger closed interval. Compactness of this larger interval then supplies
one open neighborhood of (p₀,0) on which every trajectory stays in interior C throughout
it. Restrict to the interior time strip. The initial identity, ODE and reference equality
are inherited from the actual flow, including ordinary derivatives at both original
endpoints. No injectivity or transversality of the section or orbit is required here.
-/
theorem confinedSectionFlow
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (p₀ : Q) (Ω : Set (Q × (ℝ × ℝ)))
    (X : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hU : IsOpen U) (hp₀ : p₀ ∈ U) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (T : ℝ) (γ : ℝ → ℝ × ℝ) (hT : 0 < T)
    (hγode : ∀ t ∈ Icc 0 T, HasDerivAt γ (X p₀ (γ t)) t)
    (hγΩ : ∀ t ∈ Icc 0 T, (p₀, γ t) ∈ Ω)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (i : Q → ℝ → ℝ × ℝ)
    (hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (hi_base : i p₀ 0 = γ 0)
    (C : Set (ℝ × ℝ)) (hγC : ∀ t ∈ Icc 0 T, γ t ∈ interior C) :
    ∃ (A : Set (Q × ℝ)) (d : ℝ) (c : Q → ℝ → ℝ → ℝ × ℝ),
      IsOpen A ∧ (p₀, 0) ∈ A ∧ A ⊆ U ×ˢ Ioo (-r₀) r₀ ∧ 0 < d ∧
      ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2)
        (A ×ˢ Ioo (-d) (T + d)) ∧
      (∀ z ∈ A, c z.1 z.2 0 = i z.1 z.2) ∧
      (∀ z ∈ A, ∀ t ∈ Ioo (-d) (T + d),
        HasDerivAt (c z.1 z.2) (X z.1 (c z.1 z.2 t)) t) ∧
      (∀ z ∈ A, ∀ t ∈ Ioo (-d) (T + d), c z.1 z.2 t ∈ interior C) ∧
      (∀ t ∈ Icc 0 T, c p₀ 0 t = γ t) := by
  let Ω' : Set (Q × ℝ × (ℝ × ℝ)) := {z | (z.1, z.2.2) ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_fst.prodMk continuous_snd.snd)
  have hX' : ContDiffOn ℝ ∞
      (fun z : Q × ℝ × (ℝ × ℝ) ↦ X z.1 z.2.2) Ω' :=
    hX.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun _ hz ↦ hz)
  obtain ⟨ε, W, Φ, hε, hW, hWbase, _, hΦ, hΦbase, _, hΦode, hΦref, _⟩ :=
    smoothODEDependence Ω' (fun p _ z ↦ X p z) hΩ' hX' 0 T 0 p₀ γ hT.le
      ⟨le_rfl, hT.le⟩ (fun t ht ↦ (hγode t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hγode t ⟨ht.1.le, ht.2.le⟩) hγΩ
  let J : Set ℝ := Ioo (0 - ε) (T + ε)
  let S := U ×ˢ Ioo (-r₀) r₀
  let g : Q × ℝ → Q × ℝ × (ℝ × ℝ) := fun z ↦ (z.1, 0, i z.1 z.2)
  have hg : ContDiffOn ℝ ∞ g S :=
    contDiffOn_fst.prodMk (contDiffOn_const.prodMk hi)
  let A₀ := S ∩ g ⁻¹' W
  have hA₀ : IsOpen A₀ :=
    hg.continuousOn.isOpen_inter_preimage (hU.prod isOpen_Ioo) hW
  have hbase : (p₀, (0 : ℝ)) ∈ A₀ := by
    refine ⟨⟨hp₀, ⟨neg_lt_zero.mpr hr₀, hr₀⟩⟩, ?_⟩
    change (p₀, 0, i p₀ 0) ∈ W
    simpa only [hi_base] using hWbase
  let c : Q → ℝ → ℝ → ℝ × ℝ := fun p x t ↦ Φ (g (p, x)) t
  have hc : ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2)
      (A₀ ×ˢ J) :=
    hΦ.comp ((hg.comp (s := A₀ ×ˢ J) contDiffOn_fst (fun _ hz ↦ hz.1.1)).prodMk contDiffOn_snd)
      (fun _ hz ↦ ⟨hz.1.2, hz.2⟩)
  have href (t) (ht : t ∈ Icc 0 T) : c p₀ 0 t = γ t := by
    simpa only [c, g, hi_base] using hΦref t ht
  have hcentral : ContinuousOn (c p₀ 0) J :=
    hc.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht ↦ ⟨hbase, ht⟩)
  let B : Set ℝ := J ∩ (c p₀ 0) ⁻¹' interior C
  have hB : IsOpen B := hcentral.isOpen_inter_preimage isOpen_Ioo isOpen_interior
  have hIB : Icc 0 T ⊆ B := by
    intro t ht
    refine ⟨?_, ?_⟩
    · constructor <;> linarith [ht.1, ht.2]
    · change c p₀ 0 t ∈ interior C
      rw [href t ht]
      exact hγC t ht
  obtain ⟨δ, hδ, hδB⟩ := isCompact_Icc.exists_thickening_subset_open hB hIB
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hKB : Icc (-d) (T + d) ⊆ B := by
    intro t ht
    apply hδB
    apply Metric.mem_thickening_iff.mpr
    by_cases ht0 : t < 0
    · refine ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg ht0]
      dsimp [d] at ht
      linarith [ht.1]
    · by_cases hTt : T < t
      · refine ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hTt)]
        dsimp [d] at ht
        linarith [ht.2]
      · exact ⟨t, ⟨le_of_not_gt ht0, le_of_not_gt hTt⟩, by simpa using hδ⟩
  let G := (A₀ ×ˢ J) ∩
    (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2) ⁻¹' interior C
  have hG : IsOpen G := hc.continuousOn.isOpen_inter_preimage
    (hA₀.prod isOpen_Ioo) isOpen_interior
  have hev : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ∀ t ∈ Icc (-d) (T + d), (z, t) ∈ G :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun t ht ↦ hG.mem_nhds ⟨⟨hbase, (hKB ht).1⟩, (hKB ht).2⟩)
  obtain ⟨A, hAsub, hA, hpA⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hA₀.mem_nhds hbase) hev)
  have hAA₀ : A ⊆ A₀ := fun _ hz ↦ (hAsub hz).1
  have htime : Ioo (-d) (T + d) ⊆ J :=
    fun _ ht ↦ (hKB ⟨ht.1.le, ht.2.le⟩).1
  refine ⟨A, d, c, hA, hpA, (fun _ hz ↦ (hAA₀ hz).1), hd,
    hc.mono (prod_mono hAA₀ htime), ?_, ?_, ?_, href⟩
  · intro z hz
    exact hΦbase (g z) (hAA₀ hz).2
  · intro z hz t ht
    exact hΦode (g z) (hAA₀ hz).2 t (htime ht)
  · intro z hz t ht
    exact ((hAsub hz).2 t ⟨ht.1.le, ht.2.le⟩).2

end Hilbert16
