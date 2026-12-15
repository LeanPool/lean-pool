/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import LeanPool.TopologyByExample.Spaces.Brooms
public import LeanPool.TopologyByExample.Spaces.CombSpace
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples

/-!
# Polish-study evaluations for classic continua and Erdős spaces

This file evaluates Polish-study properties on classic pathological Polish spaces:

* **Pseudo-arc** (`TopologyByExample.PseudoArcConstruction.Space`): Hamilton's fixed-point theorem
  for chainable continua, covering dimension at most `1`, and non-embeddability in `ℝ`.
* **Topologist's sine curves and the Warsaw circle** (`ClosedTopologistsSineCurve`,
  `TopologistsSineCurve`, `ExtendedTopologistsSineCurve`, `WarsawCircle`): countable dispersion
  sets, the fixed-point property for the open and closed sine curves, non-homogeneity,
  non-rigidity, and non-embeddability in `ℝ`.
* **Comb space and infinite brooms** (`CombSpace`, `ClosedInfiniteBroom`, `InfiniteBroom`):
  contractibility, the fixed-point property for the comb space and closed infinite broom,
  countable dispersion sets, non-homogeneity, non-rigidity, and non-embeddability in `ℝ`.
* **Complete Erdős space and its dispersion-point extension** (`CompleteErdos`,
  `CompleteErdosInfinity`): nowhere local compactness, absence of isolated points, non-rigidity,
  and non-embeddability in `ℝ`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Real
open scoped ENNReal lp

namespace TopologyByExample.PolishSpaces

/-! ### General topological helpers -/

/-- A connected subspace of `ℝ` is locally connected (since its intersections with open intervals
are order-connected, hence preconnected). -/
private theorem locallyConnectedSpace_of_isPreconnected_real {S : Set ℝ} (hS : IsPreconnected S) :
    LocallyConnectedSpace S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
  obtain ⟨V, hVo, hVpre⟩ := isOpen_induced_iff.1 hWo
  have hxV : x.val ∈ V := by
    have : x ∈ Subtype.val ⁻¹' V := hVpre.symm ▸ hxW
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo x.val hxV
  let I : Set S := Subtype.val ⁻¹' Metric.ball x.val ε
  refine ⟨I, (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
    (Metric.mem_ball_self hε), ?_, fun y hy ↦ hWU (hVpre ▸ hball hy)⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image (s := I)]
  have himg : Subtype.val '' I = S ∩ Metric.ball x.val ε := by
    ext t
    simp only [I, mem_image, mem_preimage, mem_inter_iff]
    exact ⟨fun ⟨y, hy, hyt⟩ ↦ hyt ▸ ⟨y.property, hy⟩, fun ⟨htS, htB⟩ ↦ ⟨⟨t, htS⟩, htB, rfl⟩⟩
  rw [himg, Real.ball_eq_Ioo]
  exact (hS.ordConnected.inter ordConnected_Ioo).isPreconnected

/-- No connected non-locally-connected space embeds into `ℝ`. -/
private theorem not_embeddableInRealLine_of_preconnected_not_locallyConnected {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (hnlc : ¬LocallyConnectedSpace X) :
    ¬EmbeddableInRealLine X := by
  intro ⟨f, hf⟩
  apply hnlc
  have hS : IsPreconnected (range f) := isPreconnected_range hf.continuous
  have _ : LocallyConnectedSpace (range f) := locallyConnectedSpace_of_isPreconnected_real hS
  exact (Homeomorph.locallyConnectedSpace_iff hf.toHomeomorph).2 inferInstance

/-- If a non-locally-connected space has a nonempty open subset homeomorphic to an open interval
`Ioo a b`, then it is not homogeneous. -/
private theorem not_homogeneous_of_open_Ioo {X : Type*} [TopologicalSpace X]
    (hnlc : ¬LocallyConnectedSpace X) {U : Set X} (hUo : IsOpen U) {a b : ℝ} (hab : a < b)
    (e : U ≃ₜ Ioo a b) : ¬HomogeneousSpace X := by
  intro ⟨hhom⟩
  apply hnlc
  let mid : Ioo a b := ⟨(a + b) / 2, by linarith, by linarith⟩
  let x₀ : X := (e.symm mid).val
  have hbasis_x₀ : ∀ W ∈ 𝓝 x₀, ∃ V ∈ 𝓝 x₀, IsPreconnected V ∧ V ⊆ W := by
    intro W hW
    have hWpre : (Subtype.val ∘ e.symm) ⁻¹' W ∈ 𝓝 mid :=
      (continuous_subtype_val.comp e.symm.continuous).continuousAt.preimage_mem_nhds hW
    obtain ⟨V₀, hV₀sub, hV₀o, hmidV₀⟩ := mem_nhds_iff.1 hWpre
    obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.1 hV₀o
    have hmidO : mid.val ∈ O := by
      have : mid ∈ Subtype.val ⁻¹' O := hOpre.symm ▸ hmidV₀
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo mid.val hmidO
    let δ : ℝ := min ε ((b - a) / 4)
    have hδpos : 0 < δ := lt_min hε (by linarith)
    let J : Set (Ioo a b) := Subtype.val ⁻¹' Ioo (mid.val - δ) (mid.val + δ)
    have hJo : IsOpen J := isOpen_Ioo.preimage continuous_subtype_val
    have hJimg : Subtype.val '' J = Ioo (mid.val - δ) (mid.val + δ) := by
      rw [image_preimage_eq_iff]
      intro t ht
      have hδle : δ ≤ (b - a) / 4 := min_le_right _ _
      exact ⟨⟨t, by dsimp [mid] at ht; linarith [ht.1], by dsimp [mid] at ht; linarith [ht.2]⟩, rfl⟩
    have hJconn : IsPreconnected J :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image (s := J)).1
        (hJimg ▸ isPreconnected_Ioo)
    have hJsub : J ⊆ (Subtype.val ∘ e.symm) ⁻¹' W := by
      intro y hy
      apply hV₀sub
      rw [← hOpre]
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδle : δ ≤ ε := min_le_left _ _
      constructor <;> linarith [hy.1, hy.2]
    let V : Set X := Subtype.val '' (e.symm '' J)
    refine ⟨V, (hUo.isOpenMap_subtype_val _ (e.symm.isOpenMap _ hJo)).mem_nhds
      ⟨e.symm mid, ⟨mid, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩,
      (hJconn.image e.symm e.symm.continuous.continuousOn).image Subtype.val
        continuous_subtype_val.continuousOn, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hJsub hy
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro y W hW
  obtain ⟨h, hh⟩ := hhom x₀ y
  have hpre : h ⁻¹' W ∈ 𝓝 x₀ := h.continuous.continuousAt.preimage_mem_nhds (hh.symm ▸ hW)
  obtain ⟨V, hVnhds, hVconn, hVsub⟩ := hbasis_x₀ (h ⁻¹' W) hpre
  refine ⟨h '' V, ?_, hVconn.image h h.continuous.continuousOn, image_subset_iff.2 hVsub⟩
  have heq : h '' V = h.symm ⁻¹' V := h.image_eq_preimage_symm V
  rw [heq]
  exact h.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [← hh] using hVnhds)

/-- Piecewise-linear bump homeomorphism of `ℝ` supported on `[c, d]`, moving `(c + d) / 2` to
`(c + 3 * d) / 4`. -/
private def bumpHomeo {c d : ℝ} (hcd : c < d) : ℝ ≃ₜ ℝ :=
  let m : ℝ := (c + d) / 2
  let m' : ℝ := (c + 3 * d) / 4
  let φ : ℝ → ℝ := fun t ↦
    if t ≤ c then t
    else if t ≤ m then c + (3 / 2 : ℝ) * (t - c)
    else if t ≤ d then m' + (1 / 2 : ℝ) * (t - m)
    else t
  let ψ : ℝ → ℝ := fun t ↦
    if t ≤ c then t
    else if t ≤ m' then c + (2 / 3 : ℝ) * (t - c)
    else if t ≤ d then m + 2 * (t - m')
    else t
  { toFun := φ
    invFun := ψ
    left_inv := fun t ↦ by
      by_cases h1 : t ≤ c
      · simp [φ, ψ, h1]
      · by_cases h2 : t ≤ m
        · have hφ1 : ¬(c + (3 / 2 : ℝ) * (t - c) ≤ c) := by linarith
          have hφ2 : c + (3 / 2 : ℝ) * (t - c) ≤ m' := by dsimp [m, m'] at *; linarith
          simp only [φ, ψ, h1, h2, hφ1, hφ2, ↓reduceIte]
          ring
        · by_cases h3 : t ≤ d
          · have hφ1 : ¬(m' + (1 / 2 : ℝ) * (t - m) ≤ c) := by dsimp [m, m'] at *; linarith
            have hφ2 : ¬(m' + (1 / 2 : ℝ) * (t - m) ≤ m') := by dsimp [m, m'] at *; linarith
            have hφ3 : m' + (1 / 2 : ℝ) * (t - m) ≤ d := by dsimp [m, m'] at *; linarith
            simp only [φ, ψ, h1, h2, h3, hφ1, hφ2, hφ3, ↓reduceIte]
            dsimp [m, m']
            linarith
          · have h4 : ¬t ≤ m' := by dsimp [m, m'] at *; linarith
            simp [φ, ψ, h1, h2, h3, h4]
    right_inv := fun t ↦ by
      by_cases h1 : t ≤ c
      · simp [φ, ψ, h1]
      · by_cases h2 : t ≤ m'
        · have hψ1 : ¬(c + (2 / 3 : ℝ) * (t - c) ≤ c) := by linarith
          have hψ2 : c + (2 / 3 : ℝ) * (t - c) ≤ m := by dsimp [m, m'] at *; linarith
          simp only [φ, ψ, h1, h2, hψ1, hψ2, ↓reduceIte]
          ring
        · by_cases h3 : t ≤ d
          · have hψ1 : ¬(m + 2 * (t - m') ≤ c) := by dsimp [m, m'] at *; linarith
            have hψ2 : ¬(m + 2 * (t - m') ≤ m) := by dsimp [m, m'] at *; linarith
            have hψ3 : m + 2 * (t - m') ≤ d := by dsimp [m, m'] at *; linarith
            simp only [φ, ψ, h1, h2, h3, hψ1, hψ2, hψ3, ↓reduceIte]
            dsimp [m, m']
            linarith
          · have h4 : ¬t ≤ m := by dsimp [m, m'] at *; linarith
            simp [φ, ψ, h1, h2, h3, h4]
    continuous_toFun := by
      have hc1 : Continuous (fun t : ℝ ↦ if t ≤ d then m' + (1 / 2 : ℝ) * (t - m) else t) :=
        Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const
          (fun t ht ↦ by dsimp [m, m']; linarith)
      have hc2 : Continuous (fun t : ℝ ↦ if t ≤ m then c + (3 / 2 : ℝ) * (t - c)
          else if t ≤ d then m' + (1 / 2 : ℝ) * (t - m) else t) :=
        Continuous.if_le (by fun_prop) hc1 continuous_id continuous_const (fun t ht ↦ by
          have htd : t ≤ d := by dsimp [m] at *; linarith
          simp only [htd, ↓reduceIte]
          dsimp [m, m'] at *
          linarith)
      exact Continuous.if_le continuous_id hc2 continuous_id continuous_const (fun t ht ↦ by
        have htm : t ≤ m := by dsimp [m] at *; linarith
        simp only [htm, ↓reduceIte]; linarith)
    continuous_invFun := by
      have hc1 : Continuous (fun t : ℝ ↦ if t ≤ d then m + 2 * (t - m') else t) :=
        Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const
          (fun t ht ↦ by dsimp [m, m']; linarith)
      have hc2 : Continuous (fun t : ℝ ↦ if t ≤ m' then c + (2 / 3 : ℝ) * (t - c)
          else if t ≤ d then m + 2 * (t - m') else t) :=
        Continuous.if_le (by fun_prop) hc1 continuous_id continuous_const (fun t ht ↦ by
          have htd : t ≤ d := by dsimp [m'] at *; linarith
          simp only [htd, ↓reduceIte]
          dsimp [m, m'] at *
          linarith)
      exact Continuous.if_le continuous_id hc2 continuous_id continuous_const (fun t ht ↦ by
        have htm' : t ≤ m' := by dsimp [m'] at *; linarith
        simp only [htm', ↓reduceIte]; linarith) }

private theorem bumpHomeo_eq_id_of_not_mem {c d : ℝ} (hcd : c < d) {t : ℝ}
    (ht : t ∉ Icc c d) : bumpHomeo hcd t = t := by
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with h1 | h2
  · simp [bumpHomeo, h1.le]
  · have hc : ¬t ≤ c := by linarith
    have hm : ¬t ≤ (c + d) / 2 := by linarith
    have hd : ¬t ≤ d := by linarith
    simp [bumpHomeo, hc, hm, hd]

private theorem bumpHomeo_symm_eq_id_of_not_mem {c d : ℝ} (hcd : c < d) {t : ℝ}
    (ht : t ∉ Icc c d) : (bumpHomeo hcd).symm t = t := by
  have := bumpHomeo_eq_id_of_not_mem hcd ht
  simpa [this] using (bumpHomeo hcd).symm_apply_apply t

private theorem bumpHomeo_mem_Ioo {a b c d : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {t : ℝ} (ht : t ∈ Ioo a b) : bumpHomeo hcd t ∈ Ioo a b := by
  dsimp [bumpHomeo]
  by_cases h1 : t ≤ c
  · simpa [h1] using ht
  · by_cases h2 : t ≤ (c + d) / 2
    · simp only [h1, h2, ↓reduceIte, mem_Ioo]
      constructor <;> linarith
    · by_cases h3 : t ≤ d
      · simp only [h1, h2, h3, ↓reduceIte, mem_Ioo]
        constructor <;> linarith
      · simpa [h1, h2, h3] using ht

private theorem bumpHomeo_symm_mem_Ioo {a b c d : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {t : ℝ} (ht : t ∈ Ioo a b) : (bumpHomeo hcd).symm t ∈ Ioo a b := by
  dsimp [bumpHomeo]
  by_cases h1 : t ≤ c
  · simpa [h1] using ht
  · by_cases h2 : t ≤ (c + 3 * d) / 4
    · simp only [h1, h2, ↓reduceIte, mem_Ioo]
      constructor <;> linarith
    · by_cases h3 : t ≤ d
      · simp only [h1, h2, h3, ↓reduceIte, mem_Ioo]
        constructor <;> linarith
      · simpa [h1, h2, h3] using ht

/-- Every Hausdorff space containing a nonempty open subset homeomorphic to an open interval
`Ioo a b` is not rigid (a compactly supported bump homeomorphism extends by the identity). -/
private theorem not_rigid_of_open_Ioo {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} (hUo : IsOpen U) {a b : ℝ} (hab : a < b) (e : U ≃ₜ Ioo a b) :
    ¬RigidSpace X := by
  classical
  intro hrig
  let c : ℝ := (3 * a + b) / 4
  let d : ℝ := (a + 3 * b) / 4
  have hac : a < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  let g : Ioo a b ≃ₜ Ioo a b :=
    { toFun := fun t ↦ ⟨bumpHomeo hcd t.val, bumpHomeo_mem_Ioo hac hcd hdb t.property⟩
      invFun := fun t ↦ ⟨(bumpHomeo hcd).symm t.val, bumpHomeo_symm_mem_Ioo hac hcd hdb t.property⟩
      left_inv := fun t ↦ Subtype.ext ((bumpHomeo hcd).symm_apply_apply t.val)
      right_inv := fun t ↦ Subtype.ext ((bumpHomeo hcd).apply_symm_apply t.val)
      continuous_toFun := ((bumpHomeo hcd).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((bumpHomeo hcd).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let K₀ : Set (Ioo a b) := Subtype.val ⁻¹' Icc c d
  have hK₀img : Subtype.val '' K₀ = Icc c d := by
    rw [image_preimage_eq_iff]
    intro t ht
    exact ⟨⟨t, hac.trans_le ht.1, ht.2.trans_lt hdb⟩, rfl⟩
  have hK₀cmp : IsCompact K₀ := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hK₀img]
    exact isCompact_Icc
  let K : Set X := Subtype.val '' (e.symm '' K₀)
  have hKclosed : IsClosed K :=
    ((hK₀cmp.image e.symm.continuous).image continuous_subtype_val).isClosed
  let f : X → X := fun x ↦ if hx : x ∈ U then (e.symm (g (e ⟨x, hx⟩))).val else x
  let finv : X → X := fun x ↦ if hx : x ∈ U then (e.symm (g.symm (e ⟨x, hx⟩))).val else x
  have hf_id_K : ∀ x ∈ Kᶜ, f x = x := by
    intro x hx
    by_cases hxU : x ∈ U
    · simp only [f, hxU, ↓reduceDIte]
      have hnot : (e ⟨x, hxU⟩).val ∉ Icc c d := fun hmem ↦
        hx ⟨e.symm (e ⟨x, hxU⟩), ⟨e ⟨x, hxU⟩, hmem, rfl⟩, by simp⟩
      have hgeq : g (e ⟨x, hxU⟩) = e ⟨x, hxU⟩ := Subtype.ext (bumpHomeo_eq_id_of_not_mem hcd hnot)
      simp [hgeq]
    · simp [f, hxU]
  have hfinv_id_K : ∀ x ∈ Kᶜ, finv x = x := by
    intro x hx
    by_cases hxU : x ∈ U
    · simp only [finv, hxU, ↓reduceDIte]
      have hnot : (e ⟨x, hxU⟩).val ∉ Icc c d := fun hmem ↦
        hx ⟨e.symm (e ⟨x, hxU⟩), ⟨e ⟨x, hxU⟩, hmem, rfl⟩, by simp⟩
      have hgeq : g.symm (e ⟨x, hxU⟩) = e ⟨x, hxU⟩ :=
        Subtype.ext (bumpHomeo_symm_eq_id_of_not_mem hcd hnot)
      simp [hgeq]
    · simp [finv, hxU]
  have hKU : U ∪ Kᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr (fun ⟨u, _, hux⟩ ↦ hxU (hux ▸ u.property))
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro W hWo
    have heq : f ⁻¹' W =
        (Subtype.val '' ((fun u : U ↦ (e.symm (g (e u))).val) ⁻¹' W)) ∪ (W ∩ Kᶜ) := by
      ext x
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff]
      constructor
      · intro hxW
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨⟨x, hxU⟩, by simpa [f, hxU] using hxW, rfl⟩
        · have hxKc : x ∈ Kᶜ := (hKU ▸ mem_univ x : x ∈ U ∪ Kᶜ).resolve_left hxU
          rw [hf_id_K x hxKc] at hxW
          exact Or.inr ⟨hxW, hxKc⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨hxW, hxKc⟩)
        · simpa [f, u.property] using hu
        · rwa [hf_id_K x hxKc]
    rw [heq]
    have h1 : IsOpen (Subtype.val '' ((fun u : U ↦ (e.symm (g (e u))).val) ⁻¹' W)) :=
      hUo.isOpenMap_subtype_val _ (hWo.preimage (continuous_subtype_val.comp
        (e.symm.continuous.comp (g.continuous.comp e.continuous))))
    exact h1.union (hWo.inter hKclosed.isOpen_compl)
  have hfinv_cont : Continuous finv := by
    rw [continuous_def]
    intro W hWo
    have heq : finv ⁻¹' W =
        (Subtype.val '' ((fun u : U ↦ (e.symm (g.symm (e u))).val) ⁻¹' W)) ∪ (W ∩ Kᶜ) := by
      ext x
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff]
      constructor
      · intro hxW
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨⟨x, hxU⟩, by simpa [finv, hxU] using hxW, rfl⟩
        · have hxKc : x ∈ Kᶜ := (hKU ▸ mem_univ x : x ∈ U ∪ Kᶜ).resolve_left hxU
          rw [hfinv_id_K x hxKc] at hxW
          exact Or.inr ⟨hxW, hxKc⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨hxW, hxKc⟩)
        · simpa [finv, u.property] using hu
        · rwa [hfinv_id_K x hxKc]
    rw [heq]
    have h1 : IsOpen (Subtype.val '' ((fun u : U ↦ (e.symm (g.symm (e u))).val) ⁻¹' W)) :=
      hUo.isOpenMap_subtype_val _ (hWo.preimage (continuous_subtype_val.comp
        (e.symm.continuous.comp (g.symm.continuous.comp e.continuous))))
    exact h1.union (hWo.inter hKclosed.isOpen_compl)
  let h : X ≃ₜ X :=
    { toFun := f
      invFun := finv
      left_inv := fun x ↦ by
        by_cases hxU : x ∈ U
        · simp [f, finv, hxU, (e.symm _).property]
        · simp [f, finv, hxU]
      right_inv := fun x ↦ by
        by_cases hxU : x ∈ U
        · simp [f, finv, hxU, (e.symm _).property]
        · simp [f, finv, hxU]
      continuous_toFun := hf_cont
      continuous_invFun := hfinv_cont }
  let mid : Ioo a b := ⟨(c + d) / 2, by linarith, by linarith⟩
  let x₀ : X := (e.symm mid).val
  have hfix : h x₀ = x₀ := by rw [RigidSpace.out h]; rfl
  have hx₀U : x₀ ∈ U := (e.symm mid).property
  have hf_x₀ : (e.symm (g mid)).val = (e.symm mid).val := by
    simpa [h, f, hx₀U, x₀] using hfix
  have hg_mid : g mid = mid := e.symm.injective (Subtype.ext hf_x₀)
  have hval : bumpHomeo hcd ((c + d) / 2) = (c + d) / 2 := congrArg Subtype.val hg_mid
  dsimp [bumpHomeo] at hval
  have h1 : ¬((c + d) / 2 ≤ c) := by linarith
  have h2 : (c + d) / 2 ≤ (c + d) / 2 := le_rfl
  simp only [h1, h2, ↓reduceIte] at hval
  linarith

/-- Having a countable dispersion set passes to subspaces of `ℝ × ℝ`. -/
private theorem hasCountableDispersionSet_of_subset {S T : Set (ℝ × ℝ)} (hST : S ⊆ T)
    (hT : HasCountableDispersionSet T) : HasCountableDispersionSet S := by
  obtain ⟨D, hDc, hDtd⟩ := hT.exists_set
  let incl : S → T := fun x ↦ ⟨x.val, hST x.property⟩
  have hincl_inj : Injective incl := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → ℝ × ℝ) h)
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  refine ⟨incl ⁻¹' D, hDc.preimage hincl_inj, fun s hs hsc x hx y hy ↦ ?_⟩
  have himg_sub : incl '' s ⊆ Dᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hs hz
  exact hincl_inj (hDtd _ himg_sub (hsc.image incl hincl_cont.continuousOn) ⟨x, hx, rfl⟩
    ⟨y, hy, rfl⟩)

/-- Helper: a countable plane set whose complement in `S` is totally disconnected witnesses
`HasCountableDispersionSet S`. -/
private theorem hasCountableDispersionSet_of_plane_set {S D : Set (ℝ × ℝ)} (hDc : D.Countable)
    (hDtd : IsTotallyDisconnected (S \ D)) : HasCountableDispersionSet S := by
  refine ⟨Subtype.val ⁻¹' D, hDc.preimage Subtype.val_injective, fun s hs hsc x hx y hy ↦ ?_⟩
  have himg_sub : Subtype.val '' s ⊆ S \ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.property, hs hz⟩
  exact Subtype.ext (hDtd _ himg_sub (hsc.image Subtype.val continuous_subtype_val.continuousOn)
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

/-- Helper: a preconnected set of reals avoiding `ℚ` is a subsingleton. -/
private theorem subsingleton_of_isPreconnected_disjoint_rat {s : Set ℝ} (hs : IsPreconnected s)
    (hdisj : ∀ x ∈ s, x ∉ range ((↑) : ℚ → ℝ)) : s.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact hdisj (q : ℝ) (hs.ordConnected.out hx hy ⟨hq1.le, hq2.le⟩) ⟨q, rfl⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    exact hdisj (q : ℝ) (hs.ordConnected.out hy hx ⟨hq1.le, hq2.le⟩) ⟨q, rfl⟩

/-! ### 1. Pseudo-arc (`TopologyByExample.PseudoArcConstruction.Space`) -/

/-- **Hamilton's Fixed-Point Theorem (1951)** for the pseudo-arc: every continuous self-map of a
chainable continuum has a fixed point. -/
theorem pseudoArc_fixedPointProperty :
    FixedPointProperty TopologyByExample.PseudoArcConstruction.Space := by
  classical
  let P := TopologyByExample.PseudoArcConstruction.Space
  refine ⟨fun f hf ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hdist_cont : Continuous (fun x : P ↦ dist x (f x)) := continuous_id.dist hf
  obtain ⟨x₀, -, hx₀min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hdist_cont.continuousOn
  let δ : ℝ := dist x₀ (f x₀)
  have hδpos : 0 < δ := dist_pos.2 (Ne.symm (hno x₀))
  have hδle : ∀ x : P, δ ≤ dist x (f x) := fun x ↦ hx₀min (mem_univ x)
  obtain ⟨C, hCcov, hCmesh⟩ :=
    TopologyByExample.PseudoArcConstruction.chainable (δ / 3) (by positivity)
  have hnot_adj : ∀ (x : P) (i j : Fin C.length),
      x.val ∈ C.link i → (f x).val ∈ C.link j → ¬(i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) := by
    intro x i j hxi hfxj hadj
    obtain ⟨z, hzi, hzj⟩ := (C.inter_nonempty i j).2 hadj
    have h1 : dist x.val z < δ / 3 := hCmesh i x.val hxi z hzi
    have h2 : dist z (f x).val < δ / 3 := hCmesh j z hzj (f x).val hfxj
    have h3 : dist x (f x) ≤ dist x.val z + dist z (f x).val := dist_triangle x.val z (f x).val
    linarith [hδle x]
  let A : Set P :=
    ⋃ (i : Fin C.length) (j : Fin C.length) (_ : j < i),
      (Subtype.val ⁻¹' C.link i) ∩ (f ⁻¹' (Subtype.val ⁻¹' C.link j))
  let B : Set P :=
    ⋃ (i : Fin C.length) (j : Fin C.length) (_ : i < j),
      (Subtype.val ⁻¹' C.link i) ∩ (f ⁻¹' (Subtype.val ⁻¹' C.link j))
  have hAo : IsOpen A := isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
    ((C.isOpen_link i).preimage continuous_subtype_val).inter
      (((C.isOpen_link j).preimage continuous_subtype_val).preimage hf)
  have hBo : IsOpen B := isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
    ((C.isOpen_link i).preimage continuous_subtype_val).inter
      (((C.isOpen_link j).preimage continuous_subtype_val).preimage hf)
  have hcov : univ ⊆ A ∪ B := by
    intro x _
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hCcov x.property)
    obtain ⟨j, hfxj⟩ := mem_iUnion.1 (hCcov (f x).property)
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hji, hxi, hfxj⟩⟩⟩)
    · exact (hnot_adj x j j hxi hfxj ⟨by omega, by omega⟩).elim
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, hxi, hfxj⟩⟩⟩)
  let hit : Set (Fin C.length) := {i : Fin C.length | ∃ x : P, x.val ∈ C.link i}
  have hhit_ne : hit.Nonempty := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCcov (⟨(0, 0),
      TopologyByExample.PseudoArcConstruction.zero_mem_carrier⟩ : P).property)
    exact ⟨i, ⟨(0, 0), TopologyByExample.PseudoArcConstruction.zero_mem_carrier⟩, hi⟩
  let S : Finset (Fin C.length) := (toFinite hit).toFinset
  have hSne : S.Nonempty := (toFinite hit).toFinset_nonempty.2 hhit_ne
  let imin : Fin C.length := S.min' hSne
  let imax : Fin C.length := S.max' hSne
  have hBne : (univ ∩ B).Nonempty := by
    obtain ⟨x, hx⟩ := (toFinite hit).mem_toFinset.1 (S.min'_mem hSne)
    obtain ⟨j, hfxj⟩ := mem_iUnion.1 (hCcov (f x).property)
    have hjS : j ∈ S := (toFinite hit).mem_toFinset.2 ⟨f x, hfxj⟩
    have hle : imin ≤ j := S.min'_le j hjS
    have hne : imin ≠ j := fun h ↦
      hnot_adj x imin j hx hfxj (by subst h; exact ⟨by omega, by omega⟩)
    exact ⟨x, trivial,
      mem_iUnion.2 ⟨imin, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨lt_of_le_of_ne hle hne, hx, hfxj⟩⟩⟩⟩
  have hAne : (univ ∩ A).Nonempty := by
    obtain ⟨x, hx⟩ := (toFinite hit).mem_toFinset.1 (S.max'_mem hSne)
    obtain ⟨j, hfxj⟩ := mem_iUnion.1 (hCcov (f x).property)
    have hjS : j ∈ S := (toFinite hit).mem_toFinset.2 ⟨f x, hfxj⟩
    have hle : j ≤ imax := S.le_max' j hjS
    have hne : j ≠ imax := fun h ↦
      hnot_adj x imax j hx hfxj (by subst h; exact ⟨by omega, by omega⟩)
    exact ⟨x, trivial,
      mem_iUnion.2 ⟨imax, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨lt_of_le_of_ne hle hne, hx, hfxj⟩⟩⟩⟩
  obtain ⟨x, -, hxA, hxB⟩ :=
    PreconnectedSpace.isPreconnected_univ A B hAo hBo hcov hAne hBne
  obtain ⟨i₁, j₁, hji₁, hxi₁, hfxj₁⟩ := by simpa only [A, mem_iUnion, exists_prop] using hxA
  obtain ⟨i₂, j₂, hij₂, hxi₂, hfxj₂⟩ := by simpa only [B, mem_iUnion, exists_prop] using hxB
  have hi_adj := (C.inter_nonempty i₁ i₂).1 ⟨x.val, hxi₁, hxi₂⟩
  have hj_adj := (C.inter_nonempty j₁ j₂).1 ⟨(f x).val, hfxj₁, hfxj₂⟩
  have h1 := hnot_adj x i₁ j₁ hxi₁ hfxj₁
  have h2 := hnot_adj x i₂ j₂ hxi₂ hfxj₂
  have hlt1 : j₁.val < i₁.val := hji₁
  have hlt2 : i₂.val < j₂.val := hij₂
  omega

/-- The pseudo-arc has covering dimension at most `1` (directly from arbitrary-mesh open chains of
order `≤ 2`). -/
theorem pseudoArc_dimAtMostOne :
    DimAtMostOneSpace TopologyByExample.PseudoArcConstruction.Space := by
  classical
  let P := TopologyByExample.PseudoArcConstruction.Space
  refine ⟨fun m U hUo hUcov ↦ ?_⟩
  obtain ⟨δ, hδpos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUo
    (hUcov ▸ Subset.rfl)
  obtain ⟨C, hCcov, hCmesh⟩ := TopologyByExample.PseudoArcConstruction.chainable δ hδpos
  let L : Fin C.length → Set P := fun k ↦ Subtype.val ⁻¹' C.link k
  have hLsub : ∀ k : Fin C.length, ∃ i : Fin m, L k ⊆ U i := by
    intro k
    by_cases hne : (L k).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨i, hi⟩ := hLeb x₀ trivial
      refine ⟨i, fun y hy ↦ hi ?_⟩
      rw [Metric.mem_ball]
      exact hCmesh k y.val hy x₀.val hx₀
    · let p₀ : P := ⟨(0, 0), TopologyByExample.PseudoArcConstruction.zero_mem_carrier⟩
      have hp₀ : p₀ ∈ ⋃ i, U i := hUcov ▸ trivial
      obtain ⟨i, -⟩ := mem_iUnion.1 hp₀
      exact ⟨i, (not_nonempty_iff_eq_empty.1 hne) ▸ empty_subset _⟩
  choose idx hidx using hLsub
  let V : Fin m → Set P := fun i ↦ ⋃ (k : Fin C.length) (_ : idx k = i), L k
  refine ⟨V, fun i ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    (C.isOpen_link k).preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨k, rfl, hxk⟩ := mem_iUnion₂.1 hx
    exact hidx k hxk
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hxk⟩ := mem_iUnion.1 (hCcov x.property)
    exact ⟨idx k, mem_iUnion₂.2 ⟨k, rfl, hxk⟩⟩
  · intro x
    have hcardL : {k : Fin C.length | x ∈ L k}.ncard ≤ 2 := by
      by_cases hne : ({k : Fin C.length | x ∈ L k}).Nonempty
      · have hfin : ({k : Fin C.length | x ∈ L k}).Finite := toFinite _
        let S : Finset (Fin C.length) := hfin.toFinset
        have hSne : S.Nonempty := hfin.toFinset_nonempty.2 hne
        let kmin : Fin C.length := S.min' hSne
        have hkmin : x ∈ L kmin := hfin.mem_toFinset.1 (S.min'_mem hSne)
        let ksucc : Fin C.length := ⟨min (C.length - 1) (kmin.val + 1), by
          have hpos := C.length_pos
          omega⟩
        have hsub : {k : Fin C.length | x ∈ L k} ⊆ {kmin, ksucc} := by
          intro k hk
          have hge : kmin.val ≤ k.val := S.min'_le k (hfin.mem_toFinset.2 hk)
          have hadj := (C.inter_nonempty k kmin).1 ⟨x.val, hk, hkmin⟩
          have hcases : k.val = kmin.val ∨ k.val = kmin.val + 1 := by omega
          rcases hcases with heq | heq
          · exact Or.inl (Fin.ext heq)
          · refine Or.inr (Fin.ext ?_)
            change k.val = min (C.length - 1) (kmin.val + 1)
            have hklt := k.isLt
            omega
        exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
      · rw [not_nonempty_iff_eq_empty.1 hne, ncard_empty]
        exact Nat.zero_le 2
    have hsubV : {i : Fin m | x ∈ V i} ⊆ idx '' {k : Fin C.length | x ∈ L k} := by
      intro i hi
      obtain ⟨k, hki, hxk⟩ := mem_iUnion₂.1 hi
      exact ⟨k, hxk, hki⟩
    exact (ncard_le_ncard hsubV (toFinite _)).trans
      ((ncard_image_le (toFinite _)).trans hcardL)

/-- The pseudo-arc does not embed into `ℝ` (connected and not locally connected). -/
theorem pseudoArc_not_embeddableInRealLine :
    ¬EmbeddableInRealLine TopologyByExample.PseudoArcConstruction.Space :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected
    TopologyByExample.PseudoArcConstruction.not_locallyConnectedSpace

/-! ### 2. Topologist's sine curves and the Warsaw circle -/

/-- Common countable dispersion set for the union of the extended sine curve and the Warsaw
circle. -/
private theorem hasCountableDispersionSet_extendedSineCurve_union_warsawCircle :
    HasCountableDispersionSet
      (SineCurves.extendedSineCurve ∪ SineCurves.warsawCircle : Set (ℝ × ℝ)) := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hQc : Q.Countable := countable_range _
  let D : Set (ℝ × ℝ) :=
    (({0, 1} : Set ℝ) ×ˢ Q) ∪ (Q ×ˢ ({1, -2} : Set ℝ)) ∪
      range (fun q : ℚ ↦ ((q : ℝ), sin (q : ℝ)⁻¹))
  have hDc : D.Countable :=
    (((countable_singleton (0 : ℝ)).union (countable_singleton 1)).prod hQc |>.union
      (hQc.prod ((countable_singleton (1 : ℝ)).union (countable_singleton (-2))))).union
      (countable_range _)
  refine hasCountableDispersionSet_of_plane_set hDc ?_
  intro s hs hsc p hp q hq
  have hmem_cases : ∀ z ∈ s,
      z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 1 ∨ z.2 = -2 ∨ (z.1 ∈ Ioc 0 1 ∧ z.2 = sin z.1⁻¹) := by
    intro z hz
    rcases (hs hz).1 with
        ((hg | ⟨h0, -⟩) | ⟨-, h1⟩) | ((hg | ⟨h0, -⟩) | ((⟨h0, -⟩ | ⟨-, h2⟩) | ⟨h1, -⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (SineCurves.of_mem_graph hg))))
    · exact Or.inl (mem_singleton_iff.1 h0)
    · exact Or.inr (Or.inr (Or.inl (mem_singleton_iff.1 h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (SineCurves.of_mem_graph hg))))
    · exact Or.inl (mem_singleton_iff.1 h0)
    · exact Or.inl (mem_singleton_iff.1 h0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_singleton_iff.1 h2))))
    · exact Or.inr (Or.inl (mem_singleton_iff.1 h1))
  have hfst_bounds : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 ≤ 1 := by
    intro z hz
    rcases (hs hz).1 with
        ((hg | ⟨h0, -⟩) | ⟨hI, -⟩) | ((hg | ⟨h0, -⟩) | ((⟨h0, -⟩ | ⟨hI, -⟩) | ⟨h1, -⟩))
    · have h := (SineCurves.of_mem_graph hg).1; exact ⟨h.1.le, h.2⟩
    · rw [mem_singleton_iff.1 h0]; exact ⟨le_rfl, zero_le_one⟩
    · exact hI
    · have h := (SineCurves.of_mem_graph hg).1; exact ⟨h.1.le, h.2⟩
    · rw [mem_singleton_iff.1 h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [mem_singleton_iff.1 h0]; exact ⟨le_rfl, zero_le_one⟩
    · exact hI
    · rw [mem_singleton_iff.1 h1]; exact ⟨zero_le_one, le_rfl⟩
  have hfst_eq : ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 := by
    intro u hu v hv
    by_contra huv
    have hbtwn : ∀ a b : ℝ × ℝ, a ∈ s → b ∈ s → a.1 < b.1 → False := by
      intro a b ha hb hab
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
      have hconn1 : IsPreconnected (Prod.fst '' s) := hsc.image _ continuous_fst.continuousOn
      obtain ⟨z, hz, hzr⟩ := hconn1.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hr1.le, hr2.le⟩
      have ha0 : 0 ≤ a.1 := (hfst_bounds a ha).1
      have hb1 : b.1 ≤ 1 := (hfst_bounds b hb).2
      have hz_ne0 : z.1 ≠ 0 := by linarith
      have hz_ne1 : z.1 ≠ 1 := by linarith
      have hnotD : z ∉ D := (hs hz).2
      rcases hmem_cases z hz with h0 | h1 | h2 | h3 | ⟨-, hsin⟩
      · exact hz_ne0 h0
      · exact hz_ne1 h1
      · exact hnotD (Or.inl (Or.inr ⟨⟨r, hzr.symm⟩, Or.inl h2⟩))
      · exact hnotD (Or.inl (Or.inr ⟨⟨r, hzr.symm⟩, Or.inr h3⟩))
      · exact hnotD (Or.inr ⟨r, Prod.ext hzr.symm (by rw [hsin, hzr])⟩)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hbtwn u v hu hv hlt
    · exact hbtwn v u hv hu hgt
  have hpq1 : p.1 = q.1 := hfst_eq p hp q hq
  have hpq2 : p.2 = q.2 := by
    have hconn2 : IsPreconnected (Prod.snd '' s) := hsc.image _ continuous_snd.continuousOn
    by_cases hp01 : p.1 = 0 ∨ p.1 = 1
    · refine subsingleton_of_isPreconnected_disjoint_rat hconn2 ?_ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      rintro _ ⟨z, hz, rfl⟩ ⟨r, hr⟩
      have hz01 : z.1 = 0 ∨ z.1 = 1 := (hfst_eq z hz p hp) ▸ hp01
      exact (hs hz).2 (Or.inl (Or.inl ⟨hz01, ⟨r, hr⟩⟩))
    · push Not at hp01
      let F : Set ℝ := {1, -2, sin p.1⁻¹}
      have hFc : F.Countable := ((countable_singleton _).insert _).insert _
      have hsubF : Prod.snd '' s ⊆ F := by
        rintro _ ⟨z, hz, rfl⟩
        have hzp : z.1 = p.1 := hfst_eq z hz p hp
        rcases hmem_cases z hz with h0 | h1 | h2 | h3 | ⟨-, hsin⟩
        · exact (hp01.1 (hzp.symm.trans h0)).elim
        · exact (hp01.2 (hzp.symm.trans h1)).elim
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (mem_singleton_iff.2 (by rw [hsin, hzp])))
      exact hFc.isTotallyDisconnected _ hsubF hconn2 ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  exact Prod.ext hpq1 hpq2

/-- The closed topologist's sine curve has a countable dispersion set. -/
theorem closedSineCurve_hasCountableDispersionSet :
    HasCountableDispersionSet ClosedTopologistsSineCurve :=
  hasCountableDispersionSet_of_subset
    (subset_union_left.trans subset_union_left)
    hasCountableDispersionSet_extendedSineCurve_union_warsawCircle

/-- The open topologist's sine curve has a countable dispersion set. -/
theorem sineCurve_hasCountableDispersionSet :
    HasCountableDispersionSet TopologistsSineCurve :=
  hasCountableDispersionSet_of_subset
    (insert_subset (Or.inr SineCurves.zero_mem_limitSegment) subset_union_left)
    closedSineCurve_hasCountableDispersionSet

/-- The extended topologist's sine curve has a countable dispersion set. -/
theorem extendedSineCurve_hasCountableDispersionSet :
    HasCountableDispersionSet ExtendedTopologistsSineCurve :=
  hasCountableDispersionSet_of_subset subset_union_left
    hasCountableDispersionSet_extendedSineCurve_union_warsawCircle

/-- The Warsaw circle has a countable dispersion set. -/
theorem warsawCircle_hasCountableDispersionSet :
    HasCountableDispersionSet WarsawCircle :=
  hasCountableDispersionSet_of_subset subset_union_right
    hasCountableDispersionSet_extendedSineCurve_union_warsawCircle

/-- Shared IVT fixed-point step on the oscillating graph for any subspace between `sineCurve` and
`closedSineCurve` when `f (0, 0)` has positive first coordinate. -/
private theorem exists_fixedPt_on_graph {S : Set (ℝ × ℝ)}
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ S) (hgraph : SineCurves.graph ⊆ S)
    (hS : S ⊆ SineCurves.closedSineCurve)
    {f : S → S} (hf : Continuous f) (hpos : 0 < (f ⟨(0, 0), h0⟩).val.1) :
    ∃ x : S, f x = x := by
  let orig : S := ⟨(0, 0), h0⟩
  let c : ℝ := (f orig).val.1
  have hnhds : {p : S | c / 2 < (f p).val.1} ∈ 𝓝 orig :=
    (isOpen_lt continuous_const (continuous_fst.comp (continuous_subtype_val.comp hf))).mem_nhds
      (by dsimp [c]; linarith)
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  let a : ℝ := min (c / 3) (min (δ / 2) 1)
  have hapos : 0 < a := lt_min (by positivity) (lt_min (by positivity) one_pos)
  obtain ⟨x₀, hx₀, hsin₀⟩ :=
    SineCurves.exists_mem_Ioc_sin_inv_eq (y := 0) (by norm_num) hapos
  have hx₀le1 : x₀ ≤ 1 := hx₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx₀lt_c : x₀ < c / 2 := by
    have hle : x₀ ≤ c / 3 := hx₀.2.trans (min_le_left _ _)
    linarith
  have hx₀lt_δ : x₀ < δ := by
    have hle : x₀ ≤ δ / 2 := hx₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  let γ : ℝ → S := fun t ↦
    let u : ℝ := (projIcc x₀ 1 hx₀le1 t : ℝ)
    ⟨(u, sin u⁻¹), hgraph (SineCurves.mk_mem_graph
      ⟨hx₀.1.trans_le (projIcc x₀ 1 hx₀le1 t).property.1,
       (projIcc x₀ 1 hx₀le1 t).property.2⟩)⟩
  have hγ_cont : Continuous γ := by
    have hu_cont : Continuous (fun t : ℝ ↦ (projIcc x₀ 1 hx₀le1 t : ℝ)) :=
      continuous_subtype_val.comp (LipschitzWith.projIcc hx₀le1).continuous
    have hu_ne : ∀ t : ℝ, (projIcc x₀ 1 hx₀le1 t : ℝ) ≠ 0 := fun t ↦
      (hx₀.1.trans_le (projIcc x₀ 1 hx₀le1 t).property.1).ne'
    exact (hu_cont.prodMk (continuous_sin.comp (hu_cont.inv₀ hu_ne))).subtype_mk _
  let φ : ℝ → ℝ := fun t ↦ (f (γ t)).val.1 - t
  have hφ_cont : Continuous φ :=
    (continuous_fst.comp (continuous_subtype_val.comp (hf.comp hγ_cont))).sub continuous_id
  have hγx₀_ball : γ x₀ ∈ Metric.ball orig δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    have hproj : (projIcc x₀ 1 hx₀le1 x₀ : ℝ) = x₀ := by
      simp [projIcc_left]
    change max (dist ((projIcc x₀ 1 hx₀le1 x₀ : ℝ)) 0)
      (dist (sin ((projIcc x₀ 1 hx₀le1 x₀ : ℝ))⁻¹) 0) < δ
    rw [hproj, hsin₀, dist_self, Real.dist_eq, sub_zero, abs_of_pos hx₀.1,
      max_eq_left hx₀.1.le]
    exact hx₀lt_δ
  have hφ0 : 0 ≤ φ x₀ := by
    have hfx₀ : c / 2 < (f (γ x₀)).val.1 := hball hγx₀_ball
    dsimp [φ]
    linarith
  have hφ1 : φ 1 ≤ 0 := by
    have hmem := hS (f (γ 1)).property
    have hle1 : (f (γ 1)).val.1 ≤ 1 := by
      rcases hmem with hg | ⟨h0', -⟩
      · exact (SineCurves.of_mem_graph hg).1.2
      · rw [mem_singleton_iff.1 h0']; exact zero_le_one
    dsimp [φ]
    linarith
  obtain ⟨t, htI, hφt⟩ := intermediate_value_Icc' hx₀le1 hφ_cont.continuousOn ⟨hφ1, hφ0⟩
  have ht_proj : (projIcc x₀ 1 hx₀le1 t : ℝ) = t := by
    simpa using congrArg Subtype.val (projIcc_of_mem hx₀le1 htI)
  have hfst_eq : (f (γ t)).val.1 = t := sub_eq_zero.1 hφt
  have htpos : 0 < t := hx₀.1.trans_le htI.1
  have hfst_pos : 0 < (f (γ t)).val.1 := by linarith
  have hfg : (f (γ t)).val ∈ SineCurves.graph :=
    ClosedTopologistsSineCurve.mem_graph_of_pos (hS (f (γ t)).property) hfst_pos
  have hsnd_eq : (f (γ t)).val.2 = sin t⁻¹ := by
    rw [(SineCurves.of_mem_graph hfg).2, hfst_eq]
  refine ⟨γ t, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (f (γ t)).val.1 = (projIcc x₀ 1 hx₀le1 t : ℝ)
    rw [hfst_eq, ht_proj]
  · change (f (γ t)).val.2 = sin (projIcc x₀ 1 hx₀le1 t : ℝ)⁻¹
    rw [hsnd_eq, ht_proj]

/-- The closed topologist's sine curve has the fixed-point property. -/
theorem closedSineCurve_fixedPointProperty : FixedPointProperty ClosedTopologistsSineCurve := by
  refine ⟨fun f hf ↦ ?_⟩
  rcases (ClosedTopologistsSineCurve.fst_nonneg
    (f ClosedTopologistsSineCurve.origin).property).eq_or_lt with h0 | hpos
  · have hseg_map : ∀ p : ClosedTopologistsSineCurve, p.val.1 = 0 → (f p).val.1 = 0 := by
      intro p hp
      have hj : Joined ClosedTopologistsSineCurve.origin p :=
        (ClosedTopologistsSineCurve.joined_iff _ _).2
          (by simp [ClosedTopologistsSineCurve.origin, hp])
      have hfj : Joined (f ClosedTopologistsSineCurve.origin) (f p) := hj.map hf
      exact ((ClosedTopologistsSineCurve.joined_iff _ _).1 hfj).1 h0.symm
    let seg : ℝ → ClosedTopologistsSineCurve := fun y ↦
      ⟨(0, (projIcc (-1 : ℝ) 1 (by norm_num) y : ℝ)),
        Or.inr ⟨rfl, (projIcc (-1 : ℝ) 1 (by norm_num) y).property⟩⟩
    have hseg_cont : Continuous seg :=
      (continuous_const.prodMk (continuous_subtype_val.comp
        (LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 1)).continuous)).subtype_mk _
    let φ : ℝ → ℝ := fun y ↦ (f (seg y)).val.2 - y
    have hφ_cont : Continuous φ :=
      (continuous_snd.comp (continuous_subtype_val.comp (hf.comp hseg_cont))).sub continuous_id
    have hbounds : ∀ p : ClosedTopologistsSineCurve, -1 ≤ p.val.2 ∧ p.val.2 ≤ 1 := fun p ↦ by
      rcases p.property with hg | ⟨-, hy⟩
      · rw [(SineCurves.of_mem_graph hg).2]
        exact ⟨neg_one_le_sin _, sin_le_one _⟩
      · exact hy
    have hφ_neg1 : 0 ≤ φ (-1) := by linarith [(hbounds (f (seg (-1)))).1]
    have hφ_1 : φ 1 ≤ 0 := by linarith [(hbounds (f (seg 1))).2]
    obtain ⟨y, hyI, hφy⟩ :=
      intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hφ_cont.continuousOn ⟨hφ_1, hφ_neg1⟩
    have hy_proj : (projIcc (-1 : ℝ) 1 (by norm_num) y : ℝ) = y := by
      simpa using congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hyI)
    refine ⟨seg y, Subtype.ext (Prod.ext (hseg_map (seg y) rfl) ?_)⟩
    change (f (seg y)).val.2 = (projIcc (-1 : ℝ) 1 (by norm_num) y : ℝ)
    rw [hy_proj]
    exact sub_eq_zero.1 hφy
  · exact exists_fixedPt_on_graph (Or.inr SineCurves.zero_mem_limitSegment) subset_union_left
      Subset.rfl hf hpos

/-- The open topologist's sine curve has the fixed-point property. -/
theorem sineCurve_fixedPointProperty : FixedPointProperty TopologistsSineCurve := by
  refine ⟨fun f hf ↦ ?_⟩
  rcases (TopologistsSineCurve.fst_nonneg
    (f TopologistsSineCurve.origin).property).eq_or_lt with h0 | hpos
  · refine ⟨TopologistsSineCurve.origin, Subtype.ext ?_⟩
    rcases (f TopologistsSineCurve.origin).property with heq | hg
    · exact heq
    · exact absurd h0.symm (SineCurves.of_mem_graph hg).1.1.ne'
  · exact exists_fixedPt_on_graph (mem_insert _ _) (subset_insert _ _)
      (insert_subset (Or.inr SineCurves.zero_mem_limitSegment) subset_union_left) hf hpos

/-- Open arc homeomorphic to `Ioo (1 / 2) 1` inside a subset of `closedSineCurve` containing
`graph`. -/
private def openGraphArc {S : Set (ℝ × ℝ)} (hgraph : SineCurves.graph ⊆ S)
    (hS : S ⊆ SineCurves.closedSineCurve) :
    {p : S | (1 / 2 : ℝ) < p.val.1 ∧ p.val.1 < 1} ≃ₜ Ioo (1 / 2 : ℝ) 1 :=
  { toFun := fun p ↦ ⟨p.val.val.1, p.property⟩
    invFun := fun t ↦
      ⟨⟨(t.val, sin t.val⁻¹), hgraph (SineCurves.mk_mem_graph ⟨by linarith [t.property.1],
        t.property.2.le⟩)⟩, t.property⟩
    left_inv := fun p ↦ by
      apply Subtype.ext
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl ?_
      have hg := ClosedTopologistsSineCurve.mem_graph_of_pos (hS p.val.property)
        (by linarith [p.property.1])
      exact (SineCurves.of_mem_graph hg).2.symm
    right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := by
      have hne : ∀ t : Ioo (1 / 2 : ℝ) 1, t.val ≠ 0 := fun t ↦ by linarith [t.property.1]
      exact ((continuous_subtype_val.prodMk
        (continuous_sin.comp (continuous_subtype_val.inv₀ hne))).subtype_mk _).subtype_mk _ }

/-- The closed topologist's sine curve is not homogeneous. -/
theorem closedSineCurve_not_homogeneous : ¬HomogeneousSpace ClosedTopologistsSineCurve :=
  not_homogeneous_of_open_Ioo ClosedTopologistsSineCurve.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const))
    (by norm_num) (openGraphArc subset_union_left Subset.rfl)

/-- The closed topologist's sine curve is not rigid. -/
theorem closedSineCurve_not_rigid : ¬RigidSpace ClosedTopologistsSineCurve :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const))
    (by norm_num) (openGraphArc subset_union_left Subset.rfl)

/-- The closed topologist's sine curve does not embed into `ℝ`. -/
theorem closedSineCurve_not_embeddableInRealLine :
    ¬EmbeddableInRealLine ClosedTopologistsSineCurve :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected
    ClosedTopologistsSineCurve.not_locallyConnectedSpace

/-- The open topologist's sine curve is not homogeneous. -/
theorem sineCurve_not_homogeneous : ¬HomogeneousSpace TopologistsSineCurve :=
  not_homogeneous_of_open_Ioo TopologistsSineCurve.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const))
    (by norm_num)
    (openGraphArc (subset_insert _ _)
      (insert_subset (Or.inr SineCurves.zero_mem_limitSegment) subset_union_left))

/-- The open topologist's sine curve is not rigid. -/
theorem sineCurve_not_rigid : ¬RigidSpace TopologistsSineCurve :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const))
    (by norm_num)
    (openGraphArc (subset_insert _ _)
      (insert_subset (Or.inr SineCurves.zero_mem_limitSegment) subset_union_left))

/-- The open topologist's sine curve does not embed into `ℝ`. -/
theorem sineCurve_not_embeddableInRealLine : ¬EmbeddableInRealLine TopologistsSineCurve :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected
    TopologistsSineCurve.not_locallyConnectedSpace

/-- Open arc homeomorphic to `Ioo (2 / π) 1` inside the extended topologist's sine curve. -/
private def openExtendedArc :
    {p : ExtendedTopologistsSineCurve | 2 / π < p.val.1 ∧ p.val.1 < 1 ∧ p.val.2 < 1} ≃ₜ
      Ioo (2 / π) 1 :=
  { toFun := fun p ↦ ⟨p.val.val.1, p.property.1, p.property.2.1⟩
    invFun := fun t ↦
      have ht0 : 0 < t.val := lt_trans (by positivity) t.property.1
      have hinv_lt : t.val⁻¹ < π / 2 := by
        have h1 : (2 / π)⁻¹ = π / 2 := by rw [inv_div]
        rw [← h1]
        exact (inv_lt_inv₀ ht0 (by positivity)).2 t.property.1
      have hsin_lt : sin t.val⁻¹ < 1 :=
        (strictMonoOn_sin ⟨by linarith [pi_pos, inv_pos.2 ht0], hinv_lt.le⟩
          ⟨by linarith [pi_pos], le_rfl⟩ hinv_lt).trans_eq sin_pi_div_two
      ⟨⟨(t.val, sin t.val⁻¹), Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨ht0, t.property.2.le⟩))⟩,
        t.property.1, t.property.2, hsin_lt⟩
    left_inv := fun p ↦ by
      apply Subtype.ext
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl ?_
      rcases p.val.property with (hg | ⟨h0, -⟩) | ⟨-, h1⟩
      · exact (SineCurves.of_mem_graph hg).2.symm
      · exfalso
        have : (0 : ℝ) < 2 / π := by positivity
        linarith [mem_singleton_iff.1 h0, p.property.1]
      · exfalso
        linarith [mem_singleton_iff.1 h1, p.property.2.2]
    right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := by
      have hne : ∀ t : Ioo (2 / π) 1, t.val ≠ 0 := fun t ↦
        (lt_trans (by positivity) t.property.1).ne'
      exact ((continuous_subtype_val.prodMk
        (continuous_sin.comp (continuous_subtype_val.inv₀ hne))).subtype_mk _).subtype_mk _ }

/-- The extended topologist's sine curve is not homogeneous. -/
theorem extendedSineCurve_not_homogeneous : ¬HomogeneousSpace ExtendedTopologistsSineCurve :=
  not_homogeneous_of_open_Ioo ExtendedTopologistsSineCurve.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
    ((div_lt_one pi_pos).2 (by linarith [pi_gt_three])) openExtendedArc

/-- The extended topologist's sine curve is not rigid. -/
theorem extendedSineCurve_not_rigid : ¬RigidSpace ExtendedTopologistsSineCurve :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
    ((div_lt_one pi_pos).2 (by linarith [pi_gt_three])) openExtendedArc

/-- The extended topologist's sine curve does not embed into `ℝ`. -/
theorem extendedSineCurve_not_embeddableInRealLine :
    ¬EmbeddableInRealLine ExtendedTopologistsSineCurve :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected
    ExtendedTopologistsSineCurve.not_locallyConnectedSpace

/-- Open bottom-arc segment homeomorphic to `Ioo (1 / 4) (3 / 4)` inside the Warsaw circle. -/
private def openWarsawArc :
    {p : WarsawCircle | (1 / 4 : ℝ) < p.val.1 ∧ p.val.1 < 3 / 4 ∧ p.val.2 < -3 / 2} ≃ₜ
      Ioo (1 / 4 : ℝ) (3 / 4) :=
  { toFun := fun p ↦ ⟨p.val.val.1, p.property.1, p.property.2.1⟩
    invFun := fun t ↦
      ⟨⟨(t.val, -2), Or.inr (Or.inl (Or.inr ⟨⟨by linarith [t.property.1],
        by linarith [t.property.2]⟩, rfl⟩))⟩, t.property.1, t.property.2, by norm_num⟩
    left_inv := fun p ↦ by
      apply Subtype.ext
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl ?_
      rcases p.val.property with (hg | ⟨h0, -⟩) | ((⟨h0, -⟩ | ⟨-, h2⟩) | ⟨h1, -⟩)
      · exfalso
        have hsin := neg_one_le_sin p.val.val.1⁻¹
        rw [← (SineCurves.of_mem_graph hg).2] at hsin
        linarith [p.property.2.2]
      · exfalso; linarith [mem_singleton_iff.1 h0, p.property.1]
      · exfalso; linarith [mem_singleton_iff.1 h0, p.property.1]
      · exact (mem_singleton_iff.1 h2).symm
      · exfalso; linarith [mem_singleton_iff.1 h1, p.property.2.1]
    right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _ }

/-- The Warsaw circle is not homogeneous. -/
theorem warsawCircle_not_homogeneous : ¬HomogeneousSpace WarsawCircle :=
  not_homogeneous_of_open_Ioo WarsawCircle.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
    (by norm_num) openWarsawArc

/-- The Warsaw circle is not rigid. -/
theorem warsawCircle_not_rigid : ¬RigidSpace WarsawCircle :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
    (by norm_num) openWarsawArc

/-- The Warsaw circle does not embed into `ℝ`. -/
theorem warsawCircle_not_embeddableInRealLine : ¬EmbeddableInRealLine WarsawCircle :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected
    WarsawCircle.not_locallyConnectedSpace

/-! ### 3. Comb space and infinite brooms -/

/-- The comb space is contractible. -/
theorem combSpace_contractible : ContractibleSpace CombSpace := inferInstance

/-- The comb space has a countable dispersion set. -/
theorem combSpace_hasCountableDispersionSet : HasCountableDispersionSet CombSpace := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hQc : Q.Countable := countable_range _
  let D : Set (ℝ × ℝ) := (Q ×ˢ ({0} : Set ℝ)) ∪ (CombSpace.teeth ×ˢ Q)
  have hDc : D.Countable :=
    (hQc.prod (countable_singleton (0 : ℝ))).union (CombSpace.countable_teeth.prod hQc)
  refine hasCountableDispersionSet_of_plane_set hDc ?_
  intro s hs hsc p hp q hq
  have hsnd_nonneg : ∀ z ∈ s, 0 ≤ z.2 := fun z hz ↦ by
    rcases (hs hz).1 with ⟨-, h0⟩ | ⟨-, hy⟩
    · rw [mem_singleton_iff.1 h0]
    · exact hy.1
  have hsnd_eq : ∀ u ∈ s, ∀ v ∈ s, u.2 = v.2 := by
    intro u hu v hv
    by_contra huv
    have hbtwn : ∀ a b : ℝ × ℝ, a ∈ s → b ∈ s → a.2 < b.2 → False := by
      intro a b ha hb hab
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
      have hconn2 : IsPreconnected (Prod.snd '' s) := hsc.image _ continuous_snd.continuousOn
      obtain ⟨z, hz, hzr⟩ := hconn2.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hr1.le, hr2.le⟩
      have hzpos : 0 < z.2 := by linarith [hsnd_nonneg a ha]
      rcases (hs hz).1 with ⟨-, h0⟩ | ⟨ht, -⟩
      · exact hzpos.ne' (mem_singleton_iff.1 h0)
      · exact (hs hz).2 (Or.inr ⟨ht, ⟨r, hzr.symm⟩⟩)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hbtwn u v hu hv hlt
    · exact hbtwn v u hv hu hgt
  have hpq2 : p.2 = q.2 := hsnd_eq p hp q hq
  have hpq1 : p.1 = q.1 := by
    rcases (hsnd_nonneg p hp).eq_or_lt with hp0 | hppos
    · have hconn1 : IsPreconnected (Prod.fst '' s) := hsc.image _ continuous_fst.continuousOn
      refine subsingleton_of_isPreconnected_disjoint_rat hconn1 ?_ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      rintro _ ⟨z, hz, rfl⟩ ⟨r, hr⟩
      have hz0 : z.2 = 0 := (hsnd_eq z hz p hp).trans hp0.symm
      exact (hs hz).2 (Or.inl ⟨⟨r, hr⟩, hz0⟩)
    · exact CombSpace.fst_eq_of_isPreconnected hsc (fun z hz ↦ (hs hz).1)
        (fun z hz ↦ (hsnd_eq z hz p hp).symm ▸ hppos) hp hq
  exact Prod.ext hpq1 hpq2

/-- The comb space has the fixed-point property. -/
theorem combSpace_fixedPointProperty : FixedPointProperty CombSpace := by
  refine ⟨fun f hf ↦ ?_⟩
  let base : ℝ → CombSpace := fun x ↦
    ⟨((projIcc 0 1 zero_le_one x : ℝ), 0), Or.inl ⟨(projIcc 0 1 zero_le_one x).property, rfl⟩⟩
  have hbase_cont : Continuous base :=
    ((continuous_subtype_val.comp (LipschitzWith.projIcc zero_le_one).continuous).prodMk
      continuous_const).subtype_mk _
  let g : ℝ → ℝ := fun x ↦ (f (base x)).val.1 - x
  have hg_cont : Continuous g :=
    (continuous_fst.comp (continuous_subtype_val.comp (hf.comp hbase_cont))).sub continuous_id
  have hcomb_fst : ∀ p : CombSpace, 0 ≤ p.val.1 ∧ p.val.1 ≤ 1 := fun p ↦ by
    rcases p.property with ⟨hI, -⟩ | ⟨ht, -⟩
    · exact hI
    · exact CombSpace.teeth_subset_Icc ht
  have hcomb_snd : ∀ p : CombSpace, 0 ≤ p.val.2 ∧ p.val.2 ≤ 1 := fun p ↦ by
    rcases p.property with ⟨-, h0⟩ | ⟨-, hI⟩
    · rw [mem_singleton_iff.1 h0]; exact ⟨le_rfl, zero_le_one⟩
    · exact hI
  have hg0 : 0 ≤ g 0 := by dsimp [g]; linarith [(hcomb_fst (f (base 0))).1]
  have hg1 : g 1 ≤ 0 := by dsimp [g]; linarith [(hcomb_fst (f (base 1))).2]
  obtain ⟨x₀, hx₀I, hgx₀⟩ :=
    intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1, hg0⟩
  have hx₀_proj : (projIcc 0 1 zero_le_one x₀ : ℝ) = x₀ := by
    simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one hx₀I)
  have hfx₀_fst : (f (base x₀)).val.1 = x₀ := sub_eq_zero.1 hgx₀
  rcases (hcomb_snd (f (base x₀))).1.eq_or_lt with hy0 | hypos
  · refine ⟨base x₀, Subtype.ext (Prod.ext ?_ hy0.symm)⟩
    change (f (base x₀)).val.1 = (projIcc 0 1 zero_le_one x₀ : ℝ)
    rw [hfx₀_fst, hx₀_proj]
  · have hx₀_tooth : x₀ ∈ CombSpace.teeth := by
      rcases (f (base x₀)).property with ⟨-, h0⟩ | ⟨ht, -⟩
      · exact absurd (mem_singleton_iff.1 h0) hypos.ne'
      · exact hfx₀_fst ▸ ht
    let tooth : ℝ → CombSpace := fun y ↦
      ⟨(x₀, (projIcc 0 1 zero_le_one y : ℝ)),
        Or.inr ⟨hx₀_tooth, (projIcc 0 1 zero_le_one y).property⟩⟩
    have htooth_cont : Continuous tooth :=
      (continuous_const.prodMk
        (continuous_subtype_val.comp (LipschitzWith.projIcc zero_le_one).continuous)).subtype_mk _
    have htooth0 : tooth 0 = base x₀ := by
      apply Subtype.ext
      dsimp only [tooth, base]
      refine Prod.ext hx₀_proj.symm ?_
      simp [projIcc_left]
    let Z : Set ℝ := {y ∈ Icc (0 : ℝ) 1 | (f (tooth y)).val.2 = 0}
    have hZclosed : IsClosed Z :=
      isClosed_Icc.inter
        (isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp (hf.comp htooth_cont)))
          continuous_const)
    let φ : ℝ → ℝ := fun y ↦ (f (tooth y)).val.2 - y
    have hφ_cont : Continuous φ :=
      (continuous_snd.comp (continuous_subtype_val.comp (hf.comp htooth_cont))).sub continuous_id
    by_cases hZne : Z.Nonempty
    · let b : ℝ := sInf Z
      have hZbdd : BddBelow Z := ⟨0, fun y hy ↦ hy.1.1⟩
      have hbZ : b ∈ Z := hZclosed.csInf_mem hZne hZbdd
      have hb_pos : 0 < b := lt_of_le_of_ne hbZ.1.1 fun h ↦ by
        have h0Z : (0 : ℝ) ∈ Z := h ▸ hbZ
        have := h0Z.2
        rw [htooth0] at this
        exact hypos.ne' this
      have hφ0 : 0 ≤ φ 0 := by dsimp [φ]; rw [htooth0]; linarith
      have hφb : φ b ≤ 0 := by dsimp [φ]; rw [hbZ.2]; linarith
      obtain ⟨y, hyI, hφy⟩ :=
        intermediate_value_Icc' hb_pos.le hφ_cont.continuousOn ⟨hφb, hφ0⟩
      have hy_lt_b : y < b := lt_of_le_of_ne hyI.2 fun h ↦ by
        rw [h] at hφy
        dsimp [φ] at hφy
        rw [hbZ.2] at hφy
        linarith
      have hpos_Ico : ∀ r ∈ Ico (0 : ℝ) b, 0 < (f (tooth r)).val.2 := fun r hr ↦ by
        have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le.trans hbZ.1.2⟩
        have hrnotZ : r ∉ Z := fun hrZ ↦ not_le_of_gt hr.2 (csInf_le hZbdd hrZ)
        exact (hcomb_snd (f (tooth r))).1.lt_of_ne' fun h0 ↦ hrnotZ ⟨hrI, h0⟩
      have hfst_y : (f (tooth y)).val.1 = x₀ := by
        have h := CombSpace.fst_eq_of_isPreconnected
          (isPreconnected_Ico.image (Subtype.val ∘ f ∘ tooth)
            (continuous_subtype_val.comp (hf.comp htooth_cont)).continuousOn)
          (by rintro _ ⟨r, -, rfl⟩; exact (f (tooth r)).property)
          (by rintro _ ⟨r, hr, rfl⟩; exact hpos_Ico r hr)
          (mem_image_of_mem _ ⟨hyI.1, hy_lt_b⟩)
          (mem_image_of_mem _ ⟨le_rfl, hb_pos⟩)
        simpa [htooth0, hfx₀_fst] using h
      have hy_proj : (projIcc 0 1 zero_le_one y : ℝ) = y := by
        simpa using congrArg Subtype.val
          (projIcc_of_mem zero_le_one ⟨hyI.1, hyI.2.trans hbZ.1.2⟩)
      refine ⟨tooth y, Subtype.ext (Prod.ext hfst_y ?_)⟩
      change (f (tooth y)).val.2 = (projIcc 0 1 zero_le_one y : ℝ)
      rw [hy_proj]
      exact sub_eq_zero.1 hφy
    · have hpos_Icc : ∀ r ∈ Icc (0 : ℝ) 1, 0 < (f (tooth r)).val.2 := fun r hr ↦
        (hcomb_snd (f (tooth r))).1.lt_of_ne' fun h0 ↦ hZne ⟨r, hr, h0⟩
      have hφ0 : 0 ≤ φ 0 := by dsimp [φ]; rw [htooth0]; linarith
      have hφ1 : φ 1 ≤ 0 := by dsimp [φ]; linarith [(hcomb_snd (f (tooth 1))).2]
      obtain ⟨y, hyI, hφy⟩ :=
        intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨hφ1, hφ0⟩
      have hfst_y : (f (tooth y)).val.1 = x₀ := by
        have h := CombSpace.fst_eq_of_isPreconnected
          (isPreconnected_Icc.image (Subtype.val ∘ f ∘ tooth)
            (continuous_subtype_val.comp (hf.comp htooth_cont)).continuousOn)
          (by rintro _ ⟨r, -, rfl⟩; exact (f (tooth r)).property)
          (by rintro _ ⟨r, hr, rfl⟩; exact hpos_Icc r hr)
          (mem_image_of_mem _ hyI)
          (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
        simpa [htooth0, hfx₀_fst] using h
      have hy_proj : (projIcc 0 1 zero_le_one y : ℝ) = y := by
        simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one hyI)
      refine ⟨tooth y, Subtype.ext (Prod.ext hfst_y ?_)⟩
      change (f (tooth y)).val.2 = (projIcc 0 1 zero_le_one y : ℝ)
      rw [hy_proj]
      exact sub_eq_zero.1 hφy

/-- Open segment on the rightmost tooth `{1} × (1 / 4, 3 / 4)` of the comb space. -/
private def openCombTooth :
    {p : CombSpace | (3 / 4 : ℝ) < p.val.1 ∧ 1 / 4 < p.val.2 ∧ p.val.2 < 3 / 4} ≃ₜ
      Ioo (1 / 4 : ℝ) (3 / 4) :=
  { toFun := fun p ↦ ⟨p.val.val.2, p.property.2.1, p.property.2.2⟩
    invFun := fun t ↦
      ⟨⟨(1, t.val), Or.inr ⟨by simpa using CombSpace.one_div_succ_mem_teeth 0,
        by linarith [t.property.1], by linarith [t.property.2]⟩⟩,
        by norm_num, t.property.1, t.property.2⟩
    left_inv := fun p ↦ by
      apply Subtype.ext
      apply Subtype.ext
      dsimp only
      refine Prod.ext ?_ rfl
      rcases p.val.property with ⟨-, h0⟩ | ⟨ht, -⟩
      · exfalso; linarith [mem_singleton_iff.1 h0, p.property.2.1]
      · rcases ht with h0 | ⟨n, hn⟩
        · exfalso; linarith [mem_singleton_iff.1 h0, p.property.1]
        · rcases n with _ | k
          · simpa using hn
          · exfalso
            have hle : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num)
                (by push_cast; linarith [k.cast_nonneg' (α := ℝ)])
            linarith [hn, p.property.1]
    right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }

/-- The comb space is not homogeneous. -/
theorem combSpace_not_homogeneous : ¬HomogeneousSpace CombSpace :=
  not_homogeneous_of_open_Ioo CombSpace.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
    (by norm_num) openCombTooth

/-- The comb space is not rigid. -/
theorem combSpace_not_rigid : ¬RigidSpace CombSpace :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
    (by norm_num) openCombTooth

/-- The comb space does not embed into `ℝ`. -/
theorem combSpace_not_embeddableInRealLine : ¬EmbeddableInRealLine CombSpace :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected CombSpace.not_locallyConnectedSpace

/-- The closed infinite broom is contractible (straight-line contraction to the origin along its
rays). -/
theorem closedInfiniteBroom_contractible : ContractibleSpace ClosedInfiniteBroom := by
  rw [contractible_iff_id_nullhomotopic]
  let orig : ClosedInfiniteBroom := ⟨(0, 0), Or.inl Broom.zero_mem_bristles⟩
  have hmem : ∀ (r : unitInterval) (p : ClosedInfiniteBroom),
      ((1 - (r : ℝ)) * p.val.1, (1 - (r : ℝ)) * p.val.2) ∈ Broom.closedInfiniteBroom := by
    intro r p
    have hp : p.val ∈ Broom.spread '' (Icc 0 1 ×ˢ CombSpace.teeth) :=
      Broom.closedInfiniteBroom_eq.subset p.property
    obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ := hp
    refine Broom.closedInfiniteBroom_eq.symm.subset ⟨((1 - (r : ℝ)) * t, s),
      ⟨unitInterval.mul_mem ⟨by linarith [r.property.2],
        by linarith [r.property.1]⟩ ht, hs⟩, ?_⟩
    rw [← hts]
    dsimp [Broom.spread]
    exact Prod.ext rfl (by ring)
  refine ⟨orig, ⟨{
    toFun := fun x ↦ ⟨((1 - (x.1 : ℝ)) * x.2.val.1, (1 - (x.1 : ℝ)) * x.2.val.2), hmem x.1 x.2⟩
    continuous_toFun := by
      have h1 : Continuous (fun x : unitInterval × ClosedInfiniteBroom ↦ 1 - (x.1 : ℝ)) :=
        continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous (fun x : unitInterval × ClosedInfiniteBroom ↦ x.2.val.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      have h3 : Continuous (fun x : unitInterval × ClosedInfiniteBroom ↦ x.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      exact ((h1.mul h2).prodMk (h1.mul h3)).subtype_mk _
    map_zero_left := fun p ↦ Subtype.ext (Prod.ext (by simp) (by simp))
    map_one_left := fun p ↦ Subtype.ext (Prod.ext (by simp [orig]) (by simp [orig])) }⟩⟩

/-- The closed infinite broom has the fixed-point property. -/
theorem closedInfiniteBroom_fixedPointProperty : FixedPointProperty ClosedInfiniteBroom := by
  refine ⟨fun f hf ↦ ?_⟩
  let orig : ClosedInfiniteBroom := ⟨(0, 0), Or.inl Broom.zero_mem_bristles⟩
  have hfst_Icc : ∀ p : ClosedInfiniteBroom, 0 ≤ p.val.1 ∧ p.val.1 ≤ 1 := fun p ↦ by
    have hp : p.val ∈ Broom.spread '' (Icc 0 1 ×ˢ CombSpace.teeth) :=
      Broom.closedInfiniteBroom_eq ▸ p.property
    obtain ⟨⟨t, s⟩, ⟨ht, -⟩, hts⟩ := hp
    rw [← hts]
    exact ht
  have hzero_eq : ∀ p : ClosedInfiniteBroom, p.val.1 = 0 → p = orig := fun p hp0 ↦ by
    have hp : p.val ∈ Broom.spread '' (Icc 0 1 ×ˢ CombSpace.teeth) :=
      Broom.closedInfiniteBroom_eq ▸ p.property
    obtain ⟨⟨t, s⟩, ⟨-, -⟩, hts⟩ := hp
    have ht0 : t = 0 := by rw [← hts] at hp0; exact hp0
    apply Subtype.ext
    rw [← hts, ht0]
    simp [Broom.spread, orig]
  rcases (hfst_Icc (f orig)).1.eq_or_lt with h0 | hpos
  · exact ⟨orig, hzero_eq (f orig) h0.symm⟩
  · have hf0_mem : (f orig).val ∈ Broom.spread '' (Icc 0 1 ×ˢ CombSpace.teeth) :=
      Broom.closedInfiniteBroom_eq ▸ (f orig).property
    obtain ⟨⟨t₀, s₀⟩, ⟨-, hs₀⟩, hts₀⟩ := hf0_mem
    have ht₀_eq : t₀ = (f orig).val.1 := by rw [← hts₀]; rfl
    have hsnd₀ : (f orig).val.2 = (f orig).val.1 * s₀ := by rw [← hts₀]; rfl
    let ray : ℝ → ClosedInfiniteBroom := fun t ↦
      ⟨Broom.spread ((projIcc 0 1 zero_le_one t : ℝ), s₀), by
        rw [Broom.closedInfiniteBroom_eq]
        exact ⟨((projIcc 0 1 zero_le_one t : ℝ), s₀),
          ⟨(projIcc 0 1 zero_le_one t).property, hs₀⟩, rfl⟩⟩
    have hray_cont : Continuous ray :=
      (Broom.continuous_spread.comp
        ((continuous_subtype_val.comp (LipschitzWith.projIcc zero_le_one).continuous).prodMk
          continuous_const)).subtype_mk _
    have hray0 : ray 0 = orig := by
      apply Subtype.ext
      simp [ray, orig, Broom.spread, projIcc_left]
    let Z : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (f (ray t)).val.1 = 0}
    have hZclosed : IsClosed Z :=
      isClosed_Icc.inter
        (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp (hf.comp hray_cont)))
          continuous_const)
    let φ : ℝ → ℝ := fun t ↦ (f (ray t)).val.1 - t
    have hφ_cont : Continuous φ :=
      (continuous_fst.comp (continuous_subtype_val.comp (hf.comp hray_cont))).sub continuous_id
    by_cases hZne : Z.Nonempty
    · let b : ℝ := sInf Z
      have hZbdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
      have hbZ : b ∈ Z := hZclosed.csInf_mem hZne hZbdd
      have hb_pos : 0 < b := lt_of_le_of_ne hbZ.1.1 fun h ↦ by
        have h0Z : (0 : ℝ) ∈ Z := h ▸ hbZ
        have := h0Z.2
        rw [hray0] at this
        exact hpos.ne' this
      have hφ0 : 0 ≤ φ 0 := by dsimp [φ]; rw [hray0]; linarith
      have hφb : φ b ≤ 0 := by dsimp [φ]; rw [hbZ.2]; linarith
      obtain ⟨t, htI, hφt⟩ :=
        intermediate_value_Icc' hb_pos.le hφ_cont.continuousOn ⟨hφb, hφ0⟩
      have ht_lt_b : t < b := lt_of_le_of_ne htI.2 fun h ↦ by
        rw [h] at hφt
        dsimp [φ] at hφt
        rw [hbZ.2] at hφt
        linarith
      have hpos_Ico : ∀ r ∈ Ico (0 : ℝ) b, 0 < (f (ray r)).val.1 := fun r hr ↦ by
        have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le.trans hbZ.1.2⟩
        have hrnotZ : r ∉ Z := fun hrZ ↦ not_le_of_gt hr.2 (csInf_le hZbdd hrZ)
        exact (hfst_Icc (f (ray r))).1.lt_of_ne' fun h0 ↦ hrnotZ ⟨hrI, h0⟩
      have hsl := Broom.slope_eq_of_isPreconnected
        (isPreconnected_Ico.image (Subtype.val ∘ f ∘ ray)
          (continuous_subtype_val.comp (hf.comp hray_cont)).continuousOn)
        (by rintro _ ⟨r, -, rfl⟩; exact (f (ray r)).property)
        (by rintro _ ⟨r, hr, rfl⟩; exact hpos_Ico r hr)
        (mem_image_of_mem _ ⟨htI.1, ht_lt_b⟩)
        (mem_image_of_mem _ ⟨le_rfl, hb_pos⟩)
      have hfst_t : (f (ray t)).val.1 = t := sub_eq_zero.1 hφt
      have ht_pos : 0 < t := hfst_t ▸ hpos_Ico t ⟨htI.1, ht_lt_b⟩
      have hsnd_t : (f (ray t)).val.2 = t * s₀ := by
        have h0s : (f (ray 0)).val.2 / (f (ray 0)).val.1 = s₀ := by
          rw [hray0, hsnd₀, mul_div_cancel_left₀ _ hpos.ne']
        have ht_div : (f (ray t)).val.2 / t = s₀ := by
          simpa [hfst_t, h0s] using hsl
        exact ((div_eq_iff ht_pos.ne').1 ht_div).trans (mul_comm _ _)
      have ht_proj : (projIcc 0 1 zero_le_one t : ℝ) = t := by
        simpa using congrArg Subtype.val
          (projIcc_of_mem zero_le_one ⟨htI.1, htI.2.trans hbZ.1.2⟩)
      refine ⟨ray t, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (f (ray t)).val.1 = (projIcc 0 1 zero_le_one t : ℝ)
        rw [hfst_t, ht_proj]
      · change (f (ray t)).val.2 = (projIcc 0 1 zero_le_one t : ℝ) * s₀
        rw [hsnd_t, ht_proj]
    · have hpos_Icc : ∀ r ∈ Icc (0 : ℝ) 1, 0 < (f (ray r)).val.1 := fun r hr ↦
        (hfst_Icc (f (ray r))).1.lt_of_ne' fun h0 ↦ hZne ⟨r, hr, h0⟩
      have hφ0 : 0 ≤ φ 0 := by dsimp [φ]; rw [hray0]; linarith
      have hφ1 : φ 1 ≤ 0 := by dsimp [φ]; linarith [(hfst_Icc (f (ray 1))).2]
      obtain ⟨t, htI, hφt⟩ :=
        intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨hφ1, hφ0⟩
      have hsl := Broom.slope_eq_of_isPreconnected
        (isPreconnected_Icc.image (Subtype.val ∘ f ∘ ray)
          (continuous_subtype_val.comp (hf.comp hray_cont)).continuousOn)
        (by rintro _ ⟨r, -, rfl⟩; exact (f (ray r)).property)
        (by rintro _ ⟨r, hr, rfl⟩; exact hpos_Icc r hr)
        (mem_image_of_mem _ htI)
        (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
      have hfst_t : (f (ray t)).val.1 = t := sub_eq_zero.1 hφt
      have ht_pos : 0 < t := hfst_t ▸ hpos_Icc t htI
      have hsnd_t : (f (ray t)).val.2 = t * s₀ := by
        have h0s : (f (ray 0)).val.2 / (f (ray 0)).val.1 = s₀ := by
          rw [hray0, hsnd₀, mul_div_cancel_left₀ _ hpos.ne']
        have ht_div : (f (ray t)).val.2 / t = s₀ := by
          simpa [hfst_t, h0s] using hsl
        exact ((div_eq_iff ht_pos.ne').1 ht_div).trans (mul_comm _ _)
      have ht_proj : (projIcc 0 1 zero_le_one t : ℝ) = t := by
        simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one htI)
      refine ⟨ray t, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (f (ray t)).val.1 = (projIcc 0 1 zero_le_one t : ℝ)
        rw [hfst_t, ht_proj]
      · change (f (ray t)).val.2 = (projIcc 0 1 zero_le_one t : ℝ) * s₀
        rw [hsnd_t, ht_proj]

/-- The closed infinite broom has a countable dispersion set. -/
theorem closedInfiniteBroom_hasCountableDispersionSet :
    HasCountableDispersionSet ClosedInfiniteBroom := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  let D : Set (ℝ × ℝ) := Broom.spread '' (Q ×ˢ CombSpace.teeth)
  have hDc : D.Countable := ((countable_range _).prod CombSpace.countable_teeth).image _
  refine hasCountableDispersionSet_of_plane_set hDc ?_
  intro s hs hsc p hp q hq
  have hfst_eq : ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 := by
    intro u hu v hv
    by_contra huv
    have hbtwn : ∀ a b : ℝ × ℝ, a ∈ s → b ∈ s → a.1 < b.1 → False := by
      intro a b ha hb hab
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
      have hconn1 : IsPreconnected (Prod.fst '' s) := hsc.image _ continuous_fst.continuousOn
      obtain ⟨z, hz, hzr⟩ := hconn1.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hr1.le, hr2.le⟩
      have hzm := (hs hz).1
      rw [Broom.closedInfiniteBroom_eq] at hzm
      obtain ⟨⟨t, c⟩, ⟨-, hc⟩, htc⟩ := hzm
      have htr : t = (r : ℝ) := by rw [← htc] at hzr; exact hzr
      exact (hs hz).2 ⟨(t, c), ⟨⟨r, htr.symm⟩, hc⟩, htc⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hbtwn u v hu hv hlt
    · exact hbtwn v u hv hu hgt
  have hpq1 : p.1 = q.1 := hfst_eq p hp q hq
  have hp_mem := (hs hp).1
  rw [Broom.closedInfiniteBroom_eq] at hp_mem
  obtain ⟨⟨tp, sp⟩, ⟨htp, -⟩, htp_eq⟩ := hp_mem
  have hp1_nonneg : 0 ≤ p.1 := by rw [← htp_eq]; exact htp.1
  rcases hp1_nonneg.eq_or_lt with hp0 | hppos
  · have hq_mem := (hs hq).1
    rw [Broom.closedInfiniteBroom_eq] at hq_mem
    obtain ⟨⟨tq, sq⟩, ⟨-, -⟩, htq_eq⟩ := hq_mem
    have htp0 : tp = 0 := by rw [← htp_eq] at hp0; exact hp0.symm
    have htq0 : tq = 0 := by rw [hpq1, ← htq_eq] at hp0; exact hp0.symm
    rw [← htp_eq, ← htq_eq, htp0, htq0]
    simp [Broom.spread]
  · have hsl := Broom.slope_eq_of_isPreconnected hsc (fun z hz ↦ (hs hz).1)
      (fun z hz ↦ (hfst_eq z hz p hp).symm ▸ hppos) hp hq
    rw [← hpq1] at hsl
    have hpq2 : p.2 = q.2 := by
      have := congrArg (fun v : ℝ ↦ v * p.1) hsl
      simpa [div_mul_cancel₀ _ hppos.ne'] using this
    exact Prod.ext hpq1 hpq2

/-- The infinite broom has a countable dispersion set. -/
theorem infiniteBroom_hasCountableDispersionSet : HasCountableDispersionSet InfiniteBroom :=
  hasCountableDispersionSet_of_subset Broom.infiniteBroom_subset
    closedInfiniteBroom_hasCountableDispersionSet

/-- Open segment on the topmost bristle `{(t, t) | 1 / 4 < t < 3 / 4}` inside a broom space. -/
private def openBroomBristle {S : Set (ℝ × ℝ)} (hb : Broom.bristles ⊆ S)
    (hS : S ⊆ Broom.closedInfiniteBroom) :
    {p : S | (1 / 4 : ℝ) < p.val.1 ∧ p.val.1 < 3 / 4 ∧ (2 / 3 : ℝ) * p.val.1 < p.val.2} ≃ₜ
      Ioo (1 / 4 : ℝ) (3 / 4) :=
  { toFun := fun p ↦ ⟨p.val.val.1, p.property.1, p.property.2.1⟩
    invFun := fun t ↦
      ⟨⟨(t.val, t.val), hb (Broom.mem_bristles.2 ⟨0, ⟨by linarith [t.property.1],
        by linarith [t.property.2]⟩, by simp⟩)⟩,
        t.property.1, t.property.2, by linarith [t.property.1]⟩
    left_inv := fun p ↦ by
      apply Subtype.ext
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl ?_
      have hp := hS p.val.property
      rcases hp with hbr | ⟨-, h0⟩
      · obtain ⟨n, -, hn⟩ := Broom.mem_bristles.1 hbr
        rcases n with _ | k
        · simp at hn; exact hn.symm
        · exfalso
          have hle : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num)
              (by push_cast; linarith [k.cast_nonneg' (α := ℝ)])
          have hp1 : 0 < p.val.val.1 := by linarith [p.property.1]
          have hmul : p.val.val.1 * (1 / (((k + 1 : ℕ) : ℝ) + 1)) ≤ p.val.val.1 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hle hp1.le
          linarith [hn, p.property.2.2]
      · exfalso
        have h0' : p.val.val.2 = 0 := mem_singleton_iff.1 h0
        linarith [p.property.1, p.property.2.2]
    right_inv := fun _ ↦ Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      ((continuous_subtype_val.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }

/-- The closed infinite broom is not homogeneous. -/
theorem closedInfiniteBroom_not_homogeneous : ¬HomogeneousSpace ClosedInfiniteBroom :=
  not_homogeneous_of_open_Ioo ClosedInfiniteBroom.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          (continuous_snd.comp continuous_subtype_val))))
    (by norm_num) (openBroomBristle subset_union_left Subset.rfl)

/-- The closed infinite broom is not rigid. -/
theorem closedInfiniteBroom_not_rigid : ¬RigidSpace ClosedInfiniteBroom :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          (continuous_snd.comp continuous_subtype_val))))
    (by norm_num) (openBroomBristle subset_union_left Subset.rfl)

/-- The closed infinite broom does not embed into `ℝ`. -/
theorem closedInfiniteBroom_not_embeddableInRealLine :
    ¬EmbeddableInRealLine ClosedInfiniteBroom :=
  not_embeddableInRealLine_of_preconnected_not_locallyConnected
    ClosedInfiniteBroom.not_locallyConnectedSpace

/-- The infinite broom is not homogeneous. -/
theorem infiniteBroom_not_homogeneous : ¬HomogeneousSpace InfiniteBroom :=
  not_homogeneous_of_open_Ioo InfiniteBroom.not_locallyConnectedSpace
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          (continuous_snd.comp continuous_subtype_val))))
    (by norm_num) (openBroomBristle subset_union_left Broom.infiniteBroom_subset)

/-- The infinite broom is not rigid. -/
theorem infiniteBroom_not_rigid : ¬RigidSpace InfiniteBroom :=
  not_rigid_of_open_Ioo
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          (continuous_snd.comp continuous_subtype_val))))
    (by norm_num) (openBroomBristle subset_union_left Broom.infiniteBroom_subset)

/-- The infinite broom does not embed into `ℝ`. -/
theorem infiniteBroom_not_embeddableInRealLine : ¬EmbeddableInRealLine InfiniteBroom := by
  have _ : PreconnectedSpace InfiniteBroom := InfiniteBroom.preconnectedSpace
  exact not_embeddableInRealLine_of_preconnected_not_locallyConnected
    InfiniteBroom.not_locallyConnectedSpace

/-! ### 4. Complete Erdős space and its dispersion-point extension -/

/-- Swap coordinates `0` and `1` in real `ℓ²(ℕ, ℝ)`. -/
private def swap01 (x : CompleteErdos.Ambient) : CompleteErdos.Ambient :=
  x + lp.single 2 0 (x 1 - x 0) + lp.single 2 1 (x 0 - x 1)

private theorem swap01_apply (x : CompleteErdos.Ambient) (n : ℕ) :
    swap01 x n = x (Equiv.swap 0 1 n) := by
  change (x + lp.single 2 0 (x 1 - x 0) + lp.single 2 1 (x 0 - x 1) : CompleteErdos.Ambient) n = _
  rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, lp.coeFn_single, lp.coeFn_single]
  rcases n with _ | _ | k
  · simp
  · simp
  · have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]

private theorem swap01_invol (x : CompleteErdos.Ambient) : swap01 (swap01 x) = x := by
  apply lp.ext
  funext n
  rw [swap01_apply, swap01_apply, Equiv.swap_apply_self]

private theorem continuous_swap01 : Continuous swap01 := by
  have hc : ∀ n : ℕ, Continuous (fun x : CompleteErdos.Ambient ↦ x n) := fun n ↦
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous
  exact (continuous_id.add ((lp.isometry_single (p := 2) 0).continuous.comp
    ((hc 1).sub (hc 0)))).add
    ((lp.isometry_single (p := 2) 1).continuous.comp ((hc 0).sub (hc 1)))

private theorem swap01_smul (c : ℝ) (x : CompleteErdos.Ambient) :
    swap01 (c • x) = c • swap01 x := by
  apply lp.ext
  funext n
  simp [swap01_apply]

private theorem norm_swap01 (x : CompleteErdos.Ambient) : ‖swap01 x‖ = ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp (swap01 x), lp.norm_eq_tsum_rpow hp x]
  congr 1
  simpa only [swap01_apply] using
    (Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal)

/-- Complete Erdős space is nowhere locally compact. -/
theorem completeErdos_nowhereLocallyCompact : NowhereLocallyCompactSpace CompleteErdos :=
  ⟨fun _ ↦ CompleteErdos.interior_eq_empty_of_isCompact⟩

/-- Complete Erdős space has no isolated points. -/
theorem completeErdos_not_hasIsolatedPoint : ¬HasIsolatedPoint CompleteErdos :=
  CompleteErdos.not_hasIsolatedPoint

/-- Complete Erdős space is not rigid (swapping coordinates `0` and `1` is a nontrivial
autohomeomorphism). -/
theorem completeErdos_not_rigid : ¬RigidSpace CompleteErdos := by
  intro hrig
  have hmem : ∀ x : CompleteErdos, swap01 x.val ∈ CompleteErdos.carrier := fun x n ↦ by
    rw [swap01_apply]
    exact x.property (Equiv.swap 0 1 n)
  let h : CompleteErdos ≃ₜ CompleteErdos :=
    { toFun := fun x ↦ ⟨swap01 x.val, hmem x⟩
      invFun := fun x ↦ ⟨swap01 x.val, hmem x⟩
      left_inv := fun x ↦ Subtype.ext (swap01_invol x.val)
      right_inv := fun x ↦ Subtype.ext (swap01_invol x.val)
      continuous_toFun := (continuous_swap01.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_swap01.comp continuous_subtype_val).subtype_mk _ }
  let e₀ : CompleteErdos := ⟨lp.single 2 0 1, fun n ↦ by
    rw [lp.coeFn_single]
    by_cases hn : n = 0
    · subst hn
      simp only [Pi.single_eq_same]
      exact Or.inr ⟨0, by norm_num⟩
    · simp only [Pi.single_eq_of_ne hn]
      exact Or.inl rfl⟩
  have hfix : h e₀ = e₀ := by rw [RigidSpace.out h]; rfl
  have h0 := congrArg (fun x : CompleteErdos ↦ x.val 0) hfix
  change (swap01 e₀.val) 0 = e₀.val 0 at h0
  rw [swap01_apply] at h0
  simp [e₀] at h0

/-- Complete Erdős space does not embed into `ℝ` (it is punctiform and not zero-dimensional). -/
theorem completeErdos_not_embeddableInRealLine : ¬EmbeddableInRealLine CompleteErdos := by
  intro _
  have _ : PunctiformSpace CompleteErdos := totallyDisconnected_punctiform
  exact CompleteErdos.not_zeroDimensionalSpace embeddableInRealLine_punctiform_zeroDimensional

/-- The complete Erdős dispersion-point space is not rigid (swapping coordinates `0` and `1` in
`ℓ²(ℕ, ℝ)` preserves norms and lifts to a nontrivial autohomeomorphism fixing `point`). -/
theorem completeErdosDispersion_not_rigid : ¬RigidSpace CompleteErdosInfinity := by
  intro hrig
  let F : ℓ²(ℕ, ℝ) × ℝ → ℓ²(ℕ, ℝ) × ℝ := fun z ↦ (swap01 z.1, z.2)
  have hF_cont : Continuous F := (continuous_swap01.comp continuous_fst).prodMk continuous_snd
  have hF_invol : ∀ z, F (F z) = z := fun z ↦ Prod.ext (swap01_invol z.1) rfl
  have hF_mem : ∀ z : CompleteErdosInfinity,
      F z.val ∈ NormInfinity.extension {x | ∀ n, x n ∈ dyadicValues} := by
    intro z
    rcases z.property with hz0 | ⟨x, hx, hxz⟩
    · left
      rw [hz0]
      dsimp only [F]
      refine Prod.ext ?_ rfl
      apply lp.ext
      funext n
      rw [swap01_apply]
      rfl
    · right
      refine ⟨swap01 x, fun n ↦ by rw [swap01_apply]; exact hx (Equiv.swap 0 1 n), ?_⟩
      rw [← hxz]
      have hh : NormInfinity.height (swap01 x) = NormInfinity.height x := by
        simp [NormInfinity.height, norm_swap01]
      apply Prod.ext
      · change NormInfinity.height (swap01 x) ^ 2 • swap01 x =
          swap01 (NormInfinity.height x ^ 2 • x)
        rw [hh, swap01_smul]
      · exact hh
  let h : CompleteErdosInfinity ≃ₜ CompleteErdosInfinity :=
    { toFun := fun z ↦ ⟨F z.val, hF_mem z⟩
      invFun := fun z ↦ ⟨F z.val, hF_mem z⟩
      left_inv := fun z ↦ Subtype.ext (hF_invol z.val)
      right_inv := fun z ↦ Subtype.ext (hF_invol z.val)
      continuous_toFun := (hF_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hF_cont.comp continuous_subtype_val).subtype_mk _ }
  let x₀ : CompleteErdosSpace := ⟨lp.single 2 0 1, fun n ↦ by
    rw [lp.coeFn_single]
    by_cases hn : n = 0
    · subst hn
      simp only [Pi.single_eq_same]
      exact Or.inr ⟨0, by norm_num⟩
    · simp only [Pi.single_eq_of_ne hn]
      exact Or.inl rfl⟩
  let z₀ : CompleteErdosInfinity := CompleteErdosInfinity.ofErdos x₀
  have hfix : h z₀ = z₀ := by rw [RigidSpace.out h]; rfl
  have h0 := congrArg (fun z : CompleteErdosInfinity ↦ z.val.1 0) hfix
  change (swap01 (NormInfinity.height x₀.val ^ 2 • x₀.val)) 0 =
    (NormInfinity.height x₀.val ^ 2 • x₀.val) 0 at h0
  rw [swap01_apply] at h0
  have hhpos : 0 < NormInfinity.height x₀.val ^ 2 := sq_pos_of_pos (NormInfinity.height_pos x₀.val)
  simp [x₀, lp.coeFn_single] at h0
  exact hhpos.ne' h0.symm

/-- The complete Erdős dispersion-point space does not embed into `ℝ` (it is connected,
nontrivial, and punctiform). -/
theorem completeErdosDispersion_not_embeddableInRealLine :
    ¬EmbeddableInRealLine CompleteErdosInfinity := by
  intro _
  have _ : PunctiformSpace CompleteErdosInfinity := biconnected_t2_punctiform
  have _ : ZeroDimensionalSpace CompleteErdosInfinity :=
    embeddableInRealLine_punctiform_zeroDimensional
  have _ : TotallySeparatedSpace CompleteErdosInfinity := inferInstance
  have hsub : Subsingleton CompleteErdosInfinity := subsingleton_of_preconnected_totallyDisconnected
  exact CompleteErdosInfinity.ofErdos_ne_point 0 (hsub.elim _ _)

end TopologyByExample.PolishSpaces
