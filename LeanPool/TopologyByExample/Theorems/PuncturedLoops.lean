/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim

/-!
# Null-homotopic punctured loops: boundary versus interior points

We use the following local homeomorphism invariant of a point `p` of a space `X`
(`HasNullHomotopicPuncturedLoops X p`): every neighbourhood `U` of `p` contains a neighbourhood
`V` such that every loop in `V \ {p}` (parametrised by the boundary of a square) is null-homotopic
in `U \ {p}`. Points `(x, 0)` on the edge of the closed half-plane `ℝ × [0, 1)` have it, by a
straight-line homotopy; points `(x, y)` with `y > 0` do not, because the boundary of a square is
not null-homotopic in the punctured plane (a consequence of Brouwer's fixed point theorem in
dimension two). The invariant is preserved by homeomorphisms and, being local, transfers along
open embeddings (`hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding`).

All declarations except the last are adapted from the section on the closed half-plane of
`TopologyByExample.Theorems.PolishSpacesSmallStrata` (a file written by Gemini, Google's AI model,
under the direction of David R. MacIver), where they are private: they are copied essentially
verbatim, made public and moved into this namespace. The transfer along open embeddings
(`hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding`) is added here.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function unitInterval

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4583

open TopologyByExample.PolishSpaces

/-- Boundary of the unit `L∞` square `[-1, 1]²`. -/
abbrev SquareBdy := {p : ℝ × ℝ // max |p.1| |p.2| = 1}

/-- Closed unit `L∞` square `[-1, 1]²`. -/
abbrev SquareDisc := {p : ℝ × ℝ // max |p.1| |p.2| ≤ 1}

/-- Homeomorphism between `SquareDisc` and `Fin 2 → unitInterval`. -/
def squareDiscHomeoFin2I : SquareDisc ≃ₜ (Fin 2 → I) where
  toFun p i := match i with
    | ⟨0, _⟩ => ⟨(p.val.1 + 1) / 2, by
        have h := abs_le.1 (le_trans (le_max_left _ _) p.property)
        constructor <;> linarith⟩
    | ⟨1, _⟩ => ⟨(p.val.2 + 1) / 2, by
        have h := abs_le.1 (le_trans (le_max_right _ _) p.property)
        constructor <;> linarith⟩
  invFun f := ⟨(2 * (f 0 : ℝ) - 1, 2 * (f 1 : ℝ) - 1), by
    rw [max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith [(f 0).property.1], by linarith [(f 0).property.2]⟩,
      ⟨by linarith [(f 1).property.1], by linarith [(f 1).property.2]⟩⟩⟩
  left_inv p := Subtype.ext (Prod.ext (by ring) (by ring))
  right_inv f := by
    ext i
    fin_cases i <;> dsimp <;> ring
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact (((continuous_fst.comp continuous_subtype_val).add
        continuous_const).div_const 2).subtype_mk _
    · exact (((continuous_snd.comp continuous_subtype_val).add
        continuous_const).div_const 2).subtype_mk _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub
      continuous_const).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 1))).sub
        continuous_const)) fun f ↦ by
    dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    rw [max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith [(f 0).property.1], by linarith [(f 0).property.2]⟩,
      ⟨by linarith [(f 1).property.1], by linarith [(f 1).property.2]⟩⟩

/-- `SquareDisc` has the fixed-point property (from Brouwer's theorem for `Fin 2 → I`). -/
theorem squareDisc_fixedPointProperty : FixedPointProperty SquareDisc :=
  (Homeomorph.fixedPointProperty_iff squareDiscHomeoFin2I).2 (fixedPointProperty_fin_unitInterval 2)

/-- `SquareBdy` is compact. -/
theorem squareBdy_compact : CompactSpace SquareBdy := by
  have hcl : IsClosed {p : ℝ × ℝ | max |p.1| |p.2| = 1} :=
    isClosed_eq ((continuous_fst.abs).max (continuous_snd.abs)) continuous_const
  have hsub : {p : ℝ × ℝ | max |p.1| |p.2| = 1} ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ h
    have hx : |x| ≤ 1 := le_trans (le_max_left _ _) h.le
    have hy : |y| ≤ 1 := le_trans (le_max_right _ _) h.le
    exact ⟨abs_le.1 hx, abs_le.1 hy⟩
  have hcmp : IsCompact {p : ℝ × ℝ | max |p.1| |p.2| = 1} :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  exact isCompact_iff_compactSpace.1 hcmp

/-- No null-homotopy of the inclusion `SquareBdy → ℝ × ℝ \ {0}` exists. -/
theorem squareBdy_not_nullhomotopic_in_puncturedPlane :
    ¬∃ (H : I × SquareBdy → ℝ × ℝ), Continuous H ∧
      (∀ t u, H (t, u) ≠ (0, 0)) ∧
      (∀ u, H (0, u) = u.val) ∧
      (∃ c, ∀ u, H (1, u) = c) := by
  rintro ⟨H, hHcont, hHne, hH0, c, hH1⟩
  let _ : CompactSpace SquareBdy := squareBdy_compact
  -- Radial projection `ℝ × ℝ \ {0} → SquareBdy`
  let normInf : ℝ × ℝ → ℝ := fun p ↦ max |p.1| |p.2|
  have hnorm_pos : ∀ p : ℝ × ℝ, p ≠ (0, 0) → 0 < normInf p := fun p hp ↦ by
    by_contra hle; push Not at hle
    have h1 : |p.1| ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : |p.2| ≤ 0 := le_trans (le_max_right _ _) hle
    exact hp (Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))
  let rad : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / normInf p, p.2 / normInf p)
  have hrad_norm : ∀ p : ℝ × ℝ, p ≠ (0, 0) → normInf (rad p) = 1 := fun p hp ↦ by
    have hpos : 0 < normInf p := hnorm_pos p hp
    dsimp [rad, normInf]
    rw [abs_div, abs_div, abs_of_pos hpos]
    rw [show max (|p.1| / max |p.1| |p.2|) (|p.2| / max |p.1| |p.2|) =
        max |p.1| |p.2| / max |p.1| |p.2| from by
      rcases le_total |p.1| |p.2| with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (abs_nonneg p.2))]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (abs_nonneg p.1))]]
    exact div_self hpos.ne'
  -- Normalized homotopy `G : I × SquareBdy → ℝ × ℝ` landing in `SquareBdy`
  let G : I × SquareBdy → ℝ × ℝ := fun x ↦ rad (H x)
  have hGcont : Continuous G := by
    have hnorm_cont : Continuous (fun x : I × SquareBdy ↦ normInf (H x)) :=
      (continuous_fst.comp hHcont).abs.max (continuous_snd.comp hHcont).abs
    exact ((continuous_fst.comp hHcont).div hnorm_cont
        fun x ↦ (hnorm_pos _ (hHne x.1 x.2)).ne').prodMk
      ((continuous_snd.comp hHcont).div hnorm_cont
        fun x ↦ (hnorm_pos _ (hHne x.1 x.2)).ne')
  have hG0 : ∀ u : SquareBdy, G (0, u) = u.val := fun u ↦ by
    dsimp [G, rad]
    rw [hH0 u]
    have h1 : normInf u.val = 1 := u.property
    simp [h1]
  have hG1 : ∀ u : SquareBdy, G (1, u) = rad c := fun u ↦ by
    dsimp [G]; rw [hH1 u]
  -- Retraction `R : SquareDisc → ℝ × ℝ` landing in `SquareBdy`, followed by antipodal map `-R`
  let R : SquareDisc → ℝ × ℝ := fun p ↦
    if hp : p.val = (0, 0) then rad c
    else
      let s : I := ⟨1 - normInf p.val, sub_nonneg.2 p.property,
        by linarith [hnorm_pos p.val hp]⟩
      G (s, ⟨rad p.val, hrad_norm p.val hp⟩)
  have hR_norm : ∀ p : SquareDisc, normInf (R p) = 1 := fun p ↦ by
    by_cases hp : p.val = (0, 0)
    · simp only [R, hp, ↓reduceDIte]
      have hcne : c ≠ (0, 0) := by
        have u₀ : SquareBdy := ⟨(1, 0), by norm_num⟩
        exact hH1 u₀ ▸ hHne 1 u₀
      exact hrad_norm c hcne
    · simp only [R, hp, ↓reduceDIte]
      exact hrad_norm _ (hHne _ _)
  have hR_bdy : ∀ p : SquareDisc, normInf p.val = 1 → R p = p.val := fun p hp1 ↦ by
    have hp0 : p.val ≠ (0, 0) := fun h ↦ by simp [normInf, h] at hp1
    simp only [R, hp0, ↓reduceDIte]
    have hs0 : (⟨1 - normInf p.val, sub_nonneg.2 p.property,
        by linarith [hnorm_pos p.val hp0]⟩ : I) = 0 := Subtype.ext (by simp [hp1])
    rw [hs0, hG0]
    dsimp [rad]; simp [hp1]
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.val = (0, 0)
    · -- Continuity at `(0, 0)` using compactness of `SquareBdy`
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hopen_tube : IsOpen {x : I × SquareBdy | dist (G x) (rad c) < ε} :=
        isOpen_lt (hGcont.dist continuous_const) continuous_const
      have h1_mem : ∀ u : SquareBdy, (1, u) ∈ {x : I × SquareBdy | dist (G x) (rad c) < ε} :=
        fun u ↦ by simp [hG1 u, hε]
      have hδ_ex : ∀ u : SquareBdy, ∃ (δ : ℝ) (W : Set SquareBdy),
          0 < δ ∧ IsOpen W ∧ u ∈ W ∧
          ∀ t : I, 1 - δ < (t : ℝ) → ∀ v ∈ W, dist (G (t, v)) (rad c) < ε := fun u ↦ by
        obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, huU₂, hsub⟩ :=
          isOpen_prod_iff.1 hopen_tube 1 u (h1_mem u)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hU₁o.mem_nhds h1U₁)
        refine ⟨δ, U₂, hδ, hU₂o, huU₂, fun t ht v hv ↦ hsub ?_⟩
        refine ⟨hball ?_, hv⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        change -δ < (t : ℝ) - 1 ∧ (t : ℝ) - 1 < δ
        constructor <;> linarith [t.property.2]
      choose δ W hδ hWo huW hWprop using hδ_ex
      have hcov : (univ : Set SquareBdy) ⊆ ⋃ u : SquareBdy, W u := fun u _ ↦
        mem_iUnion.2 ⟨u, huW u⟩
      obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover W hWo hcov
      have hFne : F.Nonempty := by
        have u₀ : SquareBdy := ⟨(1, 0), by norm_num⟩
        obtain ⟨u, huF, _⟩ := mem_iUnion₂.1 (hFcov (mem_univ u₀))
        exact ⟨u, huF⟩
      let δ₀ := F.inf' hFne δ
      have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hFne).2 fun u _ ↦ hδ u
      have hnhds : {q : SquareDisc | normInf q.val < δ₀} ∈ 𝓝 p := by
        have hopen : IsOpen {q : SquareDisc | normInf q.val < δ₀} :=
          isOpen_lt ((continuous_fst.comp continuous_subtype_val).abs.max
            (continuous_snd.comp continuous_subtype_val).abs) continuous_const
        exact hopen.mem_nhds (by simp [normInf, hp, hδ₀])
      filter_upwards [hnhds] with q hq
      have hRp : R p = rad c := by simp [R, hp]
      rw [hRp]
      by_cases hq0 : q.val = (0, 0)
      · simp [R, hq0, hε]
      · simp only [R, hq0, ↓reduceDIte]
        let v : SquareBdy := ⟨rad q.val, hrad_norm q.val hq0⟩
        obtain ⟨u, huF, hvW⟩ := mem_iUnion₂.1 (hFcov (mem_univ v))
        have hδle : δ₀ ≤ δ u := Finset.inf'_le δ huF
        exact hWprop u ⟨1 - normInf q.val, sub_nonneg.2 q.property,
          by linarith [hnorm_pos q.val hq0]⟩ (by dsimp; linarith) v hvW
    · -- Continuity away from `(0, 0)`
      have hnhds : {q : SquareDisc | q.val ≠ (0, 0)} ∈ 𝓝 p :=
        (isClosed_singleton.isOpen_compl.preimage continuous_subtype_val).mem_nhds hp
      let f0 : SquareDisc → ℝ × ℝ := fun q ↦
        G (⟨max 0 (min 1 (1 - normInf q.val)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩,
          if hq : q.val = (0, 0) then ⟨(1, 0), by norm_num⟩
          else ⟨rad q.val, hrad_norm q.val hq⟩)
      have hrad_contAt : ContinuousAt (fun q : SquareDisc ↦
          (if hq : q.val = (0, 0) then (⟨(1, 0), by norm_num⟩ : SquareBdy)
           else ⟨rad q.val, hrad_norm q.val hq⟩)) p := by
        rw [ContinuousAt, tendsto_subtype_rng]
        change ContinuousAt (fun q : SquareDisc ↦
          (if hq : q.val = (0, 0) then (⟨(1, 0), by norm_num⟩ : SquareBdy)
           else ⟨rad q.val, hrad_norm q.val hq⟩).val) p
        have hnorm_cont : Continuous (fun q : SquareDisc ↦ normInf q.val) :=
          (continuous_fst.comp continuous_subtype_val).abs.max
            (continuous_snd.comp continuous_subtype_val).abs
        have hrad_at : ContinuousAt (fun q : SquareDisc ↦ rad q.val) p :=
          ((continuous_fst.comp continuous_subtype_val).continuousAt.div hnorm_cont.continuousAt
            (hnorm_pos p.val hp).ne').prodMk
          ((continuous_snd.comp continuous_subtype_val).continuousAt.div hnorm_cont.continuousAt
            (hnorm_pos p.val hp).ne')
        refine hrad_at.congr ?_
        filter_upwards [hnhds] with q hq
        simp [hq]
      have hs_cont : Continuous (fun q : SquareDisc ↦
          (⟨max 0 (min 1 (1 - normInf q.val)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ : I)) := by
        have hnorm_cont : Continuous (fun q : SquareDisc ↦ normInf q.val) :=
          (continuous_fst.comp continuous_subtype_val).abs.max
            (continuous_snd.comp continuous_subtype_val).abs
        exact (continuous_const.max (continuous_const.min
          (continuous_const.sub hnorm_cont))).subtype_mk _
      have hf0_at : ContinuousAt f0 p :=
        hGcont.continuousAt.comp (hs_cont.continuousAt.prodMk hrad_contAt)
      refine hf0_at.congr ?_
      filter_upwards [hnhds] with q hq
      simp only [f0, R, hq, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        have h1 : 0 ≤ 1 - normInf q.val := sub_nonneg.2 q.property
        have h2 : 1 - normInf q.val ≤ 1 := by linarith [hnorm_pos q.val hq]
        simp [min_eq_right h2, max_eq_right h1]
      · rfl
  -- Antipodal map composed with retraction has no fixed point on `SquareDisc`
  let F : SquareDisc → SquareDisc := fun p ↦
    ⟨(-(R p).1, -(R p).2), by
      have h := hR_norm p
      dsimp [normInf] at h
      simp [abs_neg, h]⟩
  have hF_cont : Continuous F :=
    ((continuous_fst.comp hR_cont).neg.prodMk (continuous_snd.comp hR_cont).neg).subtype_mk _
  obtain ⟨p, hp⟩ := squareDisc_fixedPointProperty.out F hF_cont
  have hRp_eq : (-(R p).1, -(R p).2) = p.val := congrArg Subtype.val hp
  have hp_norm : normInf p.val = 1 := by
    rw [← hRp_eq]
    have h := hR_norm p
    dsimp [normInf] at h ⊢
    simpa [abs_neg] using h
  have hRp_self : R p = p.val := hR_bdy p hp_norm
  rw [hRp_self] at hRp_eq
  have h1 : -p.val.1 = p.val.1 := congrArg Prod.fst hRp_eq
  have h2 : -p.val.2 = p.val.2 := congrArg Prod.snd hRp_eq
  have hx0 : p.val.1 = 0 := by linarith
  have hy0 : p.val.2 = 0 := by linarith
  simp [normInf, hx0, hy0] at hp_norm

/-- Local punctured-neighbourhood contractibility of `SquareBdy`-loops around a point `p`. -/
def HasNullHomotopicPuncturedLoops (X : Type*) [TopologicalSpace X] (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ (f : SquareBdy → X), Continuous f → (∀ u, f u ∈ V \ {p}) →
      ∃ H : I × SquareBdy → X, Continuous H ∧
        (∀ t u, H (t, u) ∈ U \ {p}) ∧ (∀ u, H (0, u) = f u) ∧ ∃ c, ∀ u, H (1, u) = c

/-- `HasNullHomotopicPuncturedLoops` is invariant under homeomorphisms. -/
theorem hasNullHomotopicPuncturedLoops_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {p : X}
    (h : HasNullHomotopicPuncturedLoops X p) : HasNullHomotopicPuncturedLoops Y (e p) := by
  intro U hU
  have hpre : e ⁻¹' U ∈ 𝓝 p := e.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, hVU, hloop⟩ := h (e ⁻¹' U) hpre
  refine ⟨e '' V, e.isOpenMap.image_mem_nhds hV, image_subset_iff.2 hVU, fun f hf hfm ↦ ?_⟩
  obtain ⟨H, hHcont, hHmem, hH0, c, hH1⟩ := hloop (e.symm ∘ f) (e.symm.continuous.comp hf)
    fun u ↦ by
      obtain ⟨⟨v, hvV, hvf⟩, hne⟩ := hfm u
      refine ⟨?_, fun heq ↦ hne ?_⟩
      · change e.symm (f u) ∈ V
        rw [← hvf, e.symm_apply_apply]; exact hvV
      · have hfeq : e.symm (f u) = p := heq
        have := congrArg e hfeq
        simpa using this
  refine ⟨e ∘ H, e.continuous.comp hHcont, fun t u ↦ ?_, fun u ↦ by simp [hH0 u], e c,
    fun u ↦ by simp [hH1 u]⟩
  obtain ⟨h1, h2⟩ := hHmem t u
  exact ⟨h1, fun heq ↦ h2 (e.injective heq)⟩

/-- Boundary points `(x, 0)` of `ℝ × Set.Ico 0 1` satisfy `HasNullHomotopicPuncturedLoops`. -/
theorem closedHalfPlane_boundary_loops (x : ℝ) :
    HasNullHomotopicPuncturedLoops (ℝ × Set.Ico (0 : ℝ) 1) (x, ⟨0, le_rfl, zero_lt_one⟩) := by
  intro U hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₁
  rw [nhds_subtype_eq_comap] at hU₂
  obtain ⟨W₂, hW₂, hW₂sub⟩ := Filter.mem_comap.1 hU₂
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW₂
  let ε := min (min ε₁ ε₂) (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hε1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  let V : Set (ℝ × Set.Ico (0 : ℝ) 1) :=
    Ioo (x - ε) (x + ε) ×ˢ {t : Set.Ico (0 : ℝ) 1 | (t : ℝ) < ε}
  have hVo : IsOpen V :=
    isOpen_Ioo.prod (isOpen_Iio.preimage continuous_subtype_val)
  have hVmem : (x, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) ∈ V :=
    ⟨⟨by linarith, by linarith⟩, hε⟩
  have hVU : V ⊆ U := by
    rintro ⟨a, t⟩ ⟨⟨ha1, ha2⟩, ht⟩
    have htlt : (t : ℝ) < ε := ht
    refine hUsub ⟨hball₁ ?_, hW₂sub (hball₂ ?_)⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [t.property.1]
  refine ⟨V, hVo.mem_nhds hVmem, hVU, fun f hf hfm ↦ ?_⟩
  let c : ℝ × Set.Ico (0 : ℝ) 1 := (x, ⟨ε / 2, by linarith, by linarith⟩)
  let H : I × SquareBdy → ℝ × Set.Ico (0 : ℝ) 1 := fun p ↦
    ((1 - (p.1 : ℝ)) * (f p.2).1 + (p.1 : ℝ) * x,
     ⟨(1 - (p.1 : ℝ)) * ((f p.2).2 : ℝ) + (p.1 : ℝ) * (ε / 2), by
        nlinarith [p.1.property.1, p.1.property.2, (f p.2).2.property.1, hε],
      by
        have ht : ((f p.2).2 : ℝ) < ε := (hfm p.2).1.2
        nlinarith [p.1.property.1, p.1.property.2, hεhalf]⟩)
  have hHcont : Continuous H := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (hf.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp (hf.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  refine ⟨H, hHcont, fun t u ↦ ⟨hVU ?_, ?_⟩, fun u ↦ ?_, c, fun u ↦ ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 := (hfm u).1.1.1; dsimp [H]
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · nlinarith [h1, hε, ht0', ht1]
    · have h2 := (hfm u).1.1.2; dsimp [H]
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · nlinarith [h2, hε, ht0', ht1]
    · have ht : ((f u).2 : ℝ) < ε := (hfm u).1.2
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      change (1 - (t : ℝ)) * ((f u).2 : ℝ) + (t : ℝ) * (ε / 2) < ε
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · nlinarith [ht, hε, ht0', ht1]
  · intro heq
    by_cases ht0 : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht0
      have : H (0, u) = f u := by ext <;> simp [H]
      exact (hfm u).2 (by simpa [ht', this] using heq)
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      have h2 := congrArg (fun q : ℝ × Set.Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) heq
      dsimp [H] at h2
      nlinarith [t.property.2, (f u).2.property.1]
  · ext <;> simp [H]
  · ext <;> simp [H, c]

/-- Interior points `(x, y)` with `0 < y < 1` of `ℝ × Set.Ico 0 1` fail
`HasNullHomotopicPuncturedLoops`. -/
theorem closedHalfPlane_interior_not_loops (x : ℝ) (y : Set.Ico (0 : ℝ) 1)
    (hy : 0 < (y : ℝ)) :
    ¬HasNullHomotopicPuncturedLoops (ℝ × Set.Ico (0 : ℝ) 1) (x, y) := by
  intro hloops
  let U : Set (ℝ × Set.Ico (0 : ℝ) 1) := univ ×ˢ {t : Set.Ico (0 : ℝ) 1 | 0 < (t : ℝ)}
  have hUo : IsOpen U := isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)
  obtain ⟨V, hV, hVU, hnull⟩ := hloops U (hUo.mem_nhds ⟨trivial, hy⟩)
  obtain ⟨U₁, hU₁, U₂, hU₂, hVsub⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₁
  rw [nhds_subtype_eq_comap] at hU₂
  obtain ⟨W₂, hW₂, hW₂sub⟩ := Filter.mem_comap.1 hU₂
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW₂
  let m := min (min ε₁ ε₂) (min (y : ℝ) (1 - (y : ℝ)))
  let δ := m / 2
  have hm : 0 < m := lt_min (lt_min hε₁ hε₂) (lt_min hy (sub_pos.2 y.property.2))
  have hδ : 0 < δ := half_pos hm
  have hδ1 : δ < ε₁ := by
    have : m ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [δ]; linarith
  have hδ2 : δ < ε₂ := by
    have : m ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [δ]; linarith
  have hδy : δ < (y : ℝ) := by
    have : m ≤ (y : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [δ]; linarith
  have hδ1y : δ < 1 - (y : ℝ) := by
    have : m ≤ 1 - (y : ℝ) := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp [δ]; linarith
  let f : SquareBdy → ℝ × Set.Ico (0 : ℝ) 1 := fun u ↦
    (x + δ * u.val.1, ⟨(y : ℝ) + δ * u.val.2, by
      have hu2 : |u.val.2| ≤ 1 := le_trans (le_max_right _ _) u.property.le
      have := abs_le.1 hu2
      constructor <;> nlinarith⟩)
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_const.mul
      (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_const.add (continuous_const.mul
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  have hf_mem : ∀ u : SquareBdy, f u ∈ V \ {(x, y)} := fun u ↦ by
    have hu1 : |u.val.1| ≤ 1 := le_trans (le_max_left _ _) u.property.le
    have hu2 : |u.val.2| ≤ 1 := le_trans (le_max_right _ _) u.property.le
    refine ⟨hVsub ⟨hball₁ ?_, hW₂sub (hball₂ ?_)⟩, fun heq ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith
    · have h1 : δ * u.val.1 = 0 := by
        have := congrArg Prod.fst heq; dsimp [f] at this; linarith
      have h2 : δ * u.val.2 = 0 := by
        have := congrArg (fun q : ℝ × Set.Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) heq
        dsimp [f] at this; linarith
      have hu10 : u.val.1 = 0 := (mul_eq_zero.1 h1).resolve_left hδ.ne'
      have hu20 : u.val.2 = 0 := (mul_eq_zero.1 h2).resolve_left hδ.ne'
      have := u.property
      simp [hu10, hu20] at this
  obtain ⟨H, hHcont, hHmem, hH0, c, hH1⟩ := hnull f hf_cont hf_mem
  apply squareBdy_not_nullhomotopic_in_puncturedPlane
  let H' : I × SquareBdy → ℝ × ℝ := fun p ↦
    (((H p).1 - x) / δ, (((H p).2 : ℝ) - (y : ℝ)) / δ)
  have hH'cont : Continuous H' :=
    (((continuous_fst.comp hHcont).sub continuous_const).div_const δ).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp hHcont)).sub
        continuous_const).div_const δ)
  refine ⟨H', hH'cont, fun t u heq ↦ ?_, fun u ↦ ?_, (((c.1 - x) / δ), ((c.2 : ℝ) - (y : ℝ)) / δ),
    fun u ↦ by simp [H', hH1 u]⟩
  · have h1 : (H (t, u)).1 = x := by
      have := congrArg Prod.fst heq; dsimp [H'] at this
      have := (div_eq_zero_iff.1 this).resolve_right hδ.ne'; linarith
    have h2 : ((H (t, u)).2 : ℝ) = (y : ℝ) := by
      have := congrArg Prod.snd heq; dsimp [H'] at this
      have := (div_eq_zero_iff.1 this).resolve_right hδ.ne'; linarith
    exact (hHmem t u).2 (Prod.ext h1 (Subtype.ext h2))
  · dsimp [H']
    rw [hH0 u]
    dsimp [f]
    ext <;> field_simp [hδ.ne'] <;> ring


/-- `HasNullHomotopicPuncturedLoops` is local: it transfers in both directions along an open
embedding. -/
theorem hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {φ : Y → X} (hφ : IsOpenEmbedding φ) (p : Y) :
    HasNullHomotopicPuncturedLoops Y p ↔ HasNullHomotopicPuncturedLoops X (φ p) := by
  let e : Y ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
  have he : ∀ y, (e y : X) = φ y := fun y ↦ rfl
  have hlift : ∀ x (hx : x ∈ range φ), φ (e.symm ⟨x, hx⟩) = x := fun x hx ↦ by
    rw [← he, e.apply_symm_apply]
  constructor
  · intro h U hU
    obtain ⟨V, hV, hVU, hloop⟩ := h (φ ⁻¹' U) (hφ.continuous.continuousAt.preimage_mem_nhds hU)
    refine ⟨φ '' V, hφ.isOpenMap.image_mem_nhds hV, image_subset_iff.2 hVU,
      fun f hf hfm ↦ ?_⟩
    have hfr : ∀ u, f u ∈ range φ := fun u ↦ by
      obtain ⟨y, -, hy⟩ := (hfm u).1; exact ⟨y, hy⟩
    let f' : SquareBdy → Y := fun u ↦ e.symm ⟨f u, hfr u⟩
    have hf' : Continuous f' := e.symm.continuous.comp (hf.subtype_mk _)
    have hφf' : ∀ u, φ (f' u) = f u := fun u ↦ hlift _ _
    obtain ⟨H, hHc, hHm, hH0, c, hH1⟩ := hloop f' hf' fun u ↦ by
      obtain ⟨⟨y, hyV, hy⟩, hne⟩ := hfm u
      have : f' u = y := hφ.injective (by rw [hφf', hy])
      refine ⟨this ▸ hyV, fun hp ↦ hne ?_⟩
      rw [← hφf', show f' u = p from hp]; rfl
    refine ⟨φ ∘ H, hφ.continuous.comp hHc, fun t u ↦ ⟨(hHm t u).1, fun hp ↦ (hHm t u).2 ?_⟩,
      fun u ↦ by simp [hH0, hφf'], φ c, fun u ↦ by simp [hH1]⟩
    exact hφ.injective hp
  · intro h U hU
    obtain ⟨V, hV, hVU, hloop⟩ := h (φ '' U) (hφ.isOpenMap.image_mem_nhds hU)
    refine ⟨φ ⁻¹' V, hφ.continuous.continuousAt.preimage_mem_nhds hV, fun y hy ↦ ?_,
      fun f hf hfm ↦ ?_⟩
    · obtain ⟨u, hu, huy⟩ := hVU hy
      exact hφ.injective huy ▸ hu
    obtain ⟨H, hHc, hHm, hH0, c, hH1⟩ := hloop (φ ∘ f) (hφ.continuous.comp hf) fun u ↦
      ⟨(hfm u).1, fun hp ↦ (hfm u).2 (hφ.injective hp)⟩
    have hHr : ∀ x, H x ∈ range φ := fun x ↦ by
      obtain ⟨y, -, hy⟩ := (hHm x.1 x.2).1; exact ⟨y, hy⟩
    let H' : I × SquareBdy → Y := fun x ↦ e.symm ⟨H x, hHr x⟩
    have hH' : Continuous H' := e.symm.continuous.comp (hHc.subtype_mk _)
    have hφH' : ∀ x, φ (H' x) = H x := fun x ↦ hlift _ _
    let u₀ : SquareBdy := ⟨(1, 0), by norm_num⟩
    refine ⟨H', hH', fun t u ↦ ⟨?_, fun hp ↦ ?_⟩, fun u ↦ hφ.injective ?_, H' (1, u₀),
      fun u ↦ hφ.injective ?_⟩
    · obtain ⟨y, hyU, hy⟩ := (hHm t u).1
      have : H' (t, u) = y := hφ.injective (by rw [hφH', hy])
      exact this ▸ hyU
    · exact (hHm t u).2 (by rw [← hφH', show H' (t, u) = p from hp]; rfl)
    · rw [hφH', hH0]; rfl
    · rw [hφH', hφH', hH1, hH1]

end TopologyByExample.OpenProblems.Solutions.TbeOp4583
