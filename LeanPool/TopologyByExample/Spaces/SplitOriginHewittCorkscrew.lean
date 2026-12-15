/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinNiemytzki
public import LeanPool.TopologyByExample.Theorems.OpenPartMetacompact

/-!
# Split-origin Hewitt condensed Bernstein–Niemytzki corkscrew

We construct a Hausdorff, non-Urysohn, strongly connected, locally path connected (hence arc
connected and locally arc connected), countably metacompact space
`TopologyByExample.SplitOriginHewittCorkscrew.Space`.

Starting from `HewittCondensedBernsteinNiemytzki.Space`, delete the single interior point
`basePt = (0, 0, (0, 2))` in level `0` of copy `0`, and adjoin two new points `posOrigin` and
`negOrigin`. A subset `U` is open if its trace on the punctured space is open, `posOrigin ∈ U`
implies the open first-quadrant box `(0, ε) × (2, 2 + ε)` (in level `0` of copy `0`) lies in `U`
for some `0 < ε ≤ 1 / 2`, and `negOrigin ∈ U` implies the open fourth-quadrant box
`(0, ε) × (2 - ε, 2)` lies in `U` for some `0 < ε ≤ 1 / 2`.

* Disjoint open neighbourhoods of `posOrigin` and `negOrigin` are grown in the base condensed
  corkscrew from the two disjoint open quadrant boxes using `grow`, giving `T2Space`.
* Any open neighbourhoods of `posOrigin` and `negOrigin` contain quadrant boxes sharing the open
  horizontal segment `(0, min ε η) × {2}` in their closures, so `Space` is not Urysohn.
* The punctured space embeds as an open dense strongly connected subspace, so `Space` is strongly
  connected; since its complement `{posOrigin, negOrigin}` is finite, `Space` is countably
  metacompact by `countablyMetacompactSpace_of_open_of_countablyCompact_compl`.
* Radial segments inside the quadrant boxes join `posOrigin` and `negOrigin` to nearby points,
  making path components of open sets open and yielding `LocallyPathConnectedSpace`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.SplitOriginHewittCorkscrew

open DoubleJones
open BernsteinNiemytzkiCorkscrew (gluing)
open HewittCondensedBernsteinNiemytzki

/-- The base Hewitt condensed Bernstein–Niemytzki corkscrew with `basePt` removed. -/
abbrev Punctured := {x : HewittCondensedBernsteinNiemytzki.Space // x ≠ ⟨basePt⟩}

/-- The closed chart embedding of the Niemytzki plane as level `0` of copy `0`. -/
def chartBase (p : Niemytzki) : HewittCondensedBernsteinNiemytzki.Space :=
  copy pairs 0 (gluing.chart 0 p)

private theorem continuous_chartBase : Continuous chartBase :=
  (closedEmbedding_chart 0 0).continuous

private theorem chartBase_basePt :
    chartBase (Niemytzki.ofPlane (0, 2)) =
      (⟨basePt⟩ : HewittCondensedBernsteinNiemytzki.Space) := by
  apply Condensed.ext
  change (⟨0, gluing.slot 0 (Niemytzki.ofPlane (0, 2)), Niemytzki.ofPlane (0, 2)⟩ : Point) = basePt
  rw [slot_of_pos_snd 0 (by rw [Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num)]; norm_num)]
  rfl

private theorem chartBase_ne_basePt {p : Niemytzki} (hp : p.toPlane.1 ≠ 0) :
    chartBase p ≠ ⟨basePt⟩ := by
  intro h
  have hcoord : p = Niemytzki.ofPlane (0, 2) :=
    congrArg (fun x : HewittCondensedBernsteinNiemytzki.Space ↦ x.toPoint.coord) h
  rw [hcoord, Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num)] at hp
  exact hp rfl

/-- The open first-quadrant box `(0, ε) × (2, 2 + ε)` in the Niemytzki plane. -/
def quadPosNiem (ε : ℝ) : Set Niemytzki :=
  {p | 0 < p.toPlane.1 ∧ p.toPlane.1 < ε ∧ 2 < p.toPlane.2 ∧ p.toPlane.2 < 2 + ε}

/-- The open fourth-quadrant box `(0, ε) × (2 - ε, 2)` in the Niemytzki plane. -/
def quadNegNiem (ε : ℝ) : Set Niemytzki :=
  {p | 0 < p.toPlane.1 ∧ p.toPlane.1 < ε ∧ 2 - ε < p.toPlane.2 ∧ p.toPlane.2 < 2}

/-- The first-quadrant box transferred to `Punctured`. -/
def quadPos (ε : ℝ) : Set Punctured :=
  {z | z.val ∈ chartBase '' quadPosNiem ε}

/-- The fourth-quadrant box transferred to `Punctured`. -/
def quadNeg (ε : ℝ) : Set Punctured :=
  {z | z.val ∈ chartBase '' quadNegNiem ε}

private theorem quadPos_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : quadPos ε₁ ⊆ quadPos ε₂ := by
  rintro z ⟨p, ⟨h1, h2, h3, h4⟩, hpz⟩
  exact ⟨p, ⟨h1, h2.trans_le h, h3, h4.trans_le (by linarith)⟩, hpz⟩

private theorem quadNeg_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : quadNeg ε₁ ⊆ quadNeg ε₂ := by
  rintro z ⟨p, ⟨h1, h2, h3, h4⟩, hpz⟩
  exact ⟨p, ⟨h1, h2.trans_le h, by linarith, h4⟩, hpz⟩

/-- Carrier of the split-origin Hewitt condensed corkscrew: `Punctured` together with two
replacement origins `posOrigin` and `negOrigin`. -/
inductive Space
  | old (x : Punctured)
  | posOrigin
  | negOrigin

instance : TopologicalSpace Space where
  IsOpen U :=
    IsOpen (Space.old ⁻¹' U) ∧
    (Space.posOrigin ∈ U → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ quadPos ε ⊆ Space.old ⁻¹' U) ∧
    (Space.negOrigin ∈ U → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ quadNeg ε ⊆ Space.old ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ,
    fun _ ↦ ⟨1 / 2, by norm_num, le_rfl, subset_univ _⟩,
    fun _ ↦ ⟨1 / 2, by norm_num, le_rfl, subset_univ _⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, ?_, ?_⟩
    · rintro ⟨hu, hv⟩
      obtain ⟨ε₁, hε₁, hle₁, hs₁⟩ := hU.2.1 hu
      obtain ⟨ε₂, hε₂, hle₂, hs₂⟩ := hV.2.1 hv
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hle₁, ?_⟩
      exact subset_inter ((quadPos_mono (min_le_left _ _)).trans hs₁)
        ((quadPos_mono (min_le_right _ _)).trans hs₂)
    · rintro ⟨hu, hv⟩
      obtain ⟨ε₁, hε₁, hle₁, hs₁⟩ := hU.2.2 hu
      obtain ⟨ε₂, hε₂, hle₂, hs₂⟩ := hV.2.2 hv
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hle₁, ?_⟩
      exact subset_inter ((quadNeg_mono (min_le_left _ _)).trans hs₁)
        ((quadNeg_mono (min_le_right _ _)).trans hs₂)
  isOpen_sUnion S hS := by
    refine ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (hS U hU).1, ?_, ?_⟩
    · rintro ⟨U, hU, hpos⟩
      obtain ⟨ε, hε, hle, hsub⟩ := (hS U hU).2.1 hpos
      exact ⟨ε, hε, hle, hsub.trans (preimage_mono (subset_sUnion_of_mem hU))⟩
    · rintro ⟨U, hU, hneg⟩
      obtain ⟨ε, hε, hle, hsub⟩ := (hS U hU).2.2 hneg
      exact ⟨ε, hε, hle, hsub.trans (preimage_mono (subset_sUnion_of_mem hU))⟩

instance : Nonempty Space := ⟨Space.posOrigin⟩

instance : Nontrivial Space := ⟨⟨Space.posOrigin, Space.negOrigin, by intro h; cases h⟩⟩

/-- Characterisation of open sets in `Space`. -/
theorem isOpen_iff {U : Set Space} :
    IsOpen U ↔
      IsOpen (Space.old ⁻¹' U) ∧
      (Space.posOrigin ∈ U → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ quadPos ε ⊆ Space.old ⁻¹' U) ∧
      (Space.negOrigin ∈ U → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ quadNeg ε ⊆ Space.old ⁻¹' U) :=
  Iff.rfl

/-- The punctured condensed corkscrew embeds as an open subspace of `Space`. -/
theorem isOpenEmbedding_old : IsOpenEmbedding Space.old := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_def.mpr fun _ hU ↦ (isOpen_iff.mp hU).1
  · intro x y h
    cases h
    rfl
  · intro V hV
    refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
    · convert hV
      ext x
      simp
    · rintro ⟨x, -, hx⟩
      cases hx
    · rintro ⟨x, -, hx⟩
      cases hx

/-! ### Hausdorffness and failure of Urysohn -/

private theorem exists_disjoint_open_quadrants :
    ∃ V₁ V₂ : Set HewittCondensedBernsteinNiemytzki.Space,
      IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧
      chartBase '' quadPosNiem (1 / 2) ⊆ V₁ ∧
      chartBase '' quadNegNiem (1 / 2) ⊆ V₂ := by
  classical
  let E_niem : Set Niemytzki :=
    {p | 0 ≤ p.toPlane.1 ∧ p.toPlane.1 ≤ 1 / 2 ∧ 3 / 2 ≤ p.toPlane.2 ∧ p.toPlane.2 ≤ 5 / 2}
  have hE_cl_niem : IsClosed E_niem :=
    (isClosed_le continuous_const (continuous_fst.comp Niemytzki.continuous_toPlane)).inter
      ((isClosed_le (continuous_fst.comp Niemytzki.continuous_toPlane) continuous_const).inter
        ((isClosed_le continuous_const (continuous_snd.comp Niemytzki.continuous_toPlane)).inter
          (isClosed_le (continuous_snd.comp Niemytzki.continuous_toPlane) continuous_const)))
  let E : Set BernsteinNiemytzkiCorkscrew.Space := gluing.chart 0 '' E_niem
  have hE_cl : IsClosed E := (gluing.closedEmbedding_chart 0).isClosedMap _ hE_cl_niem
  have htip_notE (b : Bool) : tip b ∉ E := by
    rintro ⟨p, -, hp⟩
    cases b <;> cases hp
  obtain ⟨L, R, hL, hR, hLtip, hRtip, hLR⟩ :=
    t2_separation (show tip false ≠ tip true by intro h; cases h)
  let tail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space := (if b then R else L) \ E
  have htail_open (b : Bool) : IsOpen (tail b) := by
    cases b <;> simp [tail, hL.sdiff hE_cl, hR.sdiff hE_cl]
  have htail_tip (b c : Bool) : tip c ∈ tail b ↔ c = b := by
    cases b <;> cases c
    · simp [tail, hLtip, htip_notE false]
    · exact ⟨fun h ↦ (disjoint_left.mp hLR h.1 hRtip).elim, by simp⟩
    · exact ⟨fun h ↦ (disjoint_left.mp hLR hLtip h.1).elim, by simp⟩
    · simp [tail, hRtip, htip_notE true]
  have htail_unique {b c : Bool} {t : BernsteinNiemytzkiCorkscrew.Space}
      (hb : t ∈ tail b) (hc : t ∈ tail c) : b = c := by
    cases b <;> cases c
    · rfl
    · exact (disjoint_left.mp hLR hb.1 hc.1).elim
    · exact (disjoint_left.mp hLR hc.1 hb.1).elim
    · rfl
  have hpos_open_niem : IsOpen (quadPosNiem (1 / 2)) :=
    (isOpen_lt continuous_const (continuous_fst.comp Niemytzki.continuous_toPlane)).inter
      ((isOpen_lt (continuous_fst.comp Niemytzki.continuous_toPlane) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_snd.comp Niemytzki.continuous_toPlane)).inter
          (isOpen_lt (continuous_snd.comp Niemytzki.continuous_toPlane) continuous_const)))
  have hneg_open_niem : IsOpen (quadNegNiem (1 / 2)) :=
    (isOpen_lt continuous_const (continuous_fst.comp Niemytzki.continuous_toPlane)).inter
      ((isOpen_lt (continuous_fst.comp Niemytzki.continuous_toPlane) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_snd.comp Niemytzki.continuous_toPlane)).inter
          (isOpen_lt (continuous_snd.comp Niemytzki.continuous_toPlane) continuous_const)))
  have hpos_disjH : Disjoint (quadPosNiem (1 / 2)) gluing.H := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have h2 : 2 < p.toPlane.2 := hp.2.2.1
    rw [← hpx, Niemytzki.toPlane_axisPt] at h2
    linarith
  have hpos_disjK : Disjoint (quadPosNiem (1 / 2)) gluing.K := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have h2 : 2 < p.toPlane.2 := hp.2.2.1
    rw [← hpx, Niemytzki.toPlane_axisPt] at h2
    linarith
  have hneg_disjH : Disjoint (quadNegNiem (1 / 2)) gluing.H := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have h2 : 2 - 1 / 2 < p.toPlane.2 := hp.2.2.1
    rw [← hpx, Niemytzki.toPlane_axisPt] at h2
    linarith
  have hneg_disjK : Disjoint (quadNegNiem (1 / 2)) gluing.K := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have h2 : 2 - 1 / 2 < p.toPlane.2 := hp.2.2.1
    rw [← hpx, Niemytzki.toPlane_axisPt] at h2
    linarith
  let S₁ (i : ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
    if i = 0 then gluing.chart 0 '' quadPosNiem (1 / 2) else ∅
  let S₂ (i : ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
    if i = 0 then gluing.chart 0 '' quadNegNiem (1 / 2) else ∅
  have hS₁_sub_E (i : ℝ) : S₁ i ⊆ E := by
    dsimp [S₁]
    split
    · rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨p, ⟨h1.le, h2.le, by linarith, by linarith⟩, rfl⟩
    · exact empty_subset _
  have hS₂_sub_E (i : ℝ) : S₂ i ⊆ E := by
    dsimp [S₂]
    split
    · rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨p, ⟨h1.le, h2.le, by linarith, by linarith⟩, rfl⟩
    · exact empty_subset _
  have hS₁_open (i : ℝ) : IsOpen (S₁ i) := by
    dsimp [S₁]
    split
    · exact gluing.isOpen_chart_image hpos_open_niem hpos_disjH hpos_disjK 0
    · exact isOpen_empty
  have hS₂_open (i : ℝ) : IsOpen (S₂ i) := by
    dsimp [S₂]
    split
    · exact gluing.isOpen_chart_image hneg_open_niem hneg_disjH hneg_disjK 0
    · exact isOpen_empty
  have hS₁_notip (i : ℝ) (b : Bool) : tip b ∉ S₁ i :=
    fun h ↦ htip_notE b (hS₁_sub_E i h)
  have hS₂_notip (i : ℝ) (b : Bool) : tip b ∉ S₂ i :=
    fun h ↦ htip_notE b (hS₂_sub_E i h)
  let V₁ := grow pairs S₁ (fun _ ↦ tail)
  let V₂ := grow pairs S₂ (fun _ ↦ tail)
  refine ⟨V₁, V₂,
    isOpen_grow hS₁_notip (fun _ ↦ htail_tip) hS₁_open (fun _ ↦ htail_open),
    isOpen_grow hS₂_notip (fun _ ↦ htail_tip) hS₂_open (fun _ ↦ htail_open), ?_, ?_, ?_⟩
  · refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    change Reached pairs S₁ (fun _ ↦ tail) z at hz₁
    induction hz₁ with
    | seed z hs₁ =>
      cases (show Reached pairs S₂ (fun _ ↦ tail) z from hz₂) with
      | seed _ hs₂ =>
        have hi : z.toPoint.index = 0 := by
          by_contra hne
          simp [S₁, hne] at hs₁
        simp only [S₁, S₂, hi, ↓reduceIte] at hs₁ hs₂
        obtain ⟨p₁, hp₁, hpeq₁⟩ := hs₁
        obtain ⟨p₂, hp₂, hpeq₂⟩ := hs₂
        have hpeq : p₁ = p₂ :=
          (DoubleJones.Space.point.inj (hpeq₁.trans hpeq₂.symm)).2
        subst hpeq
        linarith [hp₁.2.2.1, hp₂.2.2.2]
      | child _ b _ ht => exact ht.2 (hS₁_sub_E _ hs₁)
    | child z b _ ht ih =>
      cases (show Reached pairs S₂ (fun _ ↦ tail) z from hz₂) with
      | seed _ hs₂ => exact ht.2 (hS₂_sub_E _ hs₂)
      | child _ c hc ht' =>
        obtain rfl := htail_unique ht ht'
        exact ih hc
  · rintro _ ⟨p, hp, rfl⟩
    refine Reached.seed _ ?_
    change ordinary (chartBase p).toPoint ∈ S₁ 0
    simp only [S₁, ↓reduceIte]
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine Reached.seed _ ?_
    change ordinary (chartBase p).toPoint ∈ S₂ 0
    simp only [S₂, ↓reduceIte]
    exact ⟨p, hp, rfl⟩

/-- `Space` is Hausdorff. -/
theorem t2Space : T2Space Space := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hsep_origin_old (b : Bool) (z : Punctured) :
      ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧
        (if b then Space.posOrigin else Space.negOrigin) ∈ U ∧
        Space.old z ∈ V ∧ Disjoint U V := by
    obtain ⟨U₀, V₀, hU₀, hV₀, hbaseU₀, hzV₀, hdisj⟩ := t2_separation z.property.symm
    have hnhds : Niemytzki.ofPlane ⁻¹' (chartBase ⁻¹' U₀) ∈ 𝓝 ((0 : ℝ), (2 : ℝ)) :=
      (Niemytzki.continuousAt_ofPlane (by norm_num)).preimage_mem_nhds
        ((hU₀.preimage continuous_chartBase).mem_nhds
          (by simpa [chartBase_basePt] using hbaseU₀))
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let ε : ℝ := min (ε₀ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
    have hε_le : ε ≤ 1 / 2 := min_le_right _ _
    have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    let U : Set Space :=
      insert (if b then Space.posOrigin else Space.negOrigin)
        (Space.old '' (Subtype.val ⁻¹' U₀))
    let V : Set Space := Space.old '' (Subtype.val ⁻¹' V₀)
    have hU_open : IsOpen U := by
      refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
      · have heq : Space.old ⁻¹' U = Subtype.val ⁻¹' U₀ := by
          ext w
          cases b <;> simp [U]
        rw [heq]
        exact hU₀.preimage continuous_subtype_val
      · intro hpos
        cases b
        · simp [U] at hpos
        · refine ⟨ε, hε_pos, hε_le, ?_⟩
          rintro w ⟨p, ⟨h1, h2, h3, h4⟩, hpw⟩
          have hd : dist p.toPlane (0, 2) < ε₀ := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos h1,
              abs_of_pos (by linarith)]
            exact ⟨h2.trans hε_lt, by linarith⟩
          have hpU₀ : chartBase p ∈ U₀ := by
            simpa [Niemytzki.ofPlane_toPlane] using hball hd
          have hmem : w.val ∈ U₀ := hpw ▸ hpU₀
          exact Or.inr ⟨w, hmem, rfl⟩
      · intro hneg
        cases b
        · refine ⟨ε, hε_pos, hε_le, ?_⟩
          rintro w ⟨p, ⟨h1, h2, h3, h4⟩, hpw⟩
          have hd : dist p.toPlane (0, 2) < ε₀ := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos h1,
              abs_of_neg (by linarith)]
            exact ⟨h2.trans hε_lt, by linarith⟩
          have hpU₀ : chartBase p ∈ U₀ := by
            simpa [Niemytzki.ofPlane_toPlane] using hball hd
          have hmem : w.val ∈ U₀ := hpw ▸ hpU₀
          exact Or.inr ⟨w, hmem, rfl⟩
        · simp [U] at hneg
    have hV_open : IsOpen V :=
      isOpenEmbedding_old.isOpenMap _ (hV₀.preimage continuous_subtype_val)
    refine ⟨U, V, hU_open, hV_open, mem_insert _ _, ⟨z, hzV₀, rfl⟩, ?_⟩
    refine disjoint_left.mpr fun w hwU hwV ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hwV
    rcases hwU with h | ⟨u, hu, huw⟩
    · cases b <;> cases h
    · cases huw
      exact disjoint_left.mp hdisj hu hv
  cases x with
  | old x =>
    cases y with
    | old y =>
      have hne : x ≠ y := fun h ↦ hxy (congrArg Space.old h)
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
      refine ⟨Space.old '' U, Space.old '' V,
        isOpenEmbedding_old.isOpenMap _ hU, isOpenEmbedding_old.isOpenMap _ hV,
        ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩,
        disjoint_image_of_injective isOpenEmbedding_old.injective hd⟩
    | posOrigin =>
      obtain ⟨U, V, hU, hV, hposU, hxV, hd⟩ := hsep_origin_old true x
      exact ⟨V, U, hV, hU, hxV, hposU, hd.symm⟩
    | negOrigin =>
      obtain ⟨U, V, hU, hV, hnegU, hxV, hd⟩ := hsep_origin_old false x
      exact ⟨V, U, hV, hU, hxV, hnegU, hd.symm⟩
  | posOrigin =>
    cases y with
    | old y => exact hsep_origin_old true y
    | posOrigin => exact (hxy rfl).elim
    | negOrigin =>
      obtain ⟨V₁, V₂, hV₁, hV₂, hd, hQ₁, hQ₂⟩ := exists_disjoint_open_quadrants
      let U₁ : Set Space := insert Space.posOrigin (Space.old '' (Subtype.val ⁻¹' V₁))
      let U₂ : Set Space := insert Space.negOrigin (Space.old '' (Subtype.val ⁻¹' V₂))
      have hU₁ : IsOpen U₁ := by
        refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
        · have heq : Space.old ⁻¹' U₁ = Subtype.val ⁻¹' V₁ := by ext w; simp [U₁]
          rw [heq]
          exact hV₁.preimage continuous_subtype_val
        · intro _
          exact ⟨1 / 2, by norm_num, le_rfl, fun w hw ↦ Or.inr ⟨w, hQ₁ hw, rfl⟩⟩
        · intro h
          simp [U₁] at h
      have hU₂ : IsOpen U₂ := by
        refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
        · have heq : Space.old ⁻¹' U₂ = Subtype.val ⁻¹' V₂ := by ext w; simp [U₂]
          rw [heq]
          exact hV₂.preimage continuous_subtype_val
        · intro h
          simp [U₂] at h
        · intro _
          exact ⟨1 / 2, by norm_num, le_rfl, fun w hw ↦ Or.inr ⟨w, hQ₂ hw, rfl⟩⟩
      refine ⟨U₁, U₂, hU₁, hU₂, mem_insert _ _, mem_insert _ _, ?_⟩
      refine disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      rcases hw₁ with rfl | ⟨u, hu, rfl⟩
      · rcases hw₂ with h | ⟨v, -, hv⟩
        · cases h
        · cases hv
      · rcases hw₂ with h | ⟨v, hv, huv⟩
        · cases h
        · cases huv
          exact disjoint_left.mp hd hu hv
  | negOrigin =>
    cases y with
    | old y => exact hsep_origin_old false y
    | posOrigin =>
      obtain ⟨V₁, V₂, hV₁, hV₂, hd, hQ₁, hQ₂⟩ := exists_disjoint_open_quadrants
      let U₁ : Set Space := insert Space.posOrigin (Space.old '' (Subtype.val ⁻¹' V₁))
      let U₂ : Set Space := insert Space.negOrigin (Space.old '' (Subtype.val ⁻¹' V₂))
      have hU₁ : IsOpen U₁ := by
        refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
        · have heq : Space.old ⁻¹' U₁ = Subtype.val ⁻¹' V₁ := by ext w; simp [U₁]
          rw [heq]
          exact hV₁.preimage continuous_subtype_val
        · intro _
          exact ⟨1 / 2, by norm_num, le_rfl, fun w hw ↦ Or.inr ⟨w, hQ₁ hw, rfl⟩⟩
        · intro h
          simp [U₁] at h
      have hU₂ : IsOpen U₂ := by
        refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
        · have heq : Space.old ⁻¹' U₂ = Subtype.val ⁻¹' V₂ := by ext w; simp [U₂]
          rw [heq]
          exact hV₂.preimage continuous_subtype_val
        · intro h
          simp [U₂] at h
        · intro _
          exact ⟨1 / 2, by norm_num, le_rfl, fun w hw ↦ Or.inr ⟨w, hQ₂ hw, rfl⟩⟩
      refine ⟨U₂, U₁, hU₂, hU₁, mem_insert _ _, mem_insert _ _, ?_⟩
      refine disjoint_left.mpr fun w hw₂ hw₁ ↦ ?_
      rcases hw₁ with rfl | ⟨u, hu, rfl⟩
      · rcases hw₂ with h | ⟨v, -, hv⟩
        · cases h
        · cases hv
      · rcases hw₂ with h | ⟨v, hv, huv⟩
        · cases h
        · cases huv
          exact disjoint_left.mp hd hu hv
    | negOrigin => exact (hxy rfl).elim

/-- `Space` is not Urysohn: every pair of open neighbourhoods of `posOrigin` and `negOrigin`
have closures meeting along the horizontal segment `(0, min ε η) × {2}` in level `0` of copy
`0`. -/
theorem not_urysohnSpace : ¬T25Space Space := by
  intro h25
  have hdisj := disjoint_lift'_closure_nhds.mpr (show Space.posOrigin ≠ Space.negOrigin by
    intro h; cases h)
  rw [Filter.disjoint_iff] at hdisj
  obtain ⟨A, hA, B, hB, hAB⟩ := hdisj
  obtain ⟨U, hU, hUcl⟩ := (Filter.mem_lift'_sets (monotone_closure Space)).mp hA
  obtain ⟨V, hV, hVcl⟩ := (Filter.mem_lift'_sets (monotone_closure Space)).mp hB
  obtain ⟨U₀, hU₀U, hU₀o, hposU₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀, hV₀V, hV₀o, hnegV₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨ε, hε, hleε, hQpos⟩ := (isOpen_iff.mp hU₀o).2.1 hposU₀
  obtain ⟨η, hη, -, hQneg⟩ := (isOpen_iff.mp hV₀o).2.2 hnegV₀
  let m : ℝ := min ε η
  have hm : 0 < m := lt_min hε hη
  have hme : m ≤ ε := min_le_left _ _
  have hmn : m ≤ η := min_le_right _ _
  have hm_half : m ≤ 1 / 2 := hme.trans hleε
  let x₀ : ℝ := m / 2
  have hx₀_pos : 0 < x₀ := half_pos hm
  have hx₀_lt_m : x₀ < m := half_lt_self hm
  have hz_ne : chartBase (Niemytzki.ofPlane (x₀, 2)) ≠ ⟨basePt⟩ :=
    chartBase_ne_basePt (by
      rw [Niemytzki.toPlane_ofPlane (q := (x₀, 2)) (by norm_num)]
      exact hx₀_pos.ne')
  let z : Space := Space.old ⟨chartBase (Niemytzki.ofPlane (x₀, 2)), hz_ne⟩
  have hcl_pos : z ∈ closure U₀ := by
    let seq (k : ℕ) : Punctured :=
      ⟨chartBase (Niemytzki.ofPlane (x₀, 2 + m / ((k : ℝ) + 2))),
        chartBase_ne_basePt (by
          rw [Niemytzki.toPlane_ofPlane (q := (x₀, 2 + m / ((k : ℝ) + 2))) (by positivity)]
          exact hx₀_pos.ne')⟩
    have hmem (k : ℕ) : Space.old (seq k) ∈ U₀ := by
      apply hQpos
      refine ⟨Niemytzki.ofPlane (x₀, 2 + m / ((k : ℝ) + 2)), ?_, rfl⟩
      have hpos_y : 0 ≤ 2 + m / ((k : ℝ) + 2) := by positivity
      have hdiv_pos : 0 < m / ((k : ℝ) + 2) := by positivity
      have hdiv_lt : m / ((k : ℝ) + 2) < m := div_lt_self hm (by linarith)
      have htp := Niemytzki.toPlane_ofPlane (q := (x₀, 2 + m / ((k : ℝ) + 2))) hpos_y
      change 0 < (Niemytzki.ofPlane _).toPlane.1 ∧ (Niemytzki.ofPlane _).toPlane.1 < ε ∧
        2 < (Niemytzki.ofPlane _).toPlane.2 ∧ (Niemytzki.ofPlane _).toPlane.2 < 2 + ε
      rw [htp]
      exact ⟨hx₀_pos, hx₀_lt_m.trans_le hme, by linarith, by linarith⟩
    have htend_plane : Tendsto (fun k : ℕ ↦ ((x₀, 2 + m / ((k : ℝ) + 2)) : ℝ × ℝ))
        atTop (𝓝 (x₀, 2)) := by
      refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) + m / ((k : ℝ) + 2)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
      simpa using h2
    have htend_H : Tendsto (fun k : ℕ ↦ (seq k).val) atTop
        (𝓝 (chartBase (Niemytzki.ofPlane (x₀, 2)))) :=
      (continuous_chartBase.continuousAt.comp
        (Niemytzki.continuousAt_ofPlane (by norm_num))).tendsto.comp htend_plane
    have htend_P : Tendsto seq atTop (𝓝 ⟨chartBase (Niemytzki.ofPlane (x₀, 2)), hz_ne⟩) :=
      tendsto_subtype_rng.mpr htend_H
    have htend_S : Tendsto (fun k ↦ Space.old (seq k)) atTop (𝓝 z) :=
      (isOpenEmbedding_old.continuous.tendsto _).comp htend_P
    exact mem_closure_of_tendsto htend_S (Eventually.of_forall hmem)
  have hcl_neg : z ∈ closure V₀ := by
    let seq (k : ℕ) : Punctured :=
      ⟨chartBase (Niemytzki.ofPlane (x₀, 2 - m / ((k : ℝ) + 2))),
        chartBase_ne_basePt (by
          have hle1 : m / ((k : ℝ) + 2) ≤ 1 := by
            have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
            exact (div_le_self hm.le hk).trans (by linarith)
          rw [Niemytzki.toPlane_ofPlane (q := (x₀, 2 - m / ((k : ℝ) + 2))) (by linarith)]
          exact hx₀_pos.ne')⟩
    have hmem (k : ℕ) : Space.old (seq k) ∈ V₀ := by
      apply hQneg
      refine ⟨Niemytzki.ofPlane (x₀, 2 - m / ((k : ℝ) + 2)), ?_, rfl⟩
      have hdiv_pos : 0 < m / ((k : ℝ) + 2) := by positivity
      have hdiv_lt : m / ((k : ℝ) + 2) < m := div_lt_self hm (by linarith)
      have hpos_y : 0 ≤ 2 - m / ((k : ℝ) + 2) := by linarith
      have htp := Niemytzki.toPlane_ofPlane (q := (x₀, 2 - m / ((k : ℝ) + 2))) hpos_y
      change 0 < (Niemytzki.ofPlane _).toPlane.1 ∧ (Niemytzki.ofPlane _).toPlane.1 < η ∧
        2 - η < (Niemytzki.ofPlane _).toPlane.2 ∧ (Niemytzki.ofPlane _).toPlane.2 < 2
      rw [htp]
      exact ⟨hx₀_pos, hx₀_lt_m.trans_le hmn, by linarith, by linarith⟩
    have htend_plane : Tendsto (fun k : ℕ ↦ ((x₀, 2 - m / ((k : ℝ) + 2)) : ℝ × ℝ))
        atTop (𝓝 (x₀, 2)) := by
      refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) - m / ((k : ℝ) + 2)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
      simpa using h2
    have htend_H : Tendsto (fun k : ℕ ↦ (seq k).val) atTop
        (𝓝 (chartBase (Niemytzki.ofPlane (x₀, 2)))) :=
      (continuous_chartBase.continuousAt.comp
        (Niemytzki.continuousAt_ofPlane (by norm_num))).tendsto.comp htend_plane
    have htend_P : Tendsto seq atTop (𝓝 ⟨chartBase (Niemytzki.ofPlane (x₀, 2)), hz_ne⟩) :=
      tendsto_subtype_rng.mpr htend_H
    have htend_S : Tendsto (fun k ↦ Space.old (seq k)) atTop (𝓝 z) :=
      (isOpenEmbedding_old.continuous.tendsto _).comp htend_P
    exact mem_closure_of_tendsto htend_S (Eventually.of_forall hmem)
  have hzA : z ∈ A := hUcl (closure_mono hU₀U hcl_pos)
  have hzB : z ∈ B := hVcl (closure_mono hV₀V hcl_neg)
  exact disjoint_left.mp hAB hzA hzB

/-! ### Strong connectedness, countable metacompactness, and local path connectedness -/

/-- `range Space.old` is dense in `Space`. -/
theorem denseRange_old : DenseRange Space.old := by
  refine dense_iff_inter_open.mpr fun U hU hne ↦ ?_
  obtain ⟨w, hwU⟩ := hne
  cases w with
  | old z => exact ⟨Space.old z, hwU, z, rfl⟩
  | posOrigin =>
    obtain ⟨ε, hε, -, hQ⟩ := (isOpen_iff.mp hU).2.1 hwU
    let p := Niemytzki.ofPlane (ε / 2, 2 + ε / 2)
    have hp_ne : chartBase p ≠ ⟨basePt⟩ := chartBase_ne_basePt (by
      rw [Niemytzki.toPlane_ofPlane (q := (ε / 2, 2 + ε / 2)) (by linarith)]
      exact (half_pos hε).ne')
    let z : Punctured := ⟨chartBase p, hp_ne⟩
    have hzQ : z ∈ quadPos ε := by
      refine ⟨p, ?_, rfl⟩
      have htp := Niemytzki.toPlane_ofPlane (q := (ε / 2, 2 + ε / 2)) (by linarith)
      change 0 < p.toPlane.1 ∧ p.toPlane.1 < ε ∧ 2 < p.toPlane.2 ∧ p.toPlane.2 < 2 + ε
      dsimp only [p]
      rw [htp]
      exact ⟨half_pos hε, half_lt_self hε, by linarith, by linarith⟩
    exact ⟨Space.old z, hQ hzQ, z, rfl⟩
  | negOrigin =>
    obtain ⟨ε, hε, hle, hQ⟩ := (isOpen_iff.mp hU).2.2 hwU
    let p := Niemytzki.ofPlane (ε / 2, 2 - ε / 2)
    have hp_ne : chartBase p ≠ ⟨basePt⟩ := chartBase_ne_basePt (by
      rw [Niemytzki.toPlane_ofPlane (q := (ε / 2, 2 - ε / 2)) (by linarith)]
      exact (half_pos hε).ne')
    let z : Punctured := ⟨chartBase p, hp_ne⟩
    have hzQ : z ∈ quadNeg ε := by
      refine ⟨p, ?_, rfl⟩
      have htp := Niemytzki.toPlane_ofPlane (q := (ε / 2, 2 - ε / 2)) (by linarith)
      change 0 < p.toPlane.1 ∧ p.toPlane.1 < ε ∧ 2 - ε < p.toPlane.2 ∧ p.toPlane.2 < 2
      dsimp only [p]
      rw [htp]
      exact ⟨half_pos hε, half_lt_self hε, by linarith, by linarith⟩
    exact ⟨Space.old z, hQ hzQ, z, rfl⟩

/-- `Space` is strongly connected: `Punctured` is strongly connected and embeds densely via
`Space.old`. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace Space := by
  refine ⟨fun f x y ↦ ?_⟩
  let _ : StronglyConnectedSpace Punctured := stronglyConnectedSpace_compl_basePt
  have hnon : Nonempty Punctured :=
    ⟨⟨⟨⟨1, 0, Niemytzki.axisPt 0⟩⟩, fun h ↦ one_ne_zero (congrArg (fun z ↦ z.toPoint.index) h)⟩⟩
  obtain ⟨z₀⟩ := hnon
  let c : ℝ := f (Space.old z₀)
  have hconst_old : ∀ z : Punctured, f (Space.old z) = c := fun z ↦
    StronglyConnectedSpace.apply_eq_apply
      (f.comp ⟨Space.old, isOpenEmbedding_old.continuous⟩) z z₀
  have hconst_all : f = ContinuousMap.const Space c := by
    ext w
    have hfun : (f : Space → ℝ) = fun _ ↦ c :=
      denseRange_old.equalizer f.continuous continuous_const (funext hconst_old)
    exact congrFun hfun w
  rw [hconst_all]
  rfl

/-- `Space` is countably metacompact: `range Space.old` is an open countably metacompact subspace
whose complement `{posOrigin, negOrigin}` is finite. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  have hO : IsOpen (range Space.old) := isOpenEmbedding_old.isOpen_range
  have hcm : CountablyMetacompactSpace (range Space.old) :=
    (Homeomorph.countablyMetacompactSpace_iff
      isOpenEmbedding_old.isEmbedding.toHomeomorph).mp countablyMetacompactSpace_compl_basePt
  have hcompl : (range Space.old)ᶜ = {Space.posOrigin, Space.negOrigin} := by
    ext w
    cases w <;> simp
  have hK : IsCountablyCompact (range Space.old)ᶜ := by
    rw [hcompl]
    exact (show ({Space.posOrigin, Space.negOrigin} : Set Space).Finite by simp).isCompact
      |>.isCountablyCompact
  exact countablyMetacompactSpace_of_open_of_countablyCompact_compl hO hK

private theorem joinedIn_posOrigin_quadPos {O : Set Space}
    {ε : ℝ} (hQ : quadPos ε ⊆ Space.old ⁻¹' O) (hposO : Space.posOrigin ∈ O)
    {z : Punctured} (hz : z ∈ quadPos ε) : JoinedIn O Space.posOrigin (Space.old z) := by
  obtain ⟨p, ⟨h1, h2, h3, h4⟩, hpw⟩ := hz
  let x : ℝ := p.toPlane.1
  let y : ℝ := p.toPlane.2 - 2
  have hx0 : 0 < x := h1
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hpt_ne (t : unitInterval) (ht : 0 < (t : ℝ)) :
      chartBase (Niemytzki.ofPlane ((t : ℝ) * x, 2 + (t : ℝ) * y)) ≠ ⟨basePt⟩ :=
    chartBase_ne_basePt (by
      have hy_nonneg : 0 ≤ 2 + (t : ℝ) * y := by positivity
      rw [Niemytzki.toPlane_ofPlane (q := ((t : ℝ) * x, 2 + (t : ℝ) * y)) hy_nonneg]
      exact (mul_pos ht hx0).ne')
  let γfun (t : unitInterval) : Space :=
    if ht : 0 < (t : ℝ) then
      Space.old ⟨chartBase (Niemytzki.ofPlane ((t : ℝ) * x, 2 + (t : ℝ) * y)), hpt_ne t ht⟩
    else Space.posOrigin
  have hγ_cont : Continuous γfun := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    by_cases ht : 0 < (t : ℝ)
    · have hopen_I : IsOpen ({s : unitInterval | 0 < (s : ℝ)}) :=
        isOpen_lt continuous_const continuous_subtype_val
      have hcont_on : ContinuousOn γfun {s : unitInterval | 0 < (s : ℝ)} := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have hplane : Continuous (fun s : {s : unitInterval // 0 < (s : ℝ)} ↦
            (((s.val : ℝ) * x, 2 + (s.val : ℝ) * y) : ℝ × ℝ)) :=
          ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const).prodMk
            (continuous_const.add
              ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
        have hniem : Continuous (fun s : {s : unitInterval // 0 < (s : ℝ)} ↦
            Niemytzki.ofPlane ((s.val : ℝ) * x, 2 + (s.val : ℝ) * y)) := by
          refine continuous_iff_continuousAt.mpr fun s ↦ ?_
          have hpos_y : 0 < 2 + (s.val : ℝ) * y := by
            have := s.property
            positivity
          exact (Niemytzki.continuousAt_ofPlane hpos_y).comp hplane.continuousAt
        have hP : Continuous (fun s : {s : unitInterval // 0 < (s : ℝ)} ↦
            (⟨chartBase (Niemytzki.ofPlane ((s.val : ℝ) * x, 2 + (s.val : ℝ) * y)),
              hpt_ne s.val s.property⟩ : Punctured)) :=
          (continuous_chartBase.comp hniem).subtype_mk _
        have heq : Set.domRestrict {s : unitInterval | 0 < (s : ℝ)} γfun =
            fun s ↦ Space.old ⟨chartBase (Niemytzki.ofPlane ((s.val : ℝ) * x, 2 + (s.val : ℝ) * y)),
              hpt_ne s.val s.property⟩ := by
          funext s
          change γfun s.val = _
          dsimp only [γfun]
          split_ifs with h
          · rfl
          · exact (h s.property).elim
        rw [heq]
        exact isOpenEmbedding_old.continuous.comp hP
      exact hcont_on.continuousAt (hopen_I.mem_nhds ht)
    · have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.property.1
      have hγt : γfun t = Space.posOrigin := by
        dsimp only [γfun]
        split_ifs
        rfl
      rw [ContinuousAt, hγt, tendsto_nhds]
      intro W hW hposW
      obtain ⟨δ, hδ, -, hQW⟩ := (isOpen_iff.mp hW).2.1 hposW
      let c : ℝ := min (δ / x) (δ / y)
      have hc : 0 < c := lt_min (div_pos hδ hx0) (div_pos hδ hy0)
      have hopen_small : IsOpen ({s : unitInterval | (s : ℝ) < c}) :=
        isOpen_lt continuous_subtype_val continuous_const
      filter_upwards [hopen_small.mem_nhds (show (t : ℝ) < c by rw [ht0]; exact hc)] with s hs
      change γfun s ∈ W
      dsimp only [γfun]
      split_ifs with hs0
      · apply hQW
        refine ⟨Niemytzki.ofPlane ((s : ℝ) * x, 2 + (s : ℝ) * y), ?_, rfl⟩
        have hy_nonneg : 0 ≤ 2 + (s : ℝ) * y := by positivity
        have htp := Niemytzki.toPlane_ofPlane (q := ((s : ℝ) * x, 2 + (s : ℝ) * y)) hy_nonneg
        change 0 < (Niemytzki.ofPlane _).toPlane.1 ∧ (Niemytzki.ofPlane _).toPlane.1 < δ ∧
          2 < (Niemytzki.ofPlane _).toPlane.2 ∧ (Niemytzki.ofPlane _).toPlane.2 < 2 + δ
        rw [htp]
        have hsx : (s : ℝ) * x < δ := (lt_div_iff₀ hx0).mp (hs.trans_le (min_le_left _ _))
        have hsy : (s : ℝ) * y < δ := (lt_div_iff₀ hy0).mp (hs.trans_le (min_le_right _ _))
        exact ⟨mul_pos hs0 hx0, hsx, by linarith [mul_pos hs0 hy0], by linarith⟩
      · exact hposW
  let γ : Path Space.posOrigin (Space.old z) :=
    { toFun := γfun
      continuous_toFun := hγ_cont
      source' := by
        dsimp only [γfun]
        split_ifs with h
        · simp at h
        · rfl
      target' := by
        dsimp only [γfun]
        split_ifs with h
        · congr 1
          apply Subtype.ext
          change chartBase (Niemytzki.ofPlane (1 * x, 2 + 1 * y)) = z.val
          rw [one_mul, one_mul]
          have hpeq : Niemytzki.ofPlane (x, 2 + y) = p := by
            have : (x, 2 + y) = p.toPlane := Prod.ext rfl (by dsimp [y]; ring)
            rw [this, Niemytzki.ofPlane_toPlane]
          rw [hpeq]
          exact hpw
        · simp at h }
  refine ⟨γ, fun t ↦ ?_⟩
  change γfun t ∈ O
  dsimp only [γfun]
  split_ifs with ht
  · apply hQ
    refine ⟨Niemytzki.ofPlane ((t : ℝ) * x, 2 + (t : ℝ) * y), ?_, rfl⟩
    have hy_nonneg : 0 ≤ 2 + (t : ℝ) * y := by positivity
    have htp := Niemytzki.toPlane_ofPlane (q := ((t : ℝ) * x, 2 + (t : ℝ) * y)) hy_nonneg
    change 0 < (Niemytzki.ofPlane _).toPlane.1 ∧ (Niemytzki.ofPlane _).toPlane.1 < ε ∧
      2 < (Niemytzki.ofPlane _).toPlane.2 ∧ (Niemytzki.ofPlane _).toPlane.2 < 2 + ε
    rw [htp]
    have htx : (t : ℝ) * x < ε := (mul_le_of_le_one_left hx0.le t.property.2).trans_lt h2
    have hty : (t : ℝ) * y < ε := by
      have hy_lt : y < ε := by dsimp [y]; linarith
      exact (mul_le_of_le_one_left hy0.le t.property.2).trans_lt hy_lt
    exact ⟨mul_pos ht hx0, htx, by linarith [mul_pos ht hy0], by linarith⟩
  · exact hposO

private theorem joinedIn_negOrigin_quadNeg {O : Set Space}
    {ε : ℝ} (hle : ε ≤ 1 / 2) (hQ : quadNeg ε ⊆ Space.old ⁻¹' O)
    (hnegO : Space.negOrigin ∈ O) {z : Punctured} (hz : z ∈ quadNeg ε) :
    JoinedIn O Space.negOrigin (Space.old z) := by
  obtain ⟨p, ⟨h1, h2, h3, h4⟩, hpw⟩ := hz
  let x : ℝ := p.toPlane.1
  let y : ℝ := 2 - p.toPlane.2
  have hx0 : 0 < x := h1
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy_lt : y < ε := by dsimp [y]; linarith
  have hy_nonneg (t : unitInterval) : 0 < 2 - (t : ℝ) * y := by
    have hty : (t : ℝ) * y ≤ y := mul_le_of_le_one_left hy0.le t.property.2
    linarith
  have hpt_ne (t : unitInterval) (ht : 0 < (t : ℝ)) :
      chartBase (Niemytzki.ofPlane ((t : ℝ) * x, 2 - (t : ℝ) * y)) ≠ ⟨basePt⟩ :=
    chartBase_ne_basePt (by
      rw [Niemytzki.toPlane_ofPlane (q := ((t : ℝ) * x, 2 - (t : ℝ) * y)) (hy_nonneg t).le]
      exact (mul_pos ht hx0).ne')
  let γfun (t : unitInterval) : Space :=
    if ht : 0 < (t : ℝ) then
      Space.old ⟨chartBase (Niemytzki.ofPlane ((t : ℝ) * x, 2 - (t : ℝ) * y)), hpt_ne t ht⟩
    else Space.negOrigin
  have hγ_cont : Continuous γfun := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    by_cases ht : 0 < (t : ℝ)
    · have hopen_I : IsOpen ({s : unitInterval | 0 < (s : ℝ)}) :=
        isOpen_lt continuous_const continuous_subtype_val
      have hcont_on : ContinuousOn γfun {s : unitInterval | 0 < (s : ℝ)} := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have hplane : Continuous (fun s : {s : unitInterval // 0 < (s : ℝ)} ↦
            (((s.val : ℝ) * x, 2 - (s.val : ℝ) * y) : ℝ × ℝ)) :=
          ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const).prodMk
            (continuous_const.sub
              ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
        have hniem : Continuous (fun s : {s : unitInterval // 0 < (s : ℝ)} ↦
            Niemytzki.ofPlane ((s.val : ℝ) * x, 2 - (s.val : ℝ) * y)) := by
          refine continuous_iff_continuousAt.mpr fun s ↦ ?_
          exact (Niemytzki.continuousAt_ofPlane (hy_nonneg s.val)).comp hplane.continuousAt
        have hP : Continuous (fun s : {s : unitInterval // 0 < (s : ℝ)} ↦
            (⟨chartBase (Niemytzki.ofPlane ((s.val : ℝ) * x, 2 - (s.val : ℝ) * y)),
              hpt_ne s.val s.property⟩ : Punctured)) :=
          (continuous_chartBase.comp hniem).subtype_mk _
        have heq : Set.domRestrict {s : unitInterval | 0 < (s : ℝ)} γfun =
            fun s ↦ Space.old ⟨chartBase (Niemytzki.ofPlane ((s.val : ℝ) * x, 2 - (s.val : ℝ) * y)),
              hpt_ne s.val s.property⟩ := by
          funext s
          change γfun s.val = _
          dsimp only [γfun]
          split_ifs with h
          · rfl
          · exact (h s.property).elim
        rw [heq]
        exact isOpenEmbedding_old.continuous.comp hP
      exact hcont_on.continuousAt (hopen_I.mem_nhds ht)
    · have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.property.1
      have hγt : γfun t = Space.negOrigin := by
        dsimp only [γfun]
        split_ifs
        rfl
      rw [ContinuousAt, hγt, tendsto_nhds]
      intro W hW hnegW
      obtain ⟨δ, hδ, -, hQW⟩ := (isOpen_iff.mp hW).2.2 hnegW
      let c : ℝ := min (δ / x) (δ / y)
      have hc : 0 < c := lt_min (div_pos hδ hx0) (div_pos hδ hy0)
      have hopen_small : IsOpen ({s : unitInterval | (s : ℝ) < c}) :=
        isOpen_lt continuous_subtype_val continuous_const
      filter_upwards [hopen_small.mem_nhds (show (t : ℝ) < c by rw [ht0]; exact hc)] with s hs
      change γfun s ∈ W
      dsimp only [γfun]
      split_ifs with hs0
      · apply hQW
        refine ⟨Niemytzki.ofPlane ((s : ℝ) * x, 2 - (s : ℝ) * y), ?_, rfl⟩
        have htp := Niemytzki.toPlane_ofPlane (q := ((s : ℝ) * x, 2 - (s : ℝ) * y))
          (hy_nonneg s).le
        change 0 < (Niemytzki.ofPlane _).toPlane.1 ∧ (Niemytzki.ofPlane _).toPlane.1 < δ ∧
          2 - δ < (Niemytzki.ofPlane _).toPlane.2 ∧ (Niemytzki.ofPlane _).toPlane.2 < 2
        rw [htp]
        have hsx : (s : ℝ) * x < δ := (lt_div_iff₀ hx0).mp (hs.trans_le (min_le_left _ _))
        have hsy : (s : ℝ) * y < δ := (lt_div_iff₀ hy0).mp (hs.trans_le (min_le_right _ _))
        exact ⟨mul_pos hs0 hx0, hsx, by linarith, by linarith [mul_pos hs0 hy0]⟩
      · exact hnegW
  let γ : Path Space.negOrigin (Space.old z) :=
    { toFun := γfun
      continuous_toFun := hγ_cont
      source' := by
        dsimp only [γfun]
        split_ifs with h
        · simp at h
        · rfl
      target' := by
        dsimp only [γfun]
        split_ifs with h
        · congr 1
          apply Subtype.ext
          change chartBase (Niemytzki.ofPlane (1 * x, 2 - 1 * y)) = z.val
          rw [one_mul, one_mul]
          have hpeq : Niemytzki.ofPlane (x, 2 - y) = p := by
            have : (x, 2 - y) = p.toPlane := Prod.ext rfl (by dsimp [y]; ring)
            rw [this, Niemytzki.ofPlane_toPlane]
          rw [hpeq]
          exact hpw
        · simp at h }
  refine ⟨γ, fun t ↦ ?_⟩
  change γfun t ∈ O
  dsimp only [γfun]
  split_ifs with ht
  · apply hQ
    refine ⟨Niemytzki.ofPlane ((t : ℝ) * x, 2 - (t : ℝ) * y), ?_, rfl⟩
    have htp := Niemytzki.toPlane_ofPlane (q := ((t : ℝ) * x, 2 - (t : ℝ) * y))
      (hy_nonneg t).le
    change 0 < (Niemytzki.ofPlane _).toPlane.1 ∧ (Niemytzki.ofPlane _).toPlane.1 < ε ∧
      2 - ε < (Niemytzki.ofPlane _).toPlane.2 ∧ (Niemytzki.ofPlane _).toPlane.2 < 2
    rw [htp]
    have htx : (t : ℝ) * x < ε := (mul_le_of_le_one_left hx0.le t.property.2).trans_lt h2
    have hty : (t : ℝ) * y < ε := (mul_le_of_le_one_left hy0.le t.property.2).trans_lt hy_lt
    exact ⟨mul_pos ht hx0, htx, by linarith, by linarith [mul_pos ht hy0]⟩
  · exact hnegO

/-- `Space` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Space := by
  let _ : T2Space Space := t2Space
  let _ : LocallyPathConnectedSpace Punctured :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  cases x with
  | old z =>
    have hO' : Space.old ⁻¹' O ∈ 𝓝 z := (hO.preimage isOpenEmbedding_old.continuous).mem_nhds hxO
    obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis z).mem_iff.mp hO'
    refine ⟨Space.old '' V, isOpenEmbedding_old.isOpenMap.image_mem_nhds hVnhds,
      hVpc.image isOpenEmbedding_old.continuous, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hOU (hVO hw)
  | posOrigin =>
    let O' : Set Space := O \ {Space.negOrigin}
    have hO'o : IsOpen O' := hO.sdiff isClosed_singleton
    have hposO' : Space.posOrigin ∈ O' := ⟨hxO, by intro h; cases h⟩
    obtain ⟨ε, hε, hle, hQ⟩ := (isOpen_iff.mp hO'o).2.1 hposO'
    let C : Set Space := {w | JoinedIn O' Space.posOrigin w}
    have hC_open : IsOpen C := by
      refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
      · apply isOpen_iff_mem_nhds.mpr
        intro z hz
        have hzO' : Space.old z ∈ O' := hz.target_mem
        obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO'⟩ :=
          (LocallyPathConnectedSpace.path_connected_basis z).mem_iff.mp
            ((hO'o.preimage isOpenEmbedding_old.continuous).mem_nhds hzO')
        refine mem_of_superset hVnhds fun w hw ↦ ?_
        have hjoin := hVpc.joinedIn z (mem_of_mem_nhds hVnhds) w hw
        have hmap : JoinedIn O' (Space.old z) (Space.old w) :=
          (hjoin.map isOpenEmbedding_old.continuous.continuousOn).mono (image_subset_iff.mpr hVO')
        exact hz.trans hmap
      · intro _
        exact ⟨ε, hε, hle, fun z hz ↦ joinedIn_posOrigin_quadPos hQ hposO' hz⟩
      · intro hnegC
        exact (hnegC.target_mem.2 rfl).elim
    have hposC : Space.posOrigin ∈ C := JoinedIn.refl hposO'
    have hC_pc : IsPathConnected C := by
      refine ⟨Space.posOrigin, hposC, fun w hw ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := hw
      refine ⟨γ, fun t ↦ ?_⟩
      let δ : Path Space.posOrigin (γ t) :=
        { toFun := fun s ↦ γ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
            (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
          continuous_toFun := γ.continuous.comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by simp
          target' := by simp }
      exact ⟨δ, fun s ↦ hγ _⟩
    exact ⟨C, hC_open.mem_nhds hposC, hC_pc, fun w hw ↦ hOU hw.target_mem.1⟩
  | negOrigin =>
    let O' : Set Space := O \ {Space.posOrigin}
    have hO'o : IsOpen O' := hO.sdiff isClosed_singleton
    have hnegO' : Space.negOrigin ∈ O' := ⟨hxO, by intro h; cases h⟩
    obtain ⟨ε, hε, hle, hQ⟩ := (isOpen_iff.mp hO'o).2.2 hnegO'
    let C : Set Space := {w | JoinedIn O' Space.negOrigin w}
    have hC_open : IsOpen C := by
      refine isOpen_iff.mpr ⟨?_, ?_, ?_⟩
      · apply isOpen_iff_mem_nhds.mpr
        intro z hz
        have hzO' : Space.old z ∈ O' := hz.target_mem
        obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO'⟩ :=
          (LocallyPathConnectedSpace.path_connected_basis z).mem_iff.mp
            ((hO'o.preimage isOpenEmbedding_old.continuous).mem_nhds hzO')
        refine mem_of_superset hVnhds fun w hw ↦ ?_
        have hjoin := hVpc.joinedIn z (mem_of_mem_nhds hVnhds) w hw
        have hmap : JoinedIn O' (Space.old z) (Space.old w) :=
          (hjoin.map isOpenEmbedding_old.continuous.continuousOn).mono (image_subset_iff.mpr hVO')
        exact hz.trans hmap
      · intro hposC
        exact (hposC.target_mem.2 rfl).elim
      · intro _
        exact ⟨ε, hε, hle, fun z hz ↦ joinedIn_negOrigin_quadNeg hle hQ hnegO' hz⟩
    have hnegC : Space.negOrigin ∈ C := JoinedIn.refl hnegO'
    have hC_pc : IsPathConnected C := by
      refine ⟨Space.negOrigin, hnegC, fun w hw ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := hw
      refine ⟨γ, fun t ↦ ?_⟩
      let δ : Path Space.negOrigin (γ t) :=
        { toFun := fun s ↦ γ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
            (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
          continuous_toFun := γ.continuous.comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by simp
          target' := by simp }
      exact ⟨δ, fun s ↦ hγ _⟩
    exact ⟨C, hC_open.mem_nhds hnegC, hC_pc, fun w hw ↦ hOU hw.target_mem.1⟩

end TopologyByExample.SplitOriginHewittCorkscrew
