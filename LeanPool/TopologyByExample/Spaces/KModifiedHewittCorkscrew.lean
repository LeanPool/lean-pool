/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinNiemytzki
public import LeanPool.TopologyByExample.Theorems.OpenPartMetacompact

/-!
# K-modified Hewitt condensed Bernstein–Niemytzki corkscrew

We construct a Urysohn, non-regular, strongly connected, locally path connected (hence arc
connected and locally arc connected), countably metacompact space
`TopologyByExample.KModifiedHewittCorkscrew.Space`.

Inside level `0` of copy `0` of the Hewitt condensation carrier `Point`, take the interior point
`basePt = (0, 0, (0, 2))` and the discrete sequence `seqSet = {(0, 0, (1 / (n + 2), 2)) | n : ℕ}`
converging to `basePt`. First form the regular, locally path connected Hewitt condensation `Base`
whose attachment map enumerates all ordered pairs of points *outside* `seqSet` (so no corkscrew
end is attached to any point of `seqSet`). Then refine the topology of `Base` by declaring
`seqSet` closed (`U` is open iff `U = V ∪ (W \ seqSet)` for `Base`-open `V, W`).

* Being finer than the regular Hausdorff space `Base`, `Space` is Urysohn (`T25Space`).
* `seqSet` is closed in `Space` and does not contain `basePt`, yet every pair of open
  neighbourhoods of `basePt` and `seqSet` meet near `seqPt n` for large `n`, so `Space` is not
  regular.
* Every corkscrew copy with index `i ≠ 0` misses `seqSet` completely and remains continuous into
  `Space`, so every continuous real function is constant on `Space \ seqSet`, and by density of
  `Space \ seqSet` constant on `Space`.
* On `Space \ {basePt}`, `seqSet` is already closed in `Base`, so the subspace topology agrees
  with `Base \ {basePt}` (yielding local path connectedness off `basePt` and countable
  metacompactness via `countablyMetacompactSpace_of_open_of_countablyCompact_compl`). At `basePt`,
  the path component in `W \ seqSet` stays open after adjoining the nearby points of `seqSet`,
  giving a neighbourhood base of open path-connected sets.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.KModifiedHewittCorkscrew

open DoubleJones
open BernsteinNiemytzkiCorkscrew (gluing)
open HewittCondensedBernsteinNiemytzki

/-! ### The converging sequence and off-sequence attachment map -/

/-- The `n`-th point `(1 / (n + 2), 2)` of the sequence in the Niemytzki plane converging to
`(0, 2)`. -/
def seqPt (n : ℕ) : Niemytzki :=
  Niemytzki.ofPlane (1 / ((n : ℝ) + 2), 2)

/-- The sequence `{(1 / (n + 2), 2) | n : ℕ}` inside the Niemytzki plane. -/
def seqNiemytzki : Set Niemytzki := range seqPt

/-- The sequence inside level `0` of copy `0` in `Point`. -/
def seqPoint : Set Point :=
  {x : Point | x.index = 0 ∧ x.level = 0 ∧ x.coord ∈ seqNiemytzki}

/-- Ordinary points outside `seqPoint`. -/
abbrev OffSeq := {x : Point // x ∉ seqPoint}

/-- `basePt` does not lie in `seqPoint`. -/
theorem basePt_notMem_seqPoint : basePt ∉ seqPoint := by
  rintro ⟨-, -, n, hn⟩
  have h1 := congrArg (fun p : Niemytzki ↦ p.toPlane.1) hn
  dsimp only [seqPt, basePt] at h1
  rw [Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2)) (by norm_num),
    Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num)] at h1
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- The complement of `seqPoint` still has cardinality continuum. -/
theorem cardinal_offSeq : #OffSeq = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans cardinal_point.le
  · calc 𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #OffSeq := Cardinal.mk_le_of_injective
          (f := fun r : ℝ ↦
            (⟨⟨1, 0, Niemytzki.axisPt r⟩, fun h ↦ one_ne_zero h.1⟩ : OffSeq))
          fun r s h ↦ BernsteinNiemytzkiCorkscrew.axisPt_injective
            (congrArg (fun z : OffSeq ↦ z.val.coord) h)

/-- A fixed bijection enumerating ordered pairs of points outside `seqPoint` by `ℝ`. -/
noncomputable def pairsOffSeq : ℝ ≃ OffSeq × OffSeq :=
  Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero, cardinal_offSeq,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]))

/-- The attachment map assigning every corkscrew's ends to points outside `seqPoint`. -/
noncomputable def attachOffSeq (i : ℝ) : Point × Point :=
  ((pairsOffSeq i).1.val, (pairsOffSeq i).2.val)

/-- The underlying regular condensed corkscrew before declaring `seqSet` closed. -/
abbrev Base := Condensed attachOffSeq

/-- The sequence `seqPoint` viewed as a subset of `Base`. -/
def seqSet : Set Base := {x : Base | x.toPoint ∈ seqPoint}

private theorem basePt_notMem_seqSet : (⟨basePt⟩ : Base) ∉ seqSet :=
  basePt_notMem_seqPoint

private theorem seqPt_slot (n : ℕ) : gluing.slot 0 (seqPt n) = 0 :=
  slot_of_pos_snd 0 (by
    rw [seqPt, Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2)) (by norm_num)]
    norm_num)

private theorem basePt_slot : gluing.slot 0 (Niemytzki.ofPlane (0, 2)) = 0 :=
  slot_of_pos_snd 0 (by rw [Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num)]; norm_num)

private theorem copy_chart_seqPt (n : ℕ) :
    copy attachOffSeq 0 (gluing.chart 0 (seqPt n)) ∈ seqSet := by
  change (⟨0, gluing.slot 0 (seqPt n), seqPt n⟩ : Point) ∈ seqPoint
  rw [seqPt_slot]
  exact ⟨rfl, rfl, n, rfl⟩

private theorem copy_chart_basePt :
    copy attachOffSeq 0 (gluing.chart 0 (Niemytzki.ofPlane (0, 2))) = (⟨basePt⟩ : Base) := by
  apply Condensed.ext
  change (⟨0, gluing.slot 0 (Niemytzki.ofPlane (0, 2)), Niemytzki.ofPlane (0, 2)⟩ : Point) = basePt
  rw [basePt_slot]
  rfl

private theorem copy_avoid_seqSet {i : ℝ} (hi : i ≠ 0) (t : BernsteinNiemytzkiCorkscrew.Space) :
    copy attachOffSeq i t ∉ seqSet := by
  cases t with
  | neg => exact (pairsOffSeq i).2.property
  | pos => exact (pairsOffSeq i).1.property
  | point k w => exact fun h ↦ hi h.1

private theorem isClosed_insert_seqNiemytzki :
    IsClosed (insert (Niemytzki.ofPlane (0, 2)) seqNiemytzki) := by
  have htend : Tendsto seqPt atTop (𝓝 (Niemytzki.ofPlane (0, 2))) := by
    have hplane : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2), (2 : ℝ)) : ℝ × ℝ))
        atTop (𝓝 (0, 2)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
    have hcont : ContinuousAt Niemytzki.ofPlane (0, 2) :=
      Niemytzki.continuousAt_ofPlane (by norm_num)
    exact hcont.tendsto.comp hplane
  have hcomp : IsCompact (insert (Niemytzki.ofPlane (0, 2)) seqNiemytzki) := by
    simpa [seqNiemytzki] using htend.isCompact_insert_range
  exact hcomp.isClosed

private theorem isClosed_insert_seqSet :
    IsClosed (insert (⟨basePt⟩ : Base) seqSet) := by
  have heq : insert (⟨basePt⟩ : Base) seqSet =
      (copy attachOffSeq 0 ∘ gluing.chart 0) ''
        insert (Niemytzki.ofPlane (0, 2)) seqNiemytzki := by
    ext x
    constructor
    · rintro (rfl | hx)
      · exact ⟨Niemytzki.ofPlane (0, 2), mem_insert _ _, copy_chart_basePt⟩
      · obtain ⟨hi, hl, n, hn⟩ := hx
        refine ⟨seqPt n, mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
        apply Condensed.ext
        apply Point.ext
        · exact hi.symm
        · change gluing.slot 0 (seqPt n) = x.toPoint.level
          rw [seqPt_slot, hl]
        · exact hn
    · rintro ⟨p, rfl | ⟨n, rfl⟩, rfl⟩
      · exact Or.inl copy_chart_basePt
      · exact Or.inr (copy_chart_seqPt n)
  rw [heq]
  exact (closedEmbedding_chart 0 0).isClosedMap _ isClosed_insert_seqNiemytzki

/-! ### The K-modified space -/

/-- The K-modified Hewitt condensed Bernstein–Niemytzki corkscrew: the underlying set of `Base`
equipped with the finer topology in which `seqSet` is closed. -/
@[ext]
structure Space where
  /-- The underlying point of `Base`. -/
  toBase : Base

private theorem toBase_injective : Function.Injective Space.toBase :=
  fun _ _ h ↦ Space.ext h

noncomputable instance : TopologicalSpace Space where
  IsOpen U := ∃ V W : Set Base, IsOpen V ∧ IsOpen W ∧
    Space.mk ⁻¹' U = V ∪ (W \ seqSet)
  isOpen_univ := ⟨univ, ∅, isOpen_univ, isOpen_empty, by simp⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    obtain ⟨V₁, W₁, hV₁, hW₁, he₁⟩ := h₁
    obtain ⟨V₂, W₂, hV₂, hW₂, he₂⟩ := h₂
    refine ⟨V₁ ∩ V₂, (V₁ ∩ W₂) ∪ (W₁ ∩ V₂) ∪ (W₁ ∩ W₂),
      hV₁.inter hV₂, ((hV₁.inter hW₂).union (hW₁.inter hV₂)).union (hW₁.inter hW₂), ?_⟩
    rw [preimage_inter, he₁, he₂]
    ext x
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  isOpen_sUnion S hS := by
    choose V W hV hW he using fun s : S ↦ hS s.val s.property
    refine ⟨⋃ s : S, V s, ⋃ s : S, W s, isOpen_iUnion hV, isOpen_iUnion hW, ?_⟩
    ext x
    simp only [mem_preimage, mem_sUnion, mem_union, Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      have hx' : x ∈ V ⟨s, hs⟩ ∪ (W ⟨s, hs⟩ \ seqSet) := he ⟨s, hs⟩ ▸ hx
      rcases hx' with h | ⟨hw, hnot⟩
      · exact Or.inl ⟨⟨s, hs⟩, h⟩
      · exact Or.inr ⟨⟨⟨s, hs⟩, hw⟩, hnot⟩
    · rintro (⟨s, h⟩ | ⟨⟨s, hw⟩, hnot⟩)
      · have hmem : x ∈ Space.mk ⁻¹' s.val := (he s).symm ▸ Or.inl h
        exact ⟨s.val, s.property, hmem⟩
      · have hmem : x ∈ Space.mk ⁻¹' s.val := (he s).symm ▸ Or.inr ⟨hw, hnot⟩
        exact ⟨s.val, s.property, hmem⟩

instance : Nonempty Space := ⟨⟨⟨⟨0, 0, Niemytzki.axisPt 0⟩⟩⟩⟩

instance : Nontrivial Space :=
  ⟨⟨⟨⟨⟨0, 0, Niemytzki.axisPt 0⟩⟩⟩, ⟨⟨⟨0, 1, Niemytzki.axisPt 0⟩⟩⟩,
    fun h ↦ (by norm_num : (0 : ℤ) ≠ 1) (congrArg (fun x ↦ x.toBase.toPoint.level) h)⟩⟩

/-- Open sets in `Space` have the form `V ∪ (W \ seqSet)` for `Base`-open `V, W`. -/
theorem isOpen_iff {U : Set Space} :
    IsOpen U ↔ ∃ V W : Set Base, IsOpen V ∧ IsOpen W ∧
      Space.mk ⁻¹' U = V ∪ (W \ seqSet) := Iff.rfl

/-- The identity map to `Base` is continuous (the K-modified topology is finer than `Base`). -/
theorem continuous_toBase : Continuous Space.toBase :=
  continuous_def.mpr fun V hV ↦ ⟨V, ∅, hV, isOpen_empty, by ext x; simp⟩

/-- The distinguished base point `(0, 0, (0, 2))` in `Space`. -/
noncomputable def origin : Space := ⟨⟨basePt⟩⟩

/-! ### Separation axioms: Urysohn and not regular -/

/-- Because the topology is finer than the regular Hausdorff space `Base`, `Space` is Urysohn. -/
theorem t25Space : T25Space Space := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hne : x.toBase ≠ y.toBase := fun h ↦ hxy (Space.ext h)
  have hdisj : Disjoint ((𝓝 x.toBase).lift' closure) ((𝓝 y.toBase).lift' closure) :=
    disjoint_lift'_closure_nhds.mpr hne
  exact (tendsto_lift'_closure_nhds continuous_toBase x).disjoint hdisj
    (tendsto_lift'_closure_nhds continuous_toBase y)

/-- `Space` is not regular: `Space.mk '' seqSet` is closed and excludes `origin`, yet every pair
of open neighbourhoods of `origin` and `Space.mk '' seqSet` intersect. -/
theorem not_regularSpace : ¬RegularSpace Space := by
  intro hreg
  have hK_cl : IsClosed (Space.mk '' seqSet) := by
    rw [← isOpen_compl_iff]
    refine ⟨∅, univ, isOpen_empty, isOpen_univ, ?_⟩
    ext x
    simp
  have horigin_notMem : origin ∉ Space.mk '' seqSet := by
    rintro ⟨y, hy, heq⟩
    have hyeq : y = ⟨basePt⟩ := congrArg Space.toBase heq
    exact basePt_notMem_seqSet (hyeq ▸ hy)
  obtain ⟨C, hCnhds, hCcl, hCK⟩ :=
    exists_mem_nhds_isClosed_subset (hK_cl.isOpen_compl.mem_nhds horigin_notMem)
  obtain ⟨U, hUC, hUo, horiginU⟩ := mem_nhds_iff.mp hCnhds
  obtain ⟨V₁, V₂, hV₁, hV₂, hUeq⟩ := isOpen_iff.mp hUo
  obtain ⟨W₁, W₂, hW₁, hW₂, hVeq⟩ := isOpen_iff.mp hCcl.isOpen_compl
  have horigin_V : (⟨basePt⟩ : Base) ∈ V₁ ∪ V₂ := by
    have hmem : (⟨basePt⟩ : Base) ∈ V₁ ∪ (V₂ \ seqSet) := hUeq ▸ horiginU
    rcases hmem with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hseq_W₁ : seqSet ⊆ W₁ := by
    intro y hy
    have hyC : Space.mk y ∈ Cᶜ := fun h ↦ hCK h ⟨y, hy, rfl⟩
    have hmem : y ∈ W₁ ∪ (W₂ \ seqSet) := hVeq ▸ hyC
    rcases hmem with h | ⟨-, hnot⟩
    · exact h
    · exact (hnot hy).elim
  let φ : Niemytzki → Base := copy attachOffSeq 0 ∘ gluing.chart 0
  have hφ_cont : Continuous φ := (closedEmbedding_chart 0 0).continuous
  have hopen_V : IsOpen (φ ⁻¹' (V₁ ∪ V₂)) := (hV₁.union hV₂).preimage hφ_cont
  have hbase_mem : Niemytzki.ofPlane (0, 2) ∈ φ ⁻¹' (V₁ ∪ V₂) := by
    simpa [φ, copy_chart_basePt] using horigin_V
  have hplane_nhds : (Niemytzki.ofPlane ⁻¹' (φ ⁻¹' (V₁ ∪ V₂))) ∈ 𝓝 ((0 : ℝ), (2 : ℝ)) :=
    (Niemytzki.continuousAt_ofPlane (by norm_num)).preimage_mem_nhds (hopen_V.mem_nhds hbase_mem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hplane_nhds
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hdist_n : dist ((1 / ((n : ℝ) + 2), (2 : ℝ)) : ℝ × ℝ) (0, 2) < ε := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity)]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    exact hle.trans hn
  have hn_in_V : φ (seqPt n) ∈ V₁ ∪ V₂ := hball hdist_n
  have hn_in_W₁ : φ (seqPt n) ∈ W₁ := hseq_W₁ (copy_chart_seqPt n)
  have hopen_both : IsOpen (φ ⁻¹' ((V₁ ∪ V₂) ∩ W₁)) :=
    ((hV₁.union hV₂).inter hW₁).preimage hφ_cont
  have hnhds_n : Niemytzki.ofPlane ⁻¹' (φ ⁻¹' ((V₁ ∪ V₂) ∩ W₁)) ∈
      𝓝 ((1 / ((n : ℝ) + 2), (2 : ℝ)) : ℝ × ℝ) :=
    (Niemytzki.continuousAt_ofPlane (by norm_num)).preimage_mem_nhds
      (hopen_both.mem_nhds ⟨hn_in_V, hn_in_W₁⟩)
  obtain ⟨δ, hδ, hball_n⟩ := Metric.mem_nhds_iff.mp hnhds_n
  let q : Niemytzki := Niemytzki.ofPlane (1 / ((n : ℝ) + 2), 2 + δ / 2)
  have hq_dist : dist ((1 / ((n : ℝ) + 2), 2 + δ / 2) : ℝ × ℝ) (1 / ((n : ℝ) + 2), 2) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have hsub : 2 + δ / 2 - 2 = δ / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hq_mem : φ q ∈ (V₁ ∪ V₂) ∩ W₁ := hball_n hq_dist
  have hq_notSeq : φ q ∉ seqSet := by
    rintro ⟨-, -, m, hm⟩
    have h2 := congrArg (fun p : Niemytzki ↦ p.toPlane.2) hm
    change (seqPt m).toPlane.2 = q.toPlane.2 at h2
    rw [seqPt, Niemytzki.toPlane_ofPlane (q := (1 / ((m : ℝ) + 2), 2)) (by norm_num),
      Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2 + δ / 2)) (by linarith)] at h2
    linarith
  have hq_in_U : Space.mk (φ q) ∈ U := by
    change φ q ∈ Space.mk ⁻¹' U
    rw [hUeq]
    rcases hq_mem.1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hq_notSeq⟩
  have hq_in_V : Space.mk (φ q) ∈ Cᶜ := by
    change φ q ∈ Space.mk ⁻¹' Cᶜ
    rw [hVeq]
    exact Or.inl hq_mem.2
  exact hq_in_V (hUC hq_in_U)

/-! ### Strong connectedness -/

/-- Every corkscrew copy with index `i ≠ 0` avoids `seqSet` and is continuous into `Space`. -/
private theorem continuous_mk_copy {i : ℝ} (hi : i ≠ 0) :
    Continuous (fun t : BernsteinNiemytzkiCorkscrew.Space ↦ Space.mk (copy attachOffSeq i t)) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  obtain ⟨V, W, hV, hW, hUeq⟩ := isOpen_iff.mp hU
  have heq : (fun t ↦ Space.mk (copy attachOffSeq i t)) ⁻¹' U =
      copy attachOffSeq i ⁻¹' (V ∪ W) := by
    ext t
    change copy attachOffSeq i t ∈ Space.mk ⁻¹' U ↔ copy attachOffSeq i t ∈ V ∪ W
    rw [hUeq]
    have hnot := copy_avoid_seqSet hi t
    simp only [mem_union, Set.mem_sdiff, hnot, not_false_eq_true, and_true]
  rw [heq]
  exact (hV.union hW).preimage (continuous_copy i)

/-- `Space` is strongly connected: continuous real-valued functions are constant on `Space \ seqSet`
via the off-sequence corkscrew copies, and `Space \ seqSet` is dense in `Space`. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace Space := by
  refine ⟨fun f x y ↦ ?_⟩
  have hoff (u v : OffSeq) : f ⟨⟨u.val⟩⟩ = f ⟨⟨v.val⟩⟩ := by
    have hpair (a b : OffSeq) (hi : pairsOffSeq.symm (a, b) ≠ 0) :
        f ⟨⟨a.val⟩⟩ = f ⟨⟨b.val⟩⟩ := by
      let i := pairsOffSeq.symm (a, b)
      have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq
        (f.comp ⟨fun t ↦ Space.mk (copy attachOffSeq i t), continuous_mk_copy hi⟩)
      change f ⟨copy attachOffSeq i .neg⟩ = f ⟨copy attachOffSeq i .pos⟩ at h
      simpa [i, copy, attachOffSeq] using h.symm
    by_cases h0 : pairsOffSeq.symm (u, v) ≠ 0
    · exact hpair u v h0
    · push Not at h0
      let S : Set ℝ := {0, u.val.index, v.val.index}
      have hex : ∃ r : ℝ, r ∉ S := by
        by_contra hall
        push Not at hall
        have huniv : S = univ := eq_univ_of_forall hall
        exact infinite_univ (huniv ▸ (by simp [S] : S.Finite))
      obtain ⟨r, hr⟩ := hex
      have hr0 : r ≠ 0 := fun h ↦ hr (by simp [S, h])
      have hru : r ≠ u.val.index := fun h ↦ hr (by simp [S, h])
      have hrv : r ≠ v.val.index := fun h ↦ hr (by simp [S, h])
      let w : OffSeq := ⟨⟨r, 0, Niemytzki.axisPt 0⟩, fun h ↦ hr0 h.1⟩
      have huw : pairsOffSeq.symm (u, w) ≠ 0 := by
        intro h
        have heq := pairsOffSeq.symm.injective (h.trans h0.symm)
        exact hrv (congrArg (fun z : OffSeq ↦ z.val.index) (congrArg Prod.snd heq))
      have hwv : pairsOffSeq.symm (w, v) ≠ 0 := by
        intro h
        have heq := pairsOffSeq.symm.injective (h.trans h0.symm)
        exact hru (congrArg (fun z : OffSeq ↦ z.val.index) (congrArg Prod.fst heq))
      exact (hpair u w huw).trans (hpair w v hwv)
  have hconst (z : Space) : f z = f origin := by
    by_cases hz : z.toBase ∈ seqSet
    · obtain ⟨hi, hl, n, hn⟩ := hz
      have hzeq : z = Space.mk (copy attachOffSeq 0 (gluing.chart 0 (seqPt n))) := by
        apply Space.ext
        apply Condensed.ext
        apply Point.ext
        · exact hi
        · change z.toBase.toPoint.level = gluing.slot 0 (seqPt n)
          rw [seqPt_slot, hl]
        · exact hn.symm
      let a (k : ℕ) : Space :=
        Space.mk (copy attachOffSeq 0 (gluing.chart 0
          (Niemytzki.ofPlane (1 / ((n : ℝ) + 2), 2 + 1 / ((k : ℝ) + 1)))))
      have ha_notSeq (k : ℕ) : (a k).toBase.toPoint ∉ seqPoint := by
        rintro ⟨-, -, m, hm⟩
        have h2 := congrArg (fun p : Niemytzki ↦ p.toPlane.2) hm
        change (seqPt m).toPlane.2 =
          (Niemytzki.ofPlane (1 / ((n : ℝ) + 2), 2 + 1 / ((k : ℝ) + 1))).toPlane.2 at h2
        rw [seqPt, Niemytzki.toPlane_ofPlane (q := (1 / ((m : ℝ) + 2), 2)) (by norm_num),
          Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2 + 1 / ((k : ℝ) + 1)))
            (by positivity)] at h2
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hfa (k : ℕ) : f (a k) = f origin :=
        hoff ⟨(a k).toBase.toPoint, ha_notSeq k⟩ ⟨basePt, basePt_notMem_seqPoint⟩
      have htend : Tendsto a atTop (𝓝 z) := by
        rw [tendsto_nhds]
        intro U hU hzU
        obtain ⟨V, W, hV, -, hUeq⟩ := isOpen_iff.mp hU
        have hz_seq : z.toBase ∈ seqSet := ⟨hi, hl, n, hn⟩
        have hzV : z.toBase ∈ V := by
          have hmem : z.toBase ∈ V ∪ (W \ seqSet) := hUeq ▸ hzU
          rcases hmem with h | ⟨-, hnot⟩
          · exact h
          · exact (hnot hz_seq).elim
        let φ : Niemytzki → Base := copy attachOffSeq 0 ∘ gluing.chart 0
        have hφ_cont : Continuous φ := (closedEmbedding_chart 0 0).continuous
        have hplane : Tendsto (fun k : ℕ ↦ ((1 / ((n : ℝ) + 2), 2 + 1 / ((k : ℝ) + 1)) : ℝ × ℝ))
            atTop (𝓝 (1 / ((n : ℝ) + 2), 2)) := by
          refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
          have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
            tendsto_const_nhds.add
              (by simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1)
          simpa using h2
        have htend_base : Tendsto (fun k ↦ (a k).toBase) atTop (𝓝 z.toBase) := by
          have hcont : ContinuousAt (φ ∘ Niemytzki.ofPlane) (1 / ((n : ℝ) + 2), 2) :=
            hφ_cont.continuousAt.comp (Niemytzki.continuousAt_ofPlane (by norm_num))
          have hzeq_base : φ (seqPt n) = z.toBase := congrArg Space.toBase hzeq.symm
          have hgoal : Tendsto (fun k : ℕ ↦ φ (Niemytzki.ofPlane
              (1 / ((n : ℝ) + 2), 2 + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (φ (seqPt n))) :=
            hcont.tendsto.comp hplane
          rw [hzeq_base] at hgoal
          exact hgoal
        filter_upwards [htend_base.eventually (hV.mem_nhds hzV)] with k hk
        change (a k).toBase ∈ Space.mk ⁻¹' U
        rw [hUeq]
        exact Or.inl hk
      have hftend : Tendsto (fun k ↦ f (a k)) atTop (𝓝 (f z)) :=
        (f.continuous.tendsto z).comp htend
      have hftend' : Tendsto (fun k ↦ f (a k)) atTop (𝓝 (f origin)) := by
        simp [hfa]
      exact tendsto_nhds_unique hftend hftend'
    · exact hoff ⟨z.toBase.toPoint, hz⟩ ⟨basePt, basePt_notMem_seqPoint⟩
  exact (hconst x).trans (hconst y).symm

/-! ### Homeomorphism off the origin, countable metacompactness, and local path connectedness -/

/-- Off `origin`, `Space` is homeomorphic to `Base \ {⟨basePt⟩}`, because `seqSet` is already
closed in `Base \ {⟨basePt⟩}`. -/
noncomputable def complOriginHomeomorph :
    {x : Space // x ≠ origin} ≃ₜ {y : Base // y ≠ ⟨basePt⟩} where
  toFun x := ⟨x.val.toBase, fun h ↦ x.property (Space.ext h)⟩
  invFun y := ⟨⟨y.val⟩, fun h ↦ y.property (congrArg Space.toBase h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_toBase.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_def.mpr fun U hU ↦ ?_)
    obtain ⟨V, W, hV, hW, hUeq⟩ := isOpen_iff.mp hU
    rw [isOpen_induced_iff]
    refine ⟨V ∪ (W \ insert ⟨basePt⟩ seqSet),
      hV.union (hW.sdiff isClosed_insert_seqSet), ?_⟩
    ext ⟨y, hy⟩
    change y ∈ V ∪ (W \ insert ⟨basePt⟩ seqSet) ↔ y ∈ Space.mk ⁻¹' U
    rw [hUeq]
    simp only [mem_union, Set.mem_sdiff, mem_insert_iff, hy, false_or]

/-- `Space` is countably metacompact: the open complement of `{origin}` is homeomorphic to
`Base \ {⟨basePt⟩}` (countably metacompact) and its complement `{origin}` is finite. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let _ : T25Space Space := t25Space
  have hO : IsOpen ({origin}ᶜ : Set Space) := isOpen_compl_singleton
  have hcm : CountablyMetacompactSpace ({origin}ᶜ : Set Space) :=
    (Homeomorph.countablyMetacompactSpace_iff complOriginHomeomorph).mpr
      countablyMetacompactSpace_compl_basePt
  have hK : IsCountablyCompact ({origin}ᶜ : Set Space)ᶜ := by
    rw [compl_compl]
    exact isCompact_singleton.isCountablyCompact
  exact countablyMetacompactSpace_of_open_of_countablyCompact_compl hO hK

private theorem joinedIn_ball_sdiff_seq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {p : Niemytzki} (hp : dist p.toPlane (0, 2) < r) (hp_not : p ∉ seqNiemytzki) :
    JoinedIn ({q : Niemytzki | dist q.toPlane (0, 2) < r} \ seqNiemytzki)
      (Niemytzki.ofPlane (0, 2)) p := by
  let U : Set Niemytzki := {q : Niemytzki | dist q.toPlane (0, 2) < r} \ seqNiemytzki
  have hseg (a b : ℝ × ℝ) (ha : dist a (0, 2) < r) (hb : dist b (0, 2) < r)
      (havoid : ∀ t : unitInterval,
        Niemytzki.ofPlane ((1 - (t : ℝ)) • a + (t : ℝ) • b) ∉ seqNiemytzki) :
      JoinedIn U (Niemytzki.ofPlane a) (Niemytzki.ofPlane b) := by
    let γfun : unitInterval → ℝ × ℝ := fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
    have hball_t (t : unitInterval) : dist (γfun t) (0, 2) < r := by
      have hconv := convex_ball ((0 : ℝ), (2 : ℝ)) r
      exact hconv ha hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
    have hpos_t (t : unitInterval) : 0 < (γfun t).2 := by
      have hd : dist (γfun t).2 (2 : ℝ) < r :=
        (max_lt_iff.mp (by simpa [Prod.dist_eq] using hball_t t)).2
      rw [Real.dist_eq, abs_lt] at hd
      linarith [hd.1]
    have hcont : Continuous (fun t : unitInterval ↦ Niemytzki.ofPlane (γfun t)) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hγ : Continuous γfun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      exact (Niemytzki.continuousAt_ofPlane (hpos_t t)).comp hγ.continuousAt
    refine ⟨{
      toFun := fun t ↦ Niemytzki.ofPlane (γfun t)
      continuous_toFun := hcont
      source' := by simp [γfun]
      target' := by simp [γfun] }, fun t ↦ ?_⟩
    refine ⟨?_, havoid t⟩
    change dist (Niemytzki.ofPlane (γfun t)).toPlane (0, 2) < r
    rw [Niemytzki.toPlane_ofPlane (hpos_t t).le]
    exact hball_t t
  have hpeq : Niemytzki.ofPlane p.toPlane = p := Niemytzki.ofPlane_toPlane p
  rw [← hpeq]
  have h0 : dist ((0 : ℝ), (2 : ℝ)) (0, 2) < r := by simpa using hr0
  by_cases hcase : p.toPlane.2 ≠ 2 ∨ p.toPlane.1 ≤ 0
  · refine hseg (0, 2) p.toPlane h0 hp fun t ⟨n, hn⟩ ↦ ?_
    have hpos_y : 0 < ((1 - (t : ℝ)) • ((0 : ℝ), (2 : ℝ)) + (t : ℝ) • p.toPlane).2 := by
      have hd : dist ((1 - (t : ℝ)) • ((0 : ℝ), (2 : ℝ)) + (t : ℝ) • p.toPlane) (0, 2) < r :=
        convex_ball ((0 : ℝ), (2 : ℝ)) r h0 hp
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
      have hd2 : dist ((1 - (t : ℝ)) • ((0 : ℝ), (2 : ℝ)) + (t : ℝ) • p.toPlane).2 (2 : ℝ) < r :=
        (max_lt_iff.mp (by simpa [Prod.dist_eq] using hd)).2
      rw [Real.dist_eq, abs_lt] at hd2
      linarith [hd2.1]
    have h1 := congrArg (fun q : Niemytzki ↦ q.toPlane.1) hn
    have h2 := congrArg (fun q : Niemytzki ↦ q.toPlane.2) hn
    rw [seqPt, Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2)) (by norm_num),
      Niemytzki.toPlane_ofPlane hpos_y.le] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      zero_add] at h1 h2
    have hnpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rcases hcase with hy | hx
    · have ht0 : (t : ℝ) = 0 := by
        have : (t : ℝ) * (p.toPlane.2 - 2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy)
      rw [ht0, zero_mul] at h1
      linarith
    · have hle : (t : ℝ) * p.toPlane.1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos t.property.1 hx
      linarith
  · push Not at hcase
    obtain ⟨hy2, hxpos⟩ := hcase
    let mid : ℝ × ℝ := (0, 2 + r / 2)
    have hmid : dist mid (0, 2) < r := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have : 2 + r / 2 - 2 = r / 2 := by ring
      rw [this, abs_of_pos (half_pos hr0)]
      exact half_lt_self hr0
    have hseg1 : JoinedIn U (Niemytzki.ofPlane (0, 2)) (Niemytzki.ofPlane mid) := by
      refine hseg (0, 2) mid h0 hmid fun t ⟨n, hn⟩ ↦ ?_
      have hpos_y : 0 < ((1 - (t : ℝ)) • ((0 : ℝ), (2 : ℝ)) + (t : ℝ) • mid).2 := by
        simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have := t.property.1
        have := t.property.2
        nlinarith
      have h1 := congrArg (fun q : Niemytzki ↦ q.toPlane.1) hn
      rw [seqPt, Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2)) (by norm_num),
        Niemytzki.toPlane_ofPlane hpos_y.le] at h1
      simp only [mid, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero] at h1
      have hnpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hseg2 : JoinedIn U (Niemytzki.ofPlane mid) (Niemytzki.ofPlane p.toPlane) := by
      refine hseg mid p.toPlane hmid hp fun t ⟨n, hn⟩ ↦ ?_
      have hpos_y : 0 < ((1 - (t : ℝ)) • mid + (t : ℝ) • p.toPlane).2 := by
        simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy2]
        have := t.property.1
        have := t.property.2
        nlinarith
      have h2 := congrArg (fun q : Niemytzki ↦ q.toPlane.2) hn
      rw [seqPt, Niemytzki.toPlane_ofPlane (q := (1 / ((n : ℝ) + 2), 2)) (by norm_num),
        Niemytzki.toPlane_ofPlane hpos_y.le] at h2
      simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy2] at h2
      have ht1 : (t : ℝ) = 1 := by
        have : (1 - (t : ℝ)) * (r / 2) = 0 := by linarith
        have hsub0 : 1 - (t : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right (half_pos hr0).ne'
        linarith
      have hpt : ((1 - (t : ℝ)) • mid + (t : ℝ) • p.toPlane) = p.toPlane := by
        simp [ht1]
      rw [hpt, hpeq] at hn
      exact hp_not ⟨n, hn⟩
    exact hseg1.trans hseg2

private theorem exists_pathConnected_nhds_origin {O : Set Space} (hO : IsOpen O)
    (hxO : origin ∈ O) : ∃ P ∈ 𝓝 origin, IsPathConnected P ∧ P ⊆ O := by
  let _ : LocallyPathConnectedSpace BernsteinNiemytzkiCorkscrew.Space :=
    BernsteinNiemytzkiCorkscrew.locallyPathConnectedSpace
  obtain ⟨V₁, V₂, hV₁, hV₂, hOeq⟩ := isOpen_iff.mp hO
  let W : Set Base := V₁ ∪ V₂
  have hW_open : IsOpen W := hV₁.union hV₂
  have hbase_W : (⟨basePt⟩ : Base) ∈ W := by
    have hmem : (⟨basePt⟩ : Base) ∈ V₁ ∪ (V₂ \ seqSet) := hOeq ▸ hxO
    rcases hmem with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hW_sub : W \ seqSet ⊆ Space.mk ⁻¹' O := by
    rintro y ⟨h1 | h2, hnot⟩
    · exact hOeq ▸ Or.inl h1
    · exact hOeq ▸ Or.inr ⟨h2, hnot⟩
  let φ : Niemytzki → Base := copy attachOffSeq 0 ∘ gluing.chart 0
  have hφ_cont : Continuous φ := (closedEmbedding_chart 0 0).continuous
  have hbase_nhds : Niemytzki.ofPlane ⁻¹' (φ ⁻¹' W) ∈ 𝓝 ((0 : ℝ), (2 : ℝ)) :=
    (Niemytzki.continuousAt_ofPlane (by norm_num)).preimage_mem_nhds
      ((hW_open.preimage hφ_cont).mem_nhds (by simpa [φ, copy_chart_basePt] using hbase_W))
  obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.mem_nhds_iff.mp hbase_nhds
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let B_niem : Set Niemytzki := {p : Niemytzki | dist p.toPlane (0, 2) < r}
  have hB_open_niem : IsOpen B_niem :=
    isOpen_lt (Niemytzki.continuous_toPlane.dist continuous_const) continuous_const
  have hB_pos : ∀ p ∈ B_niem, 0 < p.toPlane.2 := by
    intro p hp
    have hd : dist p.toPlane.2 (2 : ℝ) < r :=
      (max_lt_iff.mp (by simpa [B_niem, Prod.dist_eq] using hp)).2
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hB_disjH : Disjoint B_niem gluing.H := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have hpos := hB_pos p hp
    rw [← hpx, Niemytzki.toPlane_axisPt] at hpos
    exact lt_irrefl 0 hpos
  have hB_disjK : Disjoint B_niem gluing.K := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have hpos := hB_pos p hp
    rw [← hpx, Niemytzki.toPlane_axisPt] at hpos
    exact lt_irrefl 0 hpos
  have hB_W : ∀ p ∈ B_niem, φ p ∈ W := by
    intro p hp
    have hd : dist p.toPlane (0, 2) < r₀ := lt_trans hp hr_lt_r₀
    have hmem : φ (Niemytzki.ofPlane p.toPlane) ∈ W := hr₀sub hd
    simpa [Niemytzki.ofPlane_toPlane] using hmem
  let B_T : Set BernsteinNiemytzkiCorkscrew.Space := gluing.chart 0 '' B_niem
  have hBT_open : IsOpen B_T := gluing.isOpen_chart_image hB_open_niem hB_disjH hB_disjK 0
  let C : Set Base := {y : Base | JoinedIn (W \ seqSet) ⟨basePt⟩ y}
  let A_r : Set Base := {y : Base | y ∈ seqSet ∧ dist y.toPoint.coord.toPlane (0, 2) < r}
  let W₀ : Set Base := C ∪ A_r
  have hBT_sub : B_T ⊆ copy attachOffSeq 0 ⁻¹' W₀ := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpseq : p ∈ seqNiemytzki
    · refine Or.inr ⟨?_, ?_⟩
      · obtain ⟨n, rfl⟩ := hpseq
        exact copy_chart_seqPt n
      · exact hp
    · refine Or.inl ?_
      have hjoin_n := joinedIn_ball_sdiff_seq hr_pos hr_lt_one hp hpseq
      have hjoin_b := hjoin_n.map hφ_cont.continuousOn
      have hsub : φ '' (B_niem \ seqNiemytzki) ⊆ W \ seqSet := by
        rintro _ ⟨q, ⟨hqB, hqnot⟩, rfl⟩
        refine ⟨hB_W q hqB, fun hqseq ↦ hqnot hqseq.2.2⟩
      have hres := hjoin_b.mono hsub
      change JoinedIn (W \ seqSet) ⟨basePt⟩ (φ p)
      simpa [φ, copy_chart_basePt] using hres
  have hW₀_open : IsOpen W₀ := by
    apply HewittCondensedBernsteinNiemytzki.isOpen_iff.mpr
    intro i
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    by_cases hi : i = 0
    · subst hi
      by_cases hwB : w ∈ B_T
      · exact mem_of_superset (hBT_open.mem_nhds hwB) hBT_sub
      · have hwC : copy attachOffSeq 0 w ∈ C := by
          rcases hw with hc | ha
          · exact hc
          · exfalso
            apply hwB
            cases w with
            | neg => exact ((pairsOffSeq 0).2.property ha.1).elim
            | pos => exact ((pairsOffSeq 0).1.property ha.1).elim
            | point k p =>
              obtain ⟨-, hl, hseq⟩ := ha.1
              change k = 0 at hl
              subst hl
              refine ⟨p, ha.2, ?_⟩
              change gluing.chart 0 p = DoubleJones.Space.point 0 p
              simp only [DoubleJones.Data.chart, DoubleJones.Space.point.injEq, and_true]
              exact slot_of_pos_snd 0 (hB_pos p ha.2)
        let E_T : Set BernsteinNiemytzkiCorkscrew.Space :=
          gluing.chart 0 '' insert (Niemytzki.ofPlane (0, 2)) seqNiemytzki
        have hET_cl : IsClosed E_T :=
          (gluing.closedEmbedding_chart 0).isClosedMap _ isClosed_insert_seqNiemytzki
        have hseq_sub_ET : copy attachOffSeq 0 ⁻¹' seqSet ⊆ E_T := by
          intro t ht
          cases t with
          | neg => exact ((pairsOffSeq 0).2.property ht).elim
          | pos => exact ((pairsOffSeq 0).1.property ht).elim
          | point k p =>
            obtain ⟨-, hl, n, hn⟩ := ht
            change k = 0 at hl
            subst hl
            refine ⟨seqPt n, mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
            change gluing.chart 0 (seqPt n) = DoubleJones.Space.point 0 p
            simp only [DoubleJones.Data.chart, seqPt_slot, DoubleJones.Space.point.injEq,
              true_and]
            exact hn
        have hw_notET : w ∉ E_T := by
          rintro ⟨p, rfl | ⟨n, rfl⟩, rfl⟩
          · apply hwB
            refine ⟨Niemytzki.ofPlane (0, 2), ?_, rfl⟩
            change dist (Niemytzki.ofPlane (0, 2)).toPlane (0, 2) < r
            rw [Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num), dist_self]
            exact hr_pos
          · exact hwC.target_mem.2 (copy_chart_seqPt n)
        have hopen_loc : IsOpen ((copy attachOffSeq 0 ⁻¹' W) \ E_T) :=
          (hW_open.preimage (continuous_copy 0)).sdiff hET_cl
        obtain ⟨V, ⟨hVnhds, hVpc⟩, hVsub⟩ :=
          (LocallyPathConnectedSpace.path_connected_basis w).mem_iff.mp
            (hopen_loc.mem_nhds ⟨hwC.target_mem.1, hw_notET⟩)
        refine mem_of_superset hVnhds fun z hz ↦ Or.inl ?_
        have hjoin := hVpc.joinedIn w (mem_of_mem_nhds hVnhds) z hz
        have hmap : JoinedIn (W \ seqSet) (copy attachOffSeq 0 w) (copy attachOffSeq 0 z) :=
          (hjoin.map (continuous_copy 0).continuousOn).mono
            (image_subset_iff.mpr fun u hu ↦
              ⟨(hVsub hu).1, fun huseq ↦ (hVsub hu).2 (hseq_sub_ET huseq)⟩)
        exact hwC.trans hmap
    · have hwC : copy attachOffSeq i w ∈ C := by
        rcases hw with hc | ha
        · exact hc
        · exact (copy_avoid_seqSet hi w ha.1).elim
      have hwW : copy attachOffSeq i w ∈ W := hwC.target_mem.1
      obtain ⟨V, ⟨hVnhds, hVpc⟩, hVW⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis w).mem_iff.mp
          ((hW_open.preimage (continuous_copy i)).mem_nhds hwW)
      refine mem_of_superset hVnhds fun z hz ↦ Or.inl ?_
      have hjoin := hVpc.joinedIn w (mem_of_mem_nhds hVnhds) z hz
      have hmap : JoinedIn (W \ seqSet) (copy attachOffSeq i w) (copy attachOffSeq i z) :=
        (hjoin.map (continuous_copy i).continuousOn).mono
          (image_subset_iff.mpr fun u hu ↦ ⟨hVW hu, copy_avoid_seqSet hi u⟩)
      exact hwC.trans hmap
  have hW₀_diff : W₀ \ seqSet = C := by
    ext y
    constructor
    · rintro ⟨hc | ha, hnot⟩
      · exact hc
      · exact (hnot ha.1).elim
    · intro hc
      exact ⟨Or.inl hc, hc.target_mem.2⟩
  have hC_open : IsOpen (Space.mk '' C) := by
    refine ⟨∅, W₀, isOpen_empty, hW₀_open, ?_⟩
    ext y
    simp [hW₀_diff]
  have horigin_C : origin ∈ Space.mk '' C :=
    ⟨⟨basePt⟩, JoinedIn.refl ⟨hbase_W, basePt_notMem_seqSet⟩, rfl⟩
  have hC_pc : IsPathConnected (Space.mk '' C) := by
    refine ⟨origin, horigin_C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ⟩ := hy
    have hcont_mk : Continuous (fun t : unitInterval ↦ Space.mk (γ t)) := by
      refine continuous_def.mpr fun S hS ↦ ?_
      obtain ⟨A₁, A₂, hA₁, hA₂, hSeq⟩ := isOpen_iff.mp hS
      have heq : (fun t : unitInterval ↦ Space.mk (γ t)) ⁻¹' S = γ ⁻¹' (A₁ ∪ A₂) := by
        ext t
        change γ t ∈ Space.mk ⁻¹' S ↔ γ t ∈ A₁ ∪ A₂
        rw [hSeq]
        have hnot : γ t ∉ seqSet := (hγ t).2
        simp only [mem_union, Set.mem_sdiff, hnot, not_false_eq_true, and_true]
      rw [heq]
      exact (hA₁.union hA₂).preimage γ.continuous
    let δ : Path origin (Space.mk y) :=
      { toFun := fun t ↦ Space.mk (γ t)
        continuous_toFun := hcont_mk
        source' := by simp [origin]
        target' := by simp }
    refine ⟨δ, fun t ↦ ⟨γ t, ?_, rfl⟩⟩
    let γt : Path (⟨basePt⟩ : Base) (γ t) :=
      { toFun := fun s ↦ γ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
          (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
        continuous_toFun := γ.continuous.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := by simp
        target' := by simp }
    exact ⟨γt, fun s ↦ hγ _⟩
  refine ⟨Space.mk '' C, hC_open.mem_nhds horigin_C, hC_pc, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hW_sub hy.target_mem

/-- `Space` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Space := by
  let _ : T25Space Space := t25Space
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  by_cases hx0 : x ≠ origin
  · have hcompl_lpc : LocallyPathConnectedSpace {z : Base // z ≠ ⟨basePt⟩} :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
    let _ : LocallyPathConnectedSpace {z : Space // z ≠ origin} :=
      complOriginHomeomorph.symm.locallyPathConnectedSpace
    let x' : {z : Space // z ≠ origin} := ⟨x, hx0⟩
    have hO' : Subtype.val ⁻¹' O ∈ 𝓝 x' :=
      (hO.preimage continuous_subtype_val).mem_nhds hxO
    obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis x').mem_iff.mp hO'
    have hval_open : IsOpenEmbedding (Subtype.val : {z : Space // z ≠ origin} → Space) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' V, hval_open.isOpenMap.image_mem_nhds hVnhds,
      hVpc.image continuous_subtype_val, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hOU (hVO hz)
  · push Not at hx0
    subst hx0
    obtain ⟨P, hPnhds, hPpc, hPO⟩ := exists_pathConnected_nhds_origin hO hxO
    exact ⟨P, hPnhds, hPpc, hPO.trans hOU⟩

end TopologyByExample.KModifiedHewittCorkscrew
