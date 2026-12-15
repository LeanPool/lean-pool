/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.WithTopology
public import LeanPool.TopologyByExample.Operators.ProductTransfers
public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.OnePointCompletelyNormal

/-!
# The compact uncountable star (one-point compactification of uncountably many half-open intervals)

`TopologyByExample.CompactUncountableStar` is the Alexandroff one-point compactification of
`WithTopology ℝ ⊥ × Set.Ico (0 : ℝ) 1`, the disjoint union of continuum-many copies of `[0, 1)`.

It is a compact Hausdorff, completely normal, arc-connected, locally arc-connected space that is
not perfectly normal (the point at infinity is closed but not a $G_\delta$ set).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OnePoint

namespace TopologyByExample

/-- The locally compact metrizable base: continuum-many disjoint copies of `[0, 1)`. -/
abbrev UncountableHalfOpenIntervals : Type := WithTopology ℝ ⊥ × Set.Ico (0 : ℝ) 1

/-- The compact uncountable star: one-point compactification of continuum-many copies of
`[0, 1)`. -/
abbrev CompactUncountableStar : Type := OnePoint UncountableHalfOpenIntervals

namespace CompactUncountableStar

private instance discreteLeft : DiscreteTopology (WithTopology ℝ ⊥) :=
  ⟨rfl⟩

private theorem convex_lt_one {t u v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : u < 1) (hv : v < 1) :
    (1 - t) * u + t * v < 1 := by
  by_cases h0 : t = 0
  · subst h0; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have h1 : (1 - t) * u ≤ 1 - t := by nlinarith
    have h2 : t * v < t := by nlinarith
    linarith

private instance weaklyLocallyCompactIco : WeaklyLocallyCompactSpace (Set.Ico (0 : ℝ) 1) where
  exists_compact_mem_nhds x := by
    have hxb : x.val < (x.val + 1) / 2 := by linarith [x.property.2]
    have hb1 : (x.val + 1) / 2 < 1 := by linarith [x.property.2]
    let K : Set (Set.Ico (0 : ℝ) 1) := { y | y.val ≤ (x.val + 1) / 2 }
    have hKcomp : IsCompact K := by
      have himg : Subtype.val '' K = Icc (0 : ℝ) ((x.val + 1) / 2) := by
        ext r
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property.1, hy⟩
        · rintro ⟨h0, hrb⟩
          exact ⟨⟨r, h0, hrb.trans_lt hb1⟩, hrb, rfl⟩
      rw [IsInducing.subtypeVal.isCompact_iff, himg]
      exact isCompact_Icc
    have hKnhds : K ∈ 𝓝 x := by
      have hopen : IsOpen { y : Set.Ico (0 : ℝ) 1 | y.val < (x.val + 1) / 2 } :=
        isOpen_lt continuous_subtype_val continuous_const
      exact Filter.mem_of_superset (hopen.mem_nhds hxb) fun y (hy : y.val < _) ↦ le_of_lt hy
    exact ⟨K, hKcomp, hKnhds⟩

private instance locallyCompactBase : WeaklyLocallyCompactSpace UncountableHalfOpenIntervals :=
  inferInstance

/-- `CompactUncountableStar` is nonempty. -/
theorem nonempty : Nonempty CompactUncountableStar := ⟨∞⟩

/-- `CompactUncountableStar` is nontrivial. -/
theorem nontrivial : Nontrivial CompactUncountableStar :=
  ⟨⟨∞, OnePoint.some ((WithTopology.equiv ℝ ⊥).symm 0, ⟨0, le_rfl, zero_lt_one⟩),
    (OnePoint.coe_ne_infty _).symm⟩⟩

/-- `CompactUncountableStar` is compact. -/
theorem compactSpace : CompactSpace CompactUncountableStar := inferInstance

/-- `CompactUncountableStar` is Hausdorff. -/
theorem t2Space : T2Space CompactUncountableStar := inferInstance

/-- `CompactUncountableStar` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace CompactUncountableStar := by
  have : CompletelyNormalSpace UncountableHalfOpenIntervals :=
    completelyNormalSpace_prod_iff_of_discreteTopology_left.2 inferInstance
  exact completelyNormalSpace_onePoint

/-- `CompactUncountableStar` is not perfectly normal: `{∞}` is closed but not $G_\delta$. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace CompactUncountableStar := by
  intro hPN
  have hgdelta : IsGδ ({∞} : Set CompactUncountableStar) := isClosed_singleton.isGδ
  obtain ⟨U, hUo, hUeq⟩ := hgdelta.eq_iInter_nat
  have hfin : ∀ n : ℕ, (Prod.fst '' ((↑) ⁻¹' (U n)ᶜ : Set UncountableHalfOpenIntervals)).Finite :=
    fun n ↦ by
      have hKcomp : IsCompact (((↑) : UncountableHalfOpenIntervals → CompactUncountableStar) ⁻¹'
          (U n)ᶜ) := by
        have hinf : (∞ : CompactUncountableStar) ∈ U n := by
          have : (∞ : CompactUncountableStar) ∈ ⋂ m, U m := hUeq ▸ mem_singleton ∞
          exact mem_iInter.1 this n
        exact ((OnePoint.isOpen_iff_of_mem hinf).1 (hUo n)).2
      exact (hKcomp.image continuous_fst).finite_of_discrete
  let bad : Set (WithTopology ℝ ⊥) :=
    ⋃ n : ℕ, Prod.fst '' ((↑) ⁻¹' (U n)ᶜ : Set UncountableHalfOpenIntervals)
  have hbad_ct : bad.Countable := countable_iUnion fun n ↦ (hfin n).countable
  have hunc : ¬(univ : Set (WithTopology ℝ ⊥)).Countable := by
    intro hct
    have hctR : (univ : Set ℝ).Countable := by
      have heq : (univ : Set ℝ) = (WithTopology.equiv ℝ ⊥) '' (univ : Set (WithTopology ℝ ⊥)) := by
        rw [image_univ, Equiv.range_eq_univ]
      rw [heq]
      exact hct.image _
    have : Countable ℝ := countable_univ_iff.1 hctR
    exact Cardinal.aleph0_lt_continuum.not_ge (Cardinal.mk_real ▸ Cardinal.mk_le_aleph0)
  obtain ⟨r, hr⟩ : ∃ r : WithTopology ℝ ⊥, r ∉ bad := by
    by_contra hall
    push Not at hall
    exact hunc (hbad_ct.mono fun x _ ↦ hall x)
  let p : CompactUncountableStar := ↑(r, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1))
  have hpU : p ∈ ⋂ n, U n := by
    refine mem_iInter.2 fun n ↦ ?_
    by_contra hpUn
    exact hr (mem_iUnion.2 ⟨n, (r, ⟨0, le_rfl, zero_lt_one⟩), hpUn, rfl⟩)
  rw [← hUeq] at hpU
  exact OnePoint.coe_ne_infty _ hpU

/-- For any compact `K ⊆ UncountableHalfOpenIntervals` and spike `r`, there is `c ∈ (0, 1)` above
every height of `K` on spike `r`. -/
private theorem exists_upper_bound_on_spike {K : Set UncountableHalfOpenIntervals}
    (hK : IsCompact K) (r : WithTopology ℝ ⊥) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ u : Set.Ico (0 : ℝ) 1, (r, u) ∈ K → u.val < c := by
  let S : Set ℝ := (fun p : UncountableHalfOpenIntervals ↦ p.2.val) ''
    (K ∩ ({r} ×ˢ (univ : Set (Set.Ico (0 : ℝ) 1))))
  have hScomp : IsCompact S := by
    have hcl : IsClosed (({r} : Set (WithTopology ℝ ⊥)) ×ˢ (univ : Set (Set.Ico (0 : ℝ) 1))) :=
      (isClosed_discrete {r}).prod isClosed_univ
    exact (hK.inter_right hcl).image (continuous_subtype_val.comp continuous_snd)
  rcases S.eq_empty_or_nonempty with hSemp | hSne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun u hu ↦ ?_⟩
    have hmem : u.val ∈ S := ⟨(r, u), ⟨hu, rfl, trivial⟩, rfl⟩
    rw [hSemp] at hmem
    exact hmem.elim
  · obtain ⟨m, hmS, hmmax⟩ := hScomp.exists_isMaxOn hSne continuousOn_id
    obtain ⟨⟨r', u'⟩, ⟨-, -, -⟩, rfl⟩ := hmS
    refine ⟨(u'.val + 1) / 2, by linarith [u'.property.1], by linarith [u'.property.2],
      fun u hu ↦ ?_⟩
    have hmem : u.val ∈ S := ⟨(r, u), ⟨hu, rfl, trivial⟩, rfl⟩
    have hle : u.val ≤ u'.val := hmmax hmem
    linarith [u'.property.2]

/-- The radial injective path from `↑(r, u)` to `∞` along spike `r`. -/
private def radialPath (r : WithTopology ℝ ⊥) (u : Set.Ico (0 : ℝ) 1) :
    Path (↑(r, u) : CompactUncountableStar) ∞ where
  toFun := fun t ↦
    if h : t.val < 1 then
      ↑(r, (⟨(1 - t.val) * u.val + t.val,
        by nlinarith [t.property.1, t.property.2, u.property.1],
        by nlinarith [t.property.1, u.property.2]⟩ : Set.Ico (0 : ℝ) 1))
    else ∞
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht₀ : t₀.val < 1
    · let f : unitInterval → UncountableHalfOpenIntervals := fun t ↦
        (r, ⟨min ((1 - t.val) * u.val + t.val) ((1 + ((1 - t₀.val) * u.val + t₀.val)) / 2),
          le_min (by nlinarith [t.property.1, t.property.2, u.property.1])
            (by nlinarith [t₀.property.1, t₀.property.2, u.property.1]),
          (min_le_right _ _).trans_lt (by nlinarith [t₀.property.1, u.property.2])⟩)
      have hf_cont : Continuous (fun t ↦ (↑(f t) : CompactUncountableStar)) := by
        refine OnePoint.continuous_coe.comp (continuous_const.prodMk (Continuous.subtype_mk ?_ _))
        exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val).min continuous_const
      have hlt_mid : (1 - t₀.val) * u.val + t₀.val <
          (1 + ((1 - t₀.val) * u.val + t₀.val)) / 2 := by
        nlinarith [t₀.property.1, u.property.2]
      have hopen : IsOpen { t : unitInterval | t.val < 1 ∧
          (1 - t.val) * u.val + t.val < (1 + ((1 - t₀.val) * u.val + t₀.val)) / 2 } :=
        (isOpen_lt continuous_subtype_val continuous_const).inter
          (isOpen_lt (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            continuous_subtype_val) continuous_const)
      refine (hf_cont.continuousAt (x := t₀)).congr ?_
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨ht₀, hlt_mid⟩) fun t ⟨ht1, htmid⟩ ↦ ?_
      change (↑(f t) : CompactUncountableStar) = (if h : t.val < 1 then _ else ∞)
      rw [dite_eq_left ht1]
      exact congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (min_eq_left htmid.le)))
    · have ht₀1 : t₀.val = 1 := le_antisymm t₀.property.2 (not_lt.1 ht₀)
      have hval : (if h : t₀.val < 1 then
          (↑(r, (⟨(1 - t₀.val) * u.val + t₀.val,
            by nlinarith [t₀.property.1, t₀.property.2, u.property.1],
            by nlinarith [t₀.property.1, u.property.2]⟩ : Set.Ico (0 : ℝ) 1)) :
              CompactUncountableStar)
          else ∞) = ∞ := dite_eq_right ht₀
      rw [ContinuousAt, hval, Filter.tendsto_def]
      intro W hW
      obtain ⟨W₀, hW₀W, hW₀o, hinfW₀⟩ := mem_nhds_iff.1 hW
      let K : Set UncountableHalfOpenIntervals :=
        (((↑) : UncountableHalfOpenIntervals → CompactUncountableStar) ⁻¹' W₀)ᶜ
      have hKc : IsCompact K := ((OnePoint.isOpen_iff_of_mem hinfW₀).1 hW₀o).2
      obtain ⟨c, -, hc1, hcK⟩ := exists_upper_bound_on_spike hKc r
      have hopen : IsOpen { t : unitInterval | c < (1 - t.val) * u.val + t.val } :=
        isOpen_lt continuous_const
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            continuous_subtype_val)
      have ht₀mem : t₀ ∈ { t : unitInterval | c < (1 - t.val) * u.val + t.val } := by
        change c < (1 - t₀.val) * u.val + t₀.val
        rw [ht₀1]; linarith
      refine Filter.mem_of_superset (hopen.mem_nhds ht₀mem) fun t ht ↦ hW₀W ?_
      change (if h : t.val < 1 then _ else ∞) ∈ W₀
      split_ifs with hlt
      · by_contra hnotW₀
        have hltc := hcK _ hnotW₀
        change (1 - t.val) * u.val + t.val < c at hltc
        exact lt_asymm ht hltc
      · exact hinfW₀
  source' := by
    have h0 : (0 : unitInterval).val < 1 := by norm_num
    rw [dite_eq_left h0]
    exact congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp)))
  target' := by
    have h1 : ¬((1 : unitInterval).val < 1) := by norm_num
    rw [dite_eq_right h1]

private theorem radialPath_injective (r : WithTopology ℝ ⊥) (u : Set.Ico (0 : ℝ) 1) :
    Function.Injective (radialPath r u) := by
  intro t₁ t₂ heq
  change (if h : t₁.val < 1 then _ else ∞) = (if h : t₂.val < 1 then _ else ∞) at heq
  split_ifs at heq with h1 h2 h2
  · have hpair := OnePoint.coe_injective heq
    have hval := congrArg (fun p : UncountableHalfOpenIntervals ↦ p.2.val) hpair
    dsimp only at hval
    have hdiff : (t₁.val - t₂.val) * (1 - u.val) = 0 := by linarith
    rcases mul_eq_zero.1 hdiff with ht | hu
    · exact Subtype.ext (by linarith)
    · linarith [u.property.2]
  · exact (OnePoint.coe_ne_infty _ heq).elim
  · exact (OnePoint.coe_ne_infty _ heq.symm).elim
  · exact Subtype.ext ((le_antisymm t₁.property.2 (not_lt.1 h1)).trans
      (le_antisymm t₂.property.2 (not_lt.1 h2)).symm)

private theorem radialPath_mem_spike {r : WithTopology ℝ ⊥} {u : Set.Ico (0 : ℝ) 1}
    (t : unitInterval) :
    radialPath r u t = ∞ ∨ ∃ v : Set.Ico (0 : ℝ) 1,
      u.val ≤ v.val ∧ radialPath r u t = ↑(r, v) := by
  by_cases hlt : t.val < 1
  · refine Or.inr ⟨⟨(1 - t.val) * u.val + t.val,
      by nlinarith [t.property.1, t.property.2, u.property.1],
      by nlinarith [t.property.1, u.property.2]⟩,
      by nlinarith [t.property.1, u.property.2], ?_⟩
    change (if h : t.val < 1 then _ else ∞) = _
    rw [dite_eq_left hlt]
  · refine Or.inl ?_
    change (if h : t.val < 1 then _ else ∞) = ∞
    rw [dite_eq_right hlt]

/-- `CompactUncountableStar` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace CompactUncountableStar := by
  refine ⟨fun x y hxy ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact (hxy rfl).elim
    | coe q =>
      exact ⟨(radialPath q.1 q.2).symm,
        (radialPath_injective q.1 q.2).comp unitInterval.symm_bijective.injective⟩
  | coe p =>
    induction y using OnePoint.rec with
    | infty =>
      exact ⟨radialPath p.1 p.2, radialPath_injective p.1 p.2⟩
    | coe q =>
      by_cases hr : p.1 = q.1
      · rcases p with ⟨r, u⟩
        rcases q with ⟨r', v⟩
        dsimp only at hr
        subst hr
        have huv : u.val ≠ v.val := fun h ↦ hxy (by congr 1; exact Prod.ext rfl (Subtype.ext h))
        let seg : Path (↑(r, u) : CompactUncountableStar) ↑(r, v) :=
          { toFun := fun t ↦ ↑(r, (⟨(1 - t.val) * u.val + t.val * v.val,
              by nlinarith [t.property.1, t.property.2, u.property.1, v.property.1],
              convex_lt_one t.property.1 t.property.2 u.property.2 v.property.2⟩ :
                Set.Ico (0 : ℝ) 1))
            continuous_toFun := OnePoint.continuous_coe.comp
              (continuous_const.prodMk (Continuous.subtype_mk
                (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const)) _))
            source' := congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp)))
            target' := congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp))) }
        refine ⟨seg, fun t₁ t₂ heq ↦ ?_⟩
        have hval := congrArg (fun p : UncountableHalfOpenIntervals ↦ p.2.val)
          (OnePoint.coe_injective heq)
        dsimp only at hval
        have hdiff : (t₁.val - t₂.val) * (v.val - u.val) = 0 := by linarith
        rcases mul_eq_zero.1 hdiff with ht | hvu
        · exact Subtype.ext (by linarith)
        · exact (huv (by linarith)).elim
      · let a := radialPath p.1 p.2
        let b := (radialPath q.1 q.2).symm
        have ha : Function.Injective a := radialPath_injective p.1 p.2
        have hb : Function.Injective b :=
          (radialPath_injective q.1 q.2).comp unitInterval.symm_bijective.injective
        refine ⟨a.trans b, injective_path_trans a b ha hb fun s t hst ↦ ?_⟩
        rcases radialPath_mem_spike (r := p.1) (u := p.2) s with hs | ⟨u', -, hs⟩
        · have hs1 : s = 1 := ha (hs.trans a.target.symm)
          have ht0 : t = 0 := hb ((hst.symm.trans hs).trans b.source.symm)
          exact ⟨hs1, ht0⟩
        · rcases radialPath_mem_spike (r := q.1) (u := q.2) (unitInterval.symm t) with
              ht | ⟨v', -, ht⟩
          · exfalso
            change a s = b t at hst
            have h1 : (↑(p.1, u') : CompactUncountableStar) = ∞ := hs.symm.trans (hst.trans ht)
            exact OnePoint.coe_ne_infty _ h1
          · exfalso
            change a s = b t at hst
            have h1 : (↑(p.1, u') : CompactUncountableStar) = ↑(q.1, v') :=
              hs.symm.trans (hst.trans ht)
            have hpair : (p.1, u') = (q.1, v') :=
              OnePoint.coe_injective (a₁ := (p.1, u')) (a₂ := (q.1, v')) h1
            exact hr (by simpa using congrArg Prod.fst hpair)

/-- Every open neighbourhood of `∞` contains an open arc-connected neighbourhood of `∞`. -/
private theorem exists_arcConnected_nbhd_infty {U : Set CompactUncountableStar}
    (hUo : IsOpen U) (hzU : ∞ ∈ U) :
    ∃ V, IsOpen V ∧ ∞ ∈ V ∧ V ⊆ U ∧ ArcConnectedSpace V := by
  classical
  let K : Set UncountableHalfOpenIntervals :=
    (((↑) : UncountableHalfOpenIntervals → CompactUncountableStar) ⁻¹' U)ᶜ
  have hKc : IsCompact K := ((OnePoint.isOpen_iff_of_mem hzU).1 hUo).2
  have hKU : Kᶜ ⊆ ((↑) : UncountableHalfOpenIntervals → CompactUncountableStar) ⁻¹' U :=
    fun _ h ↦ not_not.1 h
  let F : Set (WithTopology ℝ ⊥) := Prod.fst '' K
  have hFfin : F.Finite := (hKc.image continuous_fst).finite_of_discrete
  have hbound : ∀ r : WithTopology ℝ ⊥, ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ u : Set.Ico (0 : ℝ) 1, (r, u) ∈ K → u.val < c :=
    fun r ↦ exists_upper_bound_on_spike hKc r
  choose c hc0 hc1 hcK using hbound
  let L : Set UncountableHalfOpenIntervals :=
    ⋃ r ∈ F, ({r} : Set (WithTopology ℝ ⊥)) ×ˢ { u : Set.Ico (0 : ℝ) 1 | u.val ≤ c r }
  have hLcomp : IsCompact L := by
    refine hFfin.isCompact_biUnion fun r _ ↦ isCompact_singleton.prod ?_
    have himg : Subtype.val '' { u : Set.Ico (0 : ℝ) 1 | u.val ≤ c r } = Icc (0 : ℝ) (c r) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.property.1, hu⟩
      · rintro ⟨h0, hxc⟩
        exact ⟨⟨x, h0, hxc.trans_lt (hc1 r)⟩, hxc, rfl⟩
    rw [IsInducing.subtypeVal.isCompact_iff, himg]
    exact isCompact_Icc
  let V : Set CompactUncountableStar := ((↑) '' L)ᶜ
  have hVo : IsOpen V := (OnePoint.isClosed_image_coe.2 ⟨hLcomp.isClosed, hLcomp⟩).isOpen_compl
  have hinfV : ∞ ∈ V := OnePoint.infty_notMem_image_coe
  have hVU : V ⊆ U := by
    intro w hw
    induction w using OnePoint.rec with
    | infty => exact hzU
    | coe p =>
      refine hKU fun hpK ↦ hw ⟨p, ?_, rfl⟩
      exact mem_biUnion (mem_image_of_mem Prod.fst hpK) ⟨rfl, (hcK p.1 p.2 hpK).le⟩
  have hmemV : ∀ (r : WithTopology ℝ ⊥) (u : Set.Ico (0 : ℝ) 1),
      (↑(r, u) : CompactUncountableStar) ∈ V ↔ r ∈ F → c r < u.val := by
    intro r u
    constructor
    · intro hV hrF
      by_contra hle
      exact hV ⟨(r, u), mem_biUnion hrF ⟨rfl, not_lt.1 hle⟩, rfl⟩
    · rintro h ⟨p, hpL, hpeq⟩
      have heq : p = (r, u) := OnePoint.coe_injective hpeq
      subst heq
      obtain ⟨r', hr'F, hr'eq, hle⟩ := mem_iUnion₂.1 hpL
      have hr' : r = r' := hr'eq
      subst hr'
      exact (h hr'F).not_ge hle
  refine ⟨V, hVo, hinfV, hVU, ⟨fun a b hab ↦ ?_⟩⟩
  have lift : ∀ {x y : V} (p : Path x.val y.val), Function.Injective p →
      (∀ t, p t ∈ V) → ∃ q : Path x y, Function.Injective q := fun p hp hmem ↦
    ⟨{ toFun := fun t ↦ ⟨p t, hmem t⟩
       continuous_toFun := p.continuous.subtype_mk _
       source' := Subtype.ext p.source
       target' := Subtype.ext p.target },
     fun _ _ h ↦ hp (congrArg Subtype.val h)⟩
  have hrad_mem : ∀ (r : WithTopology ℝ ⊥) (u : Set.Ico (0 : ℝ) 1),
      (↑(r, u) : CompactUncountableStar) ∈ V → ∀ t : unitInterval, radialPath r u t ∈ V := by
    intro r u huV t
    rcases radialPath_mem_spike (r := r) (u := u) t with hinf | ⟨v, huv, hv⟩
    · rw [hinf]; exact hinfV
    · rw [hv, hmemV]
      intro hrF
      exact ((hmemV r u).1 huV hrF).trans_le huv
  rcases a with ⟨xa, hxaV⟩
  rcases b with ⟨xb, hxbV⟩
  induction xa using OnePoint.rec with
  | infty =>
    induction xb using OnePoint.rec with
    | infty => exact (hab rfl).elim
    | coe q =>
      exact lift (radialPath q.1 q.2).symm
        ((radialPath_injective q.1 q.2).comp unitInterval.symm_bijective.injective)
        (fun t ↦ hrad_mem q.1 q.2 hxbV (unitInterval.symm t))
  | coe p =>
    induction xb using OnePoint.rec with
    | infty =>
      exact lift (radialPath p.1 p.2) (radialPath_injective p.1 p.2)
        (hrad_mem p.1 p.2 hxaV)
    | coe q =>
      by_cases hr : p.1 = q.1
      · rcases p with ⟨r, u⟩
        rcases q with ⟨r', v⟩
        dsimp only at hr
        subst hr
        have huv : u.val ≠ v.val := fun h ↦ hab (Subtype.ext
          (congrArg OnePoint.some (Prod.ext rfl (Subtype.ext h))))
        let seg : Path (↑(r, u) : CompactUncountableStar) ↑(r, v) :=
          { toFun := fun t ↦ ↑(r, (⟨(1 - t.val) * u.val + t.val * v.val,
              by nlinarith [t.property.1, t.property.2, u.property.1, v.property.1],
              convex_lt_one t.property.1 t.property.2 u.property.2 v.property.2⟩ :
                Set.Ico (0 : ℝ) 1))
            continuous_toFun := OnePoint.continuous_coe.comp
              (continuous_const.prodMk (Continuous.subtype_mk
                (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const)) _))
            source' := congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp)))
            target' := congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp))) }
        refine lift seg (fun t₁ t₂ heq ↦ ?_) (fun t ↦ ?_)
        · have hval := congrArg (fun p : UncountableHalfOpenIntervals ↦ p.2.val)
            (OnePoint.coe_injective heq)
          dsimp only at hval
          have hdiff : (t₁.val - t₂.val) * (v.val - u.val) = 0 := by linarith
          rcases mul_eq_zero.1 hdiff with ht | hvu
          · exact Subtype.ext (by linarith)
          · exact (huv (by linarith)).elim
        · refine (hmemV r _).2 fun hrF ↦ ?_
          have hu' : c r < u.val := (hmemV r u).1 hxaV hrF
          have hv' : c r < v.val := (hmemV r v).1 hxbV hrF
          change c r < (1 - t.val) * u.val + t.val * v.val
          by_cases ht0 : t.val = 0
          · rw [ht0]; linarith
          · have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
            have h1 : (1 - t.val) * c r ≤ (1 - t.val) * u.val := by nlinarith [t.property.2]
            have h2 : t.val * c r < t.val * v.val := by nlinarith
            linarith
      · let pa := radialPath p.1 p.2
        let pb := (radialPath q.1 q.2).symm
        have hpa : Function.Injective pa := radialPath_injective p.1 p.2
        have hpb : Function.Injective pb :=
          (radialPath_injective q.1 q.2).comp unitInterval.symm_bijective.injective
        refine lift (pa.trans pb) (injective_path_trans pa pb hpa hpb fun s t hst ↦ ?_)
          (fun t ↦ ?_)
        · rcases radialPath_mem_spike (r := p.1) (u := p.2) s with hs | ⟨u', -, hs⟩
          · exact ⟨hpa (hs.trans pa.target.symm), hpb ((hst.symm.trans hs).trans pb.source.symm)⟩
          · rcases radialPath_mem_spike (r := q.1) (u := q.2) (unitInterval.symm t) with
                ht | ⟨v', -, ht⟩
            · exact (OnePoint.coe_ne_infty _ (hs.symm.trans (hst.trans ht))).elim
            · have hpair : (p.1, u') = (q.1, v') :=
                OnePoint.coe_injective (a₁ := (p.1, u')) (a₂ := (q.1, v'))
                  (hs.symm.trans (hst.trans ht))
              exact (hr (by simpa using congrArg Prod.fst hpair)).elim
        · by_cases ht : (t : ℝ) ≤ 1 / 2
          · rw [Path.trans_apply, dite_eq_left ht]
            exact hrad_mem p.1 p.2 hxaV _
          · rw [Path.trans_apply, dite_eq_right ht]
            exact hrad_mem q.1 q.2 hxbV _

/-- Every open neighbourhood of a finite point contains an open arc-connected neighbourhood. -/
private theorem exists_arcConnected_nbhd_coe {p : UncountableHalfOpenIntervals}
    {U : Set CompactUncountableStar} (hUo : IsOpen U) (hzU : (↑p : CompactUncountableStar) ∈ U) :
    ∃ V, IsOpen V ∧ (↑p : CompactUncountableStar) ∈ V ∧ V ⊆ U ∧ ArcConnectedSpace V := by
  rcases p with ⟨r, u⟩
  have hpre : IsOpen (((↑) : UncountableHalfOpenIntervals → CompactUncountableStar) ⁻¹' U) :=
    hUo.preimage OnePoint.continuous_coe
  have hspike_open : IsOpen { v : Set.Ico (0 : ℝ) 1 | (↑(r, v) : CompactUncountableStar) ∈ U } :=
    hpre.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hspike_open u hzU
  let W : Set (Set.Ico (0 : ℝ) 1) := { v | |v.val - u.val| < δ }
  have hWo : IsOpen W := isOpen_lt
    (continuous_abs.comp (continuous_subtype_val.sub continuous_const)) continuous_const
  let V : Set CompactUncountableStar := (↑) '' (({r} : Set (WithTopology ℝ ⊥)) ×ˢ W)
  have hVo : IsOpen V :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_discrete {r}).prod hWo)
  have hpV : (↑(r, u) : CompactUncountableStar) ∈ V := ⟨(r, u), ⟨rfl, by simp [W, hδpos]⟩, rfl⟩
  have hVU : V ⊆ U := by
    rintro _ ⟨⟨r', v⟩, ⟨hr', hvW⟩, rfl⟩
    have heq : r' = r := hr'
    subst heq
    exact hδsub hvW
  refine ⟨V, hVo, hpV, hVU, ⟨fun a b hab ↦ ?_⟩⟩
  obtain ⟨⟨ra, va⟩, ⟨hra, hvaW⟩, hqa⟩ := a.property
  obtain ⟨⟨rb, vb⟩, ⟨hrb, hvbW⟩, hqb⟩ := b.property
  have hra' : ra = r := hra
  have hrb' : rb = r := hrb
  have hqa' : (↑(r, va) : CompactUncountableStar) = a.val := hra' ▸ hqa
  have hqb' : (↑(r, vb) : CompactUncountableStar) = b.val := hrb' ▸ hqb
  have hvne : va.val ≠ vb.val := fun h ↦ hab (Subtype.ext (hqa'.symm.trans (by
    rw [← hqb']; exact congrArg OnePoint.some (Prod.ext rfl (Subtype.ext h)))))
  have hseg_mem : ∀ t : unitInterval,
      ((↑(r, (⟨(1 - t.val) * va.val + t.val * vb.val,
        by nlinarith [t.property.1, t.property.2, va.property.1, vb.property.1],
        convex_lt_one t.property.1 t.property.2 va.property.2 vb.property.2⟩ :
          Set.Ico (0 : ℝ) 1)) : CompactUncountableStar)) ∈ V := fun t ↦ by
    refine ⟨(r, _), ⟨rfl, ?_⟩, rfl⟩
    change |(1 - t.val) * va.val + t.val * vb.val - u.val| < δ
    have ha' := abs_lt.1 (show |va.val - u.val| < δ from hvaW)
    have hb' := abs_lt.1 (show |vb.val - u.val| < δ from hvbW)
    rw [abs_lt]
    constructor
    · by_cases ht0 : t.val = 0
      · rw [ht0]; linarith
      · have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
        have h1 : (1 - t.val) * (-δ) ≤ (1 - t.val) * (va.val - u.val) := by
          nlinarith [t.property.2]
        have h2 : t.val * (-δ) < t.val * (vb.val - u.val) := by nlinarith
        linarith
    · by_cases ht0 : t.val = 0
      · rw [ht0]; linarith
      · have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
        have h1 : (1 - t.val) * (va.val - u.val) ≤ (1 - t.val) * δ := by
          nlinarith [t.property.2]
        have h2 : t.val * (vb.val - u.val) < t.val * δ := by nlinarith
        linarith
  let q : Path a b :=
    { toFun := fun t ↦ ⟨↑(r, (⟨(1 - t.val) * va.val + t.val * vb.val,
        by nlinarith [t.property.1, t.property.2, va.property.1, vb.property.1],
        convex_lt_one t.property.1 t.property.2 va.property.2 vb.property.2⟩ :
          Set.Ico (0 : ℝ) 1)), hseg_mem t⟩
      continuous_toFun := (OnePoint.continuous_coe.comp (continuous_const.prodMk
        (Continuous.subtype_mk (((continuous_const.sub continuous_subtype_val).mul
          continuous_const).add (continuous_subtype_val.mul continuous_const)) _))).subtype_mk _
      source' := Subtype.ext (by
        rw [← hqa']; exact congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp))))
      target' := Subtype.ext (by
        rw [← hqb']; exact congrArg OnePoint.some (Prod.ext rfl (Subtype.ext (by simp)))) }
  refine ⟨q, fun t₁ t₂ heq ↦ ?_⟩
  have hval := congrArg (fun p : UncountableHalfOpenIntervals ↦ p.2.val)
    (OnePoint.coe_injective (congrArg Subtype.val heq))
  dsimp only at hval
  have hdiff : (t₁.val - t₂.val) * (vb.val - va.val) = 0 := by linarith
  rcases mul_eq_zero.1 hdiff with ht | hvu
  · exact Subtype.ext (by linarith)
  · exact (hvne (by linarith)).elim

/-- `CompactUncountableStar` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace CompactUncountableStar := by
  refine ⟨fun z U hUo hzU ↦ ?_⟩
  induction z using OnePoint.rec with
  | infty => exact exists_arcConnected_nbhd_infty hUo hzU
  | coe p => exact exists_arcConnected_nbhd_coe hUo hzU

/-- `CompactUncountableStar` has a closed point (every point is closed since it is T₂). -/
theorem hasClosedPoint : HasClosedPoint CompactUncountableStar :=
  ⟨∞, isClosed_singleton⟩

end CompactUncountableStar

end TopologyByExample
