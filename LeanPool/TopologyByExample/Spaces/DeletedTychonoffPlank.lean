/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Operators.Product
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# The deleted Tychonoff plank

The *deleted Tychonoff plank* is the Tychonoff plank `[0, ω₁] × [0, ω]` with its corner
`(ω₁, ω)` removed. We take the first factor to be the one-point compactification
`OnePoint OmegaOne` of the countable ordinals and the second the one-point compactification
`OnePoint ℕ` of the discrete natural numbers (homeomorphic to the ordinal space `ω + 1`, see
`TopologyByExample.TychonoffPlank.natHomeomorphIio`), so the corner is `(∞, ∞)` and the deleted
plank is the subtype `DeletedTychonoffPlank` of the complement of that point.

It is an open subspace of a compact Hausdorff space, hence locally compact, and it inherits total
separatedness and scatteredness from the plank. It is the classical example of a pseudocompact
space that is not countably compact: the key fact is that every continuous map into a metric space
is, beyond some countable ordinal `c`, constant along every row (`exists_forall_apply_eq`), because
continuous functions on `ω₁` are eventually constant. Hence every continuous real function on it is
bounded and extends continuously to the whole plank. On the other hand the right edge is an infinite
closed discrete set, and the deleted plank is not countably paracompact: the tails
`{(ω₁, m) : m ≥ n}` of the right edge are decreasing closed sets with empty intersection that have
no decreasing open neighbourhoods with closures of empty intersection.

## Main statements

* `TopologyByExample.DeletedTychonoffPlank.totallySeparatedSpace`,
  `TopologyByExample.DeletedTychonoffPlank.weaklyLocallyCompactSpace`,
  `TopologyByExample.DeletedTychonoffPlank.scatteredSpace`: inherited from the plank.
* `TopologyByExample.DeletedTychonoffPlank.exists_forall_apply_eq`: a continuous map into a metric
  space is constant along every row beyond some countable ordinal.
* `TopologyByExample.DeletedTychonoffPlank.pseudocompactSpace`: the deleted plank is
  pseudocompact.
* `TopologyByExample.DeletedTychonoffPlank.exists_continuous_extension`: every continuous map into
  a metric space extends continuously to the plank.
* `TopologyByExample.DeletedTychonoffPlank.not_countablyParacompactSpace`: it is not countably
  paracompact.
* `TopologyByExample.DeletedTychonoffPlank.not_countableChainCondition`: it does not satisfy the
  countable chain condition.
* `TopologyByExample.DeletedTychonoffPlank.not_sequentialSpace`,
  `TopologyByExample.DeletedTychonoffPlank.not_sequentiallyDiscreteSpace`: it is not sequential
  and not sequentially discrete.
* `TopologyByExample.DeletedTychonoffPlank.isOpen_and_not_normalSpace`: it is an open subspace of
  the plank that is not normal.

## References

* L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, Example 87.
* R. Engelking, *General Topology*, Problem 3.12.20.

## Tags

deleted Tychonoff plank, pseudocompact, countably paracompact, first uncountable ordinal

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology OnePoint

namespace TopologyByExample

/-- The **deleted Tychonoff plank**: the Tychonoff plank `[0, ω₁] × [0, ω]`, modelled as
`OnePoint OmegaOne × OnePoint ℕ`, with its corner `(∞, ∞)` removed, as a subspace. -/
abbrev DeletedTychonoffPlank : Type :=
  ↥({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ))

namespace DeletedTychonoffPlank

/-- A point over a countable ordinal is not the corner. -/
theorem coe_mk_mem (x : OmegaOne) (k : OnePoint ℕ) :
    ((x : OnePoint OmegaOne), k) ∈ ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)) := by
  simp

/-- A point at a finite height is not the corner. -/
theorem mk_natCast_mem (x : OnePoint OmegaOne) (n : ℕ) :
    (x, (n : OnePoint ℕ)) ∈ ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)) := by
  simp

/-- The point `(x, k)` of the deleted plank, for a countable ordinal `x` and `k ∈ [0, ω]`. -/
def mkCoe (x : OmegaOne) (k : OnePoint ℕ) : DeletedTychonoffPlank :=
  ⟨((x : OnePoint OmegaOne), k), coe_mk_mem x k⟩

/-- The point `(x, n)` of the deleted plank, for `x ∈ [0, ω₁]` and a natural number `n`. -/
def mkNat (x : OnePoint OmegaOne) (n : ℕ) : DeletedTychonoffPlank :=
  ⟨(x, (n : OnePoint ℕ)), mk_natCast_mem x n⟩

/-- The map `(x, k) ↦ (x, k)` from `ω₁ × [0, ω]` to the deleted plank is continuous. -/
theorem continuous_mkCoe : Continuous fun p : OmegaOne × OnePoint ℕ ↦ mkCoe p.1 p.2 :=
  ((continuous_coe.comp continuous_fst).prodMk continuous_snd).subtype_mk _

/-- Each row `x ↦ (x, n)` of the deleted plank is continuous. -/
theorem continuous_mkNat (n : ℕ) : Continuous fun x : OnePoint OmegaOne ↦ mkNat x n :=
  (continuous_id.prodMk continuous_const).subtype_mk _

/-- Each column `k ↦ (x, k)`, for a countable ordinal `x`, is continuous. -/
theorem continuous_mkCoe_right (x : OmegaOne) : Continuous fun k : OnePoint ℕ ↦ mkCoe x k :=
  continuous_mkCoe.comp (continuous_const.prodMk continuous_id)

/-- Each row `x ↦ (x, k)` over the countable ordinals is continuous. -/
theorem continuous_mkCoe_left (k : OnePoint ℕ) : Continuous fun x : OmegaOne ↦ mkCoe x k :=
  continuous_mkCoe.comp (continuous_id.prodMk continuous_const)

/-- The deleted plank is nonempty. -/
instance : Nonempty DeletedTychonoffPlank := ⟨mkCoe ⊥ ∞⟩

/-- The deleted plank has two distinct points. -/
instance : Nontrivial DeletedTychonoffPlank :=
  ⟨⟨mkCoe ⊥ ∞, mkNat ∞ 0, fun h ↦ coe_ne_infty _ (congrArg (fun p ↦ p.val.1) h)⟩⟩

/-! ### Values inherited from the plank -/

/-- The deleted plank is totally separated, as a subspace of the totally separated plank. -/
instance totallySeparatedSpace : TotallySeparatedSpace DeletedTychonoffPlank :=
  have : TotallySeparatedSpace (WithTop OmegaOne) := totallySeparatedSpace_of_wellFoundedLT
  have : TotallySeparatedSpace (WithTop ℕ) := totallySeparatedSpace_of_wellFoundedLT
  have : TotallySeparatedSpace (OnePoint OmegaOne) :=
    totallySeparatedSpace_of_injective (onePointHomeomorphWithTop OmegaOne).continuous
      (onePointHomeomorphWithTop OmegaOne).injective
  have : TotallySeparatedSpace (OnePoint ℕ) :=
    totallySeparatedSpace_of_injective (onePointHomeomorphWithTop ℕ).continuous
      (onePointHomeomorphWithTop ℕ).injective
  totallySeparatedSpace_of_injective continuous_subtypeVal Subtype.val_injective

/-- The deleted plank is weakly locally compact: it is an open subspace of the compact Hausdorff
plank, hence locally compact. -/
instance weaklyLocallyCompactSpace : WeaklyLocallyCompactSpace DeletedTychonoffPlank :=
  have := (isClosed_singleton (x := ((∞, ∞) : OnePoint OmegaOne × OnePoint ℕ))).isOpen_compl
    |>.locallyCompactSpace
  inferInstance

/-- The deleted plank is scattered, as a subspace of the scattered plank. -/
theorem scatteredSpace : ScatteredSpace DeletedTychonoffPlank :=
  have : ScatteredSpace OmegaOne := OmegaOne.scatteredSpace
  .of_injective Subtype.val_injective continuous_subtypeVal

/-! ### Continuous functions: pseudocompactness -/

/-- **Continuous maps on the deleted plank are eventually constant along the rows.** For every
continuous map `f` from the deleted plank to a metric space there is a countable ordinal `c` such
that `f (x, k) = f (c, k)` for every point `(x, k)` with `x ≥ c` (including `x = ω₁`). -/
theorem exists_forall_apply_eq {Y : Type*} [MetricSpace Y] {f : DeletedTychonoffPlank → Y}
    (hf : Continuous f) :
    ∃ c : OmegaOne, ∀ p : DeletedTychonoffPlank,
      p.val.1 ∉ ((↑) '' Iio c : Set (OnePoint OmegaOne)) → f p = f (mkCoe c p.val.2) := by
  -- each row over the countable ordinals is eventually constant
  choose a ha using fun n : ℕ ↦
    OmegaOnePlusOne.exists_forall_ge_apply_eq (hf.comp (continuous_mkCoe_left n))
  obtain ⟨c, -, hc⟩ := OmegaOne.exists_gt_and_forall_gt ⊥ a
  have h1 (b : OmegaOne) (hb : c ≤ b) (n : ℕ) : f (mkCoe b n) = f (mkCoe c n) :=
    (ha n b ((hc n).le.trans hb)).trans (ha n c (hc n).le).symm
  -- in each column the top point is the limit of the points below it
  have hcol (b : OmegaOne) :
      Tendsto (fun n : ℕ ↦ f (mkCoe b n)) atTop (𝓝 (f (mkCoe b ∞))) :=
    ((hf.comp (continuous_mkCoe_right b)).tendsto ∞).comp TychonoffPlank.tendsto_coe_nat_infty
  have h2 (b : OmegaOne) (hb : c ≤ b) : f (mkCoe b ∞) = f (mkCoe c ∞) :=
    tendsto_nhds_unique (hcol b) (by simpa only [h1 b hb] using hcol c)
  -- on the right edge, each point is the limit of its row
  have h3 (n : ℕ) : f (mkNat ∞ n) = f (mkCoe c n) := by
    by_contra hne
    have hN : (fun x ↦ f (mkNat x n)) ⁻¹' {f (mkCoe c n)}ᶜ ∈ 𝓝 (∞ : OnePoint OmegaOne) :=
      (isOpen_compl_singleton.preimage (hf.comp (continuous_mkNat n))).mem_nhds hne
    obtain ⟨b, hb⟩ := TychonoffPlank.exists_forall_lt_mem_of_mem_nhds_infty hN
    exact hb (Order.succ (max b c)) ((le_max_left b c).trans_lt (Order.lt_succ _))
      (h1 _ ((le_max_right b c).trans (Order.le_succ _)) n)
  refine ⟨c, fun ⟨⟨x, k⟩, hp⟩ hx ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    induction k using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe n => exact h3 n
  | coe y =>
    have hy : c ≤ y := not_lt.1 fun h ↦ hx ⟨y, h, rfl⟩
    induction k using OnePoint.rec with
    | infty => exact h2 y hy
    | coe n => exact h1 y hy n

/-- **The deleted Tychonoff plank is pseudocompact**: every continuous real function on it takes,
beyond some countable ordinal `c`, the values it takes on the column of `c`, so its range is the
image of the compact set `[0, c] × [0, ω]`. -/
theorem pseudocompactSpace : PseudocompactSpace DeletedTychonoffPlank := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_apply_eq f.continuous
  have hK : IsCompact ((fun p : OmegaOne × OnePoint ℕ ↦ f (mkCoe p.1 p.2)) ''
      (Iic c ×ˢ univ)) :=
    ((OmegaOne.isCompact_Iic c).prod isCompact_univ).image (f.continuous.comp continuous_mkCoe)
  have hsub : range f ⊆ (fun p : OmegaOne × OnePoint ℕ ↦ f (mkCoe p.1 p.2)) ''
      (Iic c ×ˢ univ) := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : p.val.1 ∈ ((↑) '' Iio c : Set (OnePoint OmegaOne))
    · obtain ⟨y, hy, hyp⟩ := hp
      exact ⟨(y, p.val.2), ⟨mem_Iic.2 (mem_Iio.1 hy).le, trivial⟩,
        congrArg f (Subtype.ext (Prod.ext hyp rfl))⟩
    · exact ⟨(c, p.val.2), ⟨mem_Iic.2 le_rfl, trivial⟩, (hc p hp).symm⟩
  exact ⟨hK.bddAbove.mono hsub, hK.bddBelow.mono hsub⟩

/-- **Every continuous map from the deleted plank to a metric space extends continuously to the
plank**: give the corner the common value `f (c, ω)` of the points `(x, ω)` with `x ≥ c`. -/
theorem exists_continuous_extension {Y : Type*} [MetricSpace Y]
    {f : DeletedTychonoffPlank → Y} (hf : Continuous f) :
    ∃ g : OnePoint OmegaOne × OnePoint ℕ → Y, Continuous g ∧
      ∀ p : DeletedTychonoffPlank, g p = f p := by
  classical
  obtain ⟨c, hc⟩ := exists_forall_apply_eq hf
  let g : OnePoint OmegaOne × OnePoint ℕ → Y := fun p ↦
    if h : p = (∞, ∞) then f (mkCoe c ∞) else f ⟨p, h⟩
  have hg (p : DeletedTychonoffPlank) : g p = f p := dite_eq_right p.property
  refine ⟨g, continuous_iff_continuousAt.2 fun p ↦ ?_, hg⟩
  by_cases hp : p = (∞, ∞)
  · -- near the corner, `g` depends on the second coordinate only
    subst hp
    have hN : ((↑) '' Iic c : Set (OnePoint OmegaOne))ᶜ ×ˢ (univ : Set (OnePoint ℕ)) ∈
        𝓝 ((∞, ∞) : OnePoint OmegaOne × OnePoint ℕ) :=
      prod_mem_nhds (((OmegaOne.isCompact_Iic c).image continuous_coe).isClosed.isOpen_compl
        |>.mem_nhds fun ⟨_, _, h⟩ ↦ coe_ne_infty _ h) univ_mem
    have hcont : Continuous fun q : OnePoint OmegaOne × OnePoint ℕ ↦ f (mkCoe c q.2) :=
      (hf.comp (continuous_mkCoe_right c)).comp continuous_snd
    refine hcont.continuousAt.congr (Filter.mem_of_superset hN fun q hq ↦ ?_)
    by_cases hq' : q = (∞, ∞)
    · simp [g, hq']
    · exact ((dite_eq_right hq').trans (hc ⟨q, hq'⟩ fun ⟨y, hy, hyq⟩ ↦
        hq.1 ⟨y, mem_Iic.2 (mem_Iio.1 hy).le, hyq⟩)).symm
  · -- away from the corner, `g` agrees with `f` on the open deleted plank
    have hO : IsOpen ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)) :=
      isClosed_singleton.isOpen_compl
    have : ContinuousOn g {(∞, ∞)}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.congr fun q ↦ (hg q).symm
    exact this.continuousAt (hO.mem_nhds hp)

/-! ### Values that fail -/

/-- **The deleted plank is not countably paracompact.** The tails `Fₙ = {(ω₁, m) : m ≥ n}` of the
right edge are decreasing closed sets with empty intersection. If open sets `Gₙ ⊇ Fₙ` decrease,
then `(x, m) ∈ Gₘ` for all `x` beyond some countable ordinal `bₘ`; for `β` above every `bₘ`, the
points `(β, m)`, `m ≥ n`, lie in `Gₙ` and converge to `(β, ω)`, which therefore lies in the closure
of every `Gₙ`. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace DeletedTychonoffPlank := by
  intro hX
  let F : ℕ → Set DeletedTychonoffPlank := fun n ↦
    {p | p.val.1 = ∞ ∧ p.val.2 ∈ ((↑) '' Iio n : Set (OnePoint ℕ))ᶜ}
  have hFc (n : ℕ) : IsClosed (F n) :=
    (isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const).inter
      ((isOpen_image_coe.2 (isOpen_discrete _)).isClosed_compl.preimage
        (continuous_snd.comp continuous_subtypeVal))
  have hFa : Antitone F := fun n m hnm p hp ↦
    ⟨hp.1, fun h ↦ hp.2 (image_mono (Iio_subset_Iio hnm) h)⟩
  have hF : ⋂ n, F n = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨⟨x, k⟩, hp⟩ hmem ↦ ?_
    rw [mem_iInter] at hmem
    have hx : x = ∞ := (hmem 0).1
    induction k using OnePoint.rec with
    | infty => exact hp (by rw [hx]; rfl)
    | coe m => exact (hmem (m + 1)).2 ⟨m, Nat.lt_succ_self m, rfl⟩
  obtain ⟨G, hGo, hFG, hGa, hG⟩ := hX.exists_open_iInter_closure_eq_empty hFc hFa hF
  have hmem (m : ℕ) : mkNat ∞ m ∈ G m :=
    hFG m ⟨rfl, fun ⟨j, hj, hjm⟩ ↦ (coe_injective hjm ▸ hj : m < m).false⟩
  choose b hb using fun m ↦ TychonoffPlank.exists_forall_lt_mem_of_mem_nhds_infty
    ((hGo m).preimage (continuous_mkNat m) |>.mem_nhds (hmem m))
  obtain ⟨β, -, hβ⟩ := OmegaOne.exists_gt_and_forall_gt ⊥ b
  have hT : Tendsto (fun m : ℕ ↦ mkCoe β m) atTop (𝓝 (mkCoe β ∞)) :=
    ((continuous_mkCoe_right β).tendsto ∞).comp TychonoffPlank.tendsto_coe_nat_infty
  have hcl (n : ℕ) : mkCoe β ∞ ∈ closure (G n) :=
    mem_closure_of_tendsto hT (eventually_atTop.2 ⟨n, fun m hm ↦ hGa hm (hb m β (hβ m))⟩)
  have : mkCoe β ∞ ∈ ⋂ n, closure (G n) := mem_iInter.2 hcl
  rwa [hG] at this

/-- The map `x ↦ (x, 0)` from `ω₁` onto the bottom row without its right end is an open embedding
into the deleted plank. -/
theorem isOpenEmbedding_mkCoe_zero : IsOpenEmbedding fun x : OmegaOne ↦ mkCoe x (0 : ℕ) := by
  refine ⟨IsEmbedding.of_comp (continuous_mkCoe_left _)
    (continuous_fst.comp continuous_subtypeVal) isOpenEmbedding_coe.isEmbedding, ?_⟩
  have : range (fun x : OmegaOne ↦ mkCoe x (0 : ℕ)) =
      Subtype.val ⁻¹' (range ((↑) : OmegaOne → OnePoint OmegaOne) ×ˢ
        ((↑) '' {0} : Set (OnePoint ℕ))) := by
    ext ⟨⟨x, k⟩, hp⟩
    simp only [mem_range, mem_preimage, mem_prod, image_singleton, mem_singleton_iff]
    constructor
    · rintro ⟨y, hy⟩
      cases hy
      exact ⟨⟨y, rfl⟩, rfl⟩
    · rintro ⟨⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  rw [this]
  exact (isOpen_range_coe.prod (isOpen_image_coe.2 (isOpen_discrete _))).preimage
    continuous_subtypeVal

/-- **The deleted plank does not satisfy the countable chain condition**: it contains `ω₁` as an
open subspace, which has uncountably many isolated points. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set DeletedTychonoffPlank), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := fun h ↦
  OmegaOne.not_countableChainCondition (ccc_of_isOpenEmbedding isOpenEmbedding_mkCoe_zero h)

/-- **The deleted plank is not sequentially discrete**: the points `(0, n)` converge to `(0, ω)`
without ever reaching it. -/
theorem not_sequentiallyDiscreteSpace : ¬SequentiallyDiscreteSpace DeletedTychonoffPlank := by
  intro h
  have hT : Tendsto (fun n : ℕ ↦ mkCoe ⊥ n) atTop (𝓝 (mkCoe ⊥ ∞)) :=
    ((continuous_mkCoe_right ⊥).tendsto ∞).comp TychonoffPlank.tendsto_coe_nat_infty
  obtain ⟨n, hn⟩ := (h.eventually_eq_of_tendsto _ _ hT).exists
  exact coe_ne_infty n (congrArg (fun p : DeletedTychonoffPlank ↦ p.val.2) hn)

/-- **The deleted plank is not sequential.** The bottom row without its right end, `ω₁ × {0}`, is
sequentially closed, since a sequence of countable ordinals is bounded by a countable ordinal; but
it is not closed, since `(ω₁, 0)` is in its closure. -/
theorem not_sequentialSpace : ¬SequentialSpace DeletedTychonoffPlank := by
  intro _
  set S := range fun x : OmegaOne ↦ mkCoe x (0 : ℕ)
  have hS : IsSeqClosed S := by
    intro u p hu hp
    choose y hy using hu
    have h2 : p.val.2 = ((0 : ℕ) : OnePoint ℕ) :=
      (isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const).mem_of_tendsto
        hp (Eventually.of_forall fun n ↦ by rw [← hy n]; rfl)
    have h1 : p.val.1 ∈ range ((↑) : OmegaOne → OnePoint OmegaOne) :=
      OmegaOnePlusOne.isSeqClosed_range_coe
        (fun n ↦ ⟨y n, by rw [Function.comp_apply, Function.comp_apply, ← hy n]; rfl⟩)
        (((continuous_fst.comp continuous_subtypeVal).tendsto p).comp hp)
    obtain ⟨x, hx⟩ := h1
    exact ⟨x, Subtype.ext (Prod.ext hx h2.symm)⟩
  have hcl : mkNat ∞ 0 ∈ closure S := by
    have : (∞ : OnePoint OmegaOne) ∈ closure (range ((↑) : OmegaOne → OnePoint OmegaOne)) := by
      rw [denseRange_coe.closure_range]; trivial
    exact map_mem_closure (f := fun x ↦ mkNat x 0) (t := S) (continuous_mkNat 0) this
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  rw [hS.isClosed.closure_eq] at hcl
  obtain ⟨x, hx⟩ := hcl
  exact coe_ne_infty x (congrArg (fun p : DeletedTychonoffPlank ↦ p.val.1) hx)

/-! ### Normality -/

/-- **The deleted plank is not normal**: the right edge and the top edge are disjoint closed sets
without disjoint neighbourhoods. -/
theorem not_normalSpace : ¬NormalSpace DeletedTychonoffPlank :=
  TychonoffPlank.not_normalSpace_deleted_onePoint

/-- **An open subspace of a compact Hausdorff space that is not normal.** The deleted plank is
open in the plank, which is compact and Hausdorff, and it is not normal. -/
theorem isOpen_and_not_normalSpace :
    IsOpen ({(∞, ∞)}ᶜ : Set (OnePoint OmegaOne × OnePoint ℕ)) ∧
      ¬NormalSpace DeletedTychonoffPlank :=
  ⟨isClosed_singleton.isOpen_compl, not_normalSpace⟩

end DeletedTychonoffPlank

end TopologyByExample
